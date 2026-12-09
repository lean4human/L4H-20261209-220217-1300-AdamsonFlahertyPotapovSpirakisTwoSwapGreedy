import Mathlib.Combinatorics.SimpleGraph.Metric

variable {A : Type*} [DecidableEq A] {n : ℕ}

def twoSwapWord (w : Fin n → A) (i j : Fin n) : Fin n → A :=
  w ∘ Equiv.swap i j

def twoSwapParikh (w : Fin n → A) (a : A) : ℕ :=
  (Finset.univ.filter fun j => w j = a).card

/-- Definition 1 exchanges two positions holding different symbols. -/
def IsTwoSwapOfWord (w v : Fin n → A) : Prop :=
  ∃ i j : Fin n, i < j ∧ w i ≠ w j ∧ v = twoSwapWord w i j

def twoSwapWordGraph (n : ℕ) (A : Type*) [DecidableEq A] : SimpleGraph (Fin n → A) :=
  SimpleGraph.fromRel IsTwoSwapOfWord

/-- The configuration graph induced on words with the given Parikh vector. -/
def twoSwapConfigGraph (P : A → ℕ) : SimpleGraph {w : Fin n → A // twoSwapParikh w = P} :=
  (twoSwapWordGraph n A).induce {w | twoSwapParikh w = P}

def twoSwapOccurrences (w : Fin n → A) (x : A) : List (Fin n) :=
  (List.finRange n).filter fun i => w i = x

/-- Pair equal-rank occurrences using the current word before the stage is applied. -/
def twoSwapStage (u v : Fin n → A) (x : A) : List (Fin n × Fin n) :=
  (twoSwapOccurrences u x).zip (twoSwapOccurrences v x)

/-- Apply the stage in increasing order of occurrence rank. -/
def applyTwoSwaps (u : Fin n → A) (S : List (Fin n × Fin n)) : Fin n → A :=
  S.foldl (fun c p => c ∘ Equiv.swap p.1 p.2) u

def greedyTwoSwapPairs (v : Fin n → A) : List A → (Fin n → A) → List (Fin n × Fin n)
  | [], _ => []
  | x :: t, u => twoSwapStage u v x ++ greedyTwoSwapPairs v t (applyTwoSwaps u (twoSwapStage u v x))

/-- Count every generated pair with distinct indices. -/
def greedyTwoSwapCount (o : List A) (w v : Fin n → A) : ℕ :=
  ((greedyTwoSwapPairs v o w).filter fun p => p.1 ≠ p.2).length

/-- Omit a maximal-count reference symbol and process the others in nonincreasing count. -/
def TwoSwapAdmissibleOrder [Fintype A] (w : Fin n → A) (o : List A) : Prop :=
  ∃ r : A, (∀ a, twoSwapParikh w a ≤ twoSwapParikh w r) ∧ o.Nodup ∧ r ∉ o ∧ (∀ a, a ≠ r → a ∈ o) ∧
    o.Pairwise fun a b => twoSwapParikh w b ≤ twoSwapParikh w a

/-- The swap-count condition for the greedy conjecture in Section 5. -/
def wishpool_target_prop : Prop :=
  ∀ (s n : ℕ) (w v : Fin n → Fin s) (h : twoSwapParikh v = twoSwapParikh w),
    ∃ o : List (Fin s), TwoSwapAdmissibleOrder w o ∧
      greedyTwoSwapCount o w v = (twoSwapConfigGraph (twoSwapParikh w)).dist ⟨w, rfl⟩ ⟨v, h⟩
