import Mathlib
import Target

/-!
A counterexample with two symbols and four positions: `w = 0011` and `v = 1010`.

* Swapping positions 0 and 3 of `w` gives `v`, and these positions hold different symbols, so the
  two words are adjacent in the configuration graph and their distance is 1.
* Both symbols occur twice, so an admissible order omits one symbol and lists the other one alone.
  For the order `[1]` the stage pairs the occurrences `[2, 3]` of `w` with `[0, 2]` of `v`. For the
  order `[0]` it pairs `[0, 1]` with `[1, 3]`. Each stage has two pairs with distinct indices, so
  the greedy count is 2 for every admissible order.
-/

/-- The starting word `0011`. -/
abbrev TwoSwapDisproof.w0 : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The target word `1010`. -/
abbrev TwoSwapDisproof.v0 : Fin 4 → Fin 2 := ![1, 0, 1, 0]

theorem TwoSwapDisproof.parikh_eq :
    twoSwapParikh TwoSwapDisproof.v0 = twoSwapParikh TwoSwapDisproof.w0 := by
  funext a
  fin_cases a <;> decide

theorem TwoSwapDisproof.dist_eq_one
    (h : twoSwapParikh TwoSwapDisproof.v0 = twoSwapParikh TwoSwapDisproof.w0) :
    (twoSwapConfigGraph (n := 4) (twoSwapParikh TwoSwapDisproof.w0)).dist
      ⟨TwoSwapDisproof.w0, rfl⟩ ⟨TwoSwapDisproof.v0, h⟩ = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj]
  show (twoSwapWordGraph 4 (Fin 2)).Adj TwoSwapDisproof.w0 TwoSwapDisproof.v0
  rw [twoSwapWordGraph, SimpleGraph.fromRel_adj]
  refine ⟨by decide, Or.inl ⟨0, 3, by decide, by decide, by decide⟩⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨o, ⟨r, -, hnd, hro, hall, -⟩, hc⟩ :=
    h 2 4 TwoSwapDisproof.w0 TwoSwapDisproof.v0 TwoSwapDisproof.parikh_eq
  have hc1 : greedyTwoSwapCount o TwoSwapDisproof.w0 TwoSwapDisproof.v0 = 1 :=
    hc.trans (TwoSwapDisproof.dist_eq_one TwoSwapDisproof.parikh_eq)
  clear hc
  rcases o with _ | ⟨a, _ | ⟨b, t⟩⟩
  · clear hc1 hnd
    revert r
    decide
  · clear hall hro hnd
    revert hc1
    fin_cases a <;> decide
  · have ha : a ≠ r := by
      rintro rfl
      simp at hro
    have hb : b ≠ r := by
      rintro rfl
      simp at hro
    have hab : a ≠ b := by
      rintro rfl
      simp at hnd
    clear hc1 hall hro hnd
    revert a b r
    decide
