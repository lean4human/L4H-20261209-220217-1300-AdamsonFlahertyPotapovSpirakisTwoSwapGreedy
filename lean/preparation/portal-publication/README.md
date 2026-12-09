# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adamson–Flaherty–Potapov–Spirakis conjecture on greedy shortest paths in 2-swap configuration graphs

## Original statement

    Given two words $w,v$ of length $n$ over a finite ordered alphabet $\Sigma$ with the same Parikh vector $P$, the authors conjecture that the greedy procedure in Algorithm 1 can find a shortest path from $w$ to $v$ in the configuration graph $G(P)$.
    
    The Lean target asks whether every such pair admits an admissible symbol order $o$ for which the generated swap count equals the graph distance:
    $$
    L_o(w,v)=\operatorname{dist}_{G(P)}(w,v).
    $$
    Here $L_o(w,v)$ counts the generated index pairs $(i,j)$ with $i\ne j$.

## Source or original work

    Duncan Adamson, Nathan Flaherty, Igor Potapov and Paul G. Spirakis, Structural and Combinatorial Properties of 2-swap Word Permutation Graphs, arXiv:2307.01648v3 (27 June 2024). §5, p. 23, final two sentences. The conjecture refers to Lemma 4 and Algorithm 1 in §3, p. 9. Definitions 1 and 2 and the graph distance appear in §2, pp. 4–6.

## Definitions and assumptions

    For a symbol $a$, the entry $P[a]$ is its number of occurrences. The vertices of $G(P)$ are the words with Parikh vector $P$. Two vertices are adjacent when exchanging two positions holding different symbols turns one word into the other.
    
    An admissible order omits one symbol of maximal multiplicity and lists every other symbol exactly once in nonincreasing multiplicity. Ties may be resolved arbitrarily, including the choice of the omitted symbol. For each listed symbol, the procedure pairs its $k$th occurrence in the current word with its $k$th occurrence in $v$, taking all pairs before that stage's swaps. The Lean convention applies the pairs in increasing order of $k$ and counts every pair with unequal indices, irrespective of the symbols present at those indices when the pair is applied. The target imposes the count equality alone. Its alphabet size and word length range over the natural numbers including zero, and an admissible order requires an omitted reference symbol.
