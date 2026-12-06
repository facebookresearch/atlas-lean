# One ancestor's family is the first stopped block of a coalescent point process

**One ancestor's family is the first stopped block of a coalescent point process** (the
finite-tree part of Lambert–Popovic 2013, Proposition 5.1, and of Cardona-Tobón–Palau 2026,
Proposition 2.1 and Lemma 2.3). Let `0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, keep each tip with
probability `y > 0`, and let `H₁, H₂, …` be independent with `P(H_i > n) = cppTail p r y n`. Given
that a tip of generation `T` is kept, the genealogy of the kept tips is `[T, x₁, …, x_{n-1}]`, for
every `x_i ∈ [1, T]`, with the probability that `H_i = x_i` for `i < n` and `H_n > T`, which is the
probability that the tree with node depths `[T, H₁, …, H_{N_T - 1}]`,
`N_T = min {i ≥ 1 | H_i > T}`, has these node depths. The theorem compares only these lists;
every other nonempty list has genealogy probability `0` (`genealogy_support`). It is about one
ancestor's family: that the sequence `(H_i)` of the infinitely old population, or its thinned
sequence, is i.i.d., as the cited results state, is not stated here.
