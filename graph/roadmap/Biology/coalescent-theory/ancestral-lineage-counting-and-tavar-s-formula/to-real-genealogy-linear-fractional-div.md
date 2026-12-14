# Likelihood of the reduced tree

**Likelihood of the reduced tree** (Cardona-Tobón–Palau 2026, Lemmas 2.2 and 2.4). Let
`0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, and keep each tip with probability `y > 0`. Then a tip of
generation `T` is kept with positive probability (a fact that the proof uses and this theorem does
not state), and given that one is, the genealogy `τ ≠ []` of the kept tips has probability
`cppTreeProb (cppTail p r y) T τ`: for `τ = [T, x₁, …, x_{n-1}]` with every `x_i ∈ [1, T]` it is
`P(H > T) ∏ P(H = x_i)`, the probability that the coalescent point process with i.i.d. branch
lengths `H` of tail `cppTail p r y` stopped at depth `T` has the node depths `τ`
(`measure_cppTree_eq`, `toReal_genealogy_linearFractional_div_eq_measure`), and it is `0` for
every other nonempty list. For `y = 1` this is the tree of all tips descending from the root, the
ancestor `T` generations back; for `y < 1` it is the tree of a Bernoulli sample, and the tail is
the expression of `P(H_y > n)` of Lemma 2.3.
