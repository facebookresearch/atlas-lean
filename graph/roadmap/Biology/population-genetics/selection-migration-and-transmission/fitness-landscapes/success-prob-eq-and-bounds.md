# Recursion and explicit bounds for the reduced success probability in a fitness valley

(Weissman, Desai, Fisher and Feldman 2009, Eqs. (12)–(15) and (50)). Assume the hypotheses of the
fitness-valley model (`IsFitnessValley K δ μ pK`: `K ≥ 2`, `0 ≤ δ_k < 1` and `μ_k ≥ 0` for
`1 ≤ k ≤ K - 1`, and `0 ≤ p_K ≤ 1`), let `p_k = successProb K δ μ pK k` be the reduced success
probability of a `k`-mutant, defined by the source's reduction (Eq. (8)) as a killing probability
(`successProb`; by the source, it is the success probability of a `k`-mutant of its multitype
branching process, which this theorem does not state), and write `y_k = μ_k p_{k+1}` and
`g_k = (-δ_k + √(δ_k² + 4 y_k)) / 2`. Then:

1. (Eqs. (12) and (50)) for `1 ≤ k ≤ K - 1`,
   `p_k = (-δ_k - y_k + √((δ_k - y_k)² + 4 y_k)) / (2 (1 - δ_k))`, `p_k ∈ [0, 1]`, and `p_k` is
   the only nonnegative root of the first-step quadratic `(1 - δ_k) x² + (δ_k + y_k) x - y_k`;
2. (Eq. (13)) for `1 ≤ k ≤ K - 1`, `(1 - √y_k) g_k ≤ p_k ≤ g_k`;
3. (Eq. (14)) for `1 ≤ k ≤ K - 1`, `√y_k - δ_k / 2 ≤ g_k ≤ √y_k`, and, if `δ_k > 0`,
   `(y_k / δ_k) (1 - y_k / δ_k²) ≤ g_k ≤ y_k / δ_k`;
4. (Eq. (15), effectively neutral intermediates) if `0 ≤ η ≤ 1`, `δ_k ≤ 2 η √y_k` and
   `√y_k ≤ η` for every `1 ≤ k ≤ K - 1`, then `(1 - η)⁴ F ≤ p_1 ≤ F`, where
   `F = p_K ^ (1 / 2 ^ (K - 1)) ∏_{j=1}^{K-1} μ_j ^ (1 / 2 ^ j)`;
5. (Eq. (15), strongly deleterious intermediates) if `0 ≤ η ≤ 1`, `δ_k > 0` and
   `2 √y_k ≤ η δ_k` for every `1 ≤ k ≤ K - 1`, then `(1 - η) ^ (K - 1) G ≤ p_1 ≤ G`, where
   `G = p_K ∏_{j=1}^{K-1} μ_j / δ_j`;
6. (`p_K` for `1/N ≪ s ≪ 1`) if `p_K = (1 - e^{-s}) / (1 - e^{-N s})`, the probability that the
   source takes, in its haploid model, for the establishment of a `K`-mutant of advantage `s > 0`
   in a population of `N ≥ 1` haploid individuals (Section III, citing Ewens 2004, p. 99), then
   `s (1 - s) ≤ p_K ≤ s / (1 - e^{-N s})`.

Each approximate formula of the source thus holds up to the factor between the two sides of its
bound: `1 - √y_k` in item 2; `1 - δ_k / (2 √y_k)` for `g_k ≈ √y_k` (the regime
`δ_k ≪ 2 √(μ_k p_{k+1})`) and `1 - y_k / δ_k²` for `g_k ≈ y_k / δ_k` (the regime
`δ_k ≫ 2 √(μ_k p_{k+1})`) in item 3; `(1 - η)⁴` and `(1 - η) ^ (K - 1)` in items 4 and 5; and
`(1 - s) (1 - e^{-N s})` in item 6. For `p_K = s`, `F` and `G` are the source's
`s ^ (1 / 2 ^ (K - 1)) ∏ μ_j ^ (1 / 2 ^ j)` and `s ∏ μ_j / δ_j`.
