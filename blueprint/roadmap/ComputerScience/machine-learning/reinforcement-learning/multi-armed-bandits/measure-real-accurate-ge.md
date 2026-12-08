# Concentration of the estimates of StoSOO

Let `P` be a hierarchical partition
(`HierarchicalPartition`) of a set `𝒳` with branching factor `K`, and `P_H` the finite set of the
centers of its nodes of depth at most `H` (`centersUpTo`). Fix natural numbers `k`, `H` and `n`, a
real number `δ > 0`, a rule `τ` to break ties (`TieRule`), a probability measure `μ` on a
measurable space `Ω`, and a function `f : 𝒳 → ℝ`. Let `Z x u ω ∈ [0, 1]`, for `x ∈ 𝒳`, `u ∈ ℕ`
and `ω ∈ Ω`, be reward stacks such that the rewards `Z x u` with `x ∈ P_H` and `u < k` are
measurable, independent (`iIndepFun`) and of mean `f x`. For each `ω`, let `y ω : ℕ → [0, 1]` be
rewards that read the stacks (`ReadsStacks`): along the steps of StoSOO (`state`) with the rule
`τ`, the parameters `k`, `H`, `n`, `δ` and the b-values (`bValue`) of the rewards `y ω`, each of the
first `n` evaluations, at a point `x` with `c` earlier evaluations at `x`, has the reward
`Z x c ω`. Then the set of the `ω` such that the estimates are accurate (`Accurate`) after every
step of StoSOO with the rewards `y ω` that has made at most `n` evaluations has measure
(`μ.real`) at least `1 - 2δ`. The estimates after a step are accurate when, at every point `x`
evaluated `T ≥ 1` times, the average `μ̂` of the rewards there satisfies
`|μ̂ - f x| ≤ (log (n k / δ) / (2 T)) ^ (1/2)`, where `log` is the real logarithm (`log 0 = 0`) and
the power `1/2` is a real power.

The sources' statement is corrected here. Lemma 1 of the ICML paper (p. 22) reads: "Let ξ be the
event under which all average estimates are within their widths: ξ ≝ \{∀h, i, t s.t. h ≥ 0, 1 ≤ i <
K^h, 1 ≤ t ≤ n, and T\_\{h,j\}(t) > 0 : |µ̂\_\{h,j\}(t) − f(x\_\{h,j\})| ≤ √(log(nk/δ)/(2T\_\{h,j\}(t)))\}, then
P(ξ) ≥ 1 − δ." Its proof (p. 22) bounds the probability of each of these two-sided events from below
by `1 − δ / (n k)`, "using Chernoff-Hoeffding’s inequality", for rewards with `|r_t| ≤ 1` (p. 22),
and ends with a union bound "over all values of 1 ≤ i ≤ n and 1 ≤ u ≤ k" (p. 22), where `i` numbers
the sampled nodes in the order of their first evaluation and `u` the counts. For `1 ≤ n`,
`1 ≤ u ≤ k` and `0 < δ ≤ 1`, Hoeffding's inequality bounds the probability that the average of `u`
independent rewards in an interval of length `1` is at least `t` away from its mean by
`2 exp (-2 u t²)`, which is `2δ / (n k)` at the width `t = (log (n k / δ) / (2 u)) ^ (1/2)`: the
factor `2` comes from the two sides, and for rewards with `|r_t| ≤ 1`, in an interval of length `2`,
the bound is weaker. For such rewards the lemma is false as stated, for the paper's Algorithm 1,
which counts the evaluations per node and sets `b_max = −∞` at the start of each sweep: take
`K = 2`, `h_max ≥ 1`, `n = 3`, `k = 1`, `δ = 1/2`, and at every point the rewards `-1` and `1` with
probability `1/2` each, so that `f = 0`. Algorithm 1 evaluates the root; at the next sweep the root
has `k` evaluations and a b-value at least `b_max = −∞`, even a negative one, so it is expanded;
then its two children are evaluated, whatever the ties, among them the node `(1, 1)` that `ξ`
covers. After that evaluation the average at `(1, 1)` is at distance `1` from `f`, above the width
`(log 6 / 2) ^ (1/2) < 1`, so that `P(ξ) = 0 < 1 − δ`. The union bound gives `1 - 2δ`, the
probability stated here, for rewards in `[0, 1]` as in `StoSOO`; for `2δ ≥ 1` this bound holds
trivially, so it holds for every `δ > 0`. The proof also uses that "the (Y_i^s)\_s are conditionally
independent given this node" (p. 22); here the first `k` rewards at a point, the only ones the run
reads there, are independent of the event that the point is evaluated, which depends only on the
first `k` rewards at the other points of `P_H` (`evaluatedBy_iff_of_eqOn`). The monograph
(version hal-00747575v5, Section 4.2.1, p. 78) states for StoSOO: "We have the property that for any
η > 0, defining the event ξ as in (3.10), Lemma 3.4 implies that P(ξ) ≥ 1 − η." The width of the
event (3.10) (p. 46), `(log (n² / η) / T_{h,j}(t)) ^ (1/2)`, defined for StoOO with its own counts,
is `√2` times the width `(log (n² / η) / (2 T_{h,j}(t))) ^ (1/2)` of the b-values (4.3) (p. 78) at
the same count, so that event does not give the accuracy stated here.

The set is measurable (`measurableSet_accurate`), so that `μ.real` is its probability. The rewards
need not have identical laws, and the rewards past the first `k` of each stack, as well as those at
points outside `P_H`, are never read. Stacks of independent rewards in `[0, 1]` with a law `ν_x` at
each point `x`, a model of the sources' noisy evaluations with rewards in `[0, 1]`, are a special
case. Rewards that read given stacks always exist (`readsStacks_stackRewards`), and up to the
evaluation `n` their run is the run on the stacks (`state_eq_stack_of_readsStacks`); no condition on
`k`, `H` or `n` is needed. The counts are counted from `0`: `Z x c ω` is the reward of the
evaluation number `c + 1` at `x`.
