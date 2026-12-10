# Loss of StoSOO for exponentially decreasing diameters

Let `(X_{h,i}, x_{h,i})` be a
hierarchical partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on `X`,
and let `f : X → ℝ` be locally smooth around a maximizer with respect to `ℓ`
(`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the cells (`BoundsDiameters`) and
decrease exponentially, `w h = c γ ^ h` for every `h ≥ 0`, with real numbers `c` and `γ`, let the
cells be well shaped for `ℓ` and `w` with constant `ν` (`WellShaped`), and let `C` satisfy the
`ν/3`-near-optimality condition up to `3 w 0` with `d = 0` for `f` (`NearOptimalityCondition`). Let
`k`, `n` and `m` be integers and `H = ⌊(n / k) ^ (1/2)⌋`, with `4 K H m ≤ k`, such that
at most `m` nodes of depth at most `H - 1` have the same center, let `δ` be a real number, `τ` a
rule to break ties (`TieRule`), and `ε = (log (n k / δ) / (2 k)) ^ (1/2)` (`eps`). Let `μ` be a
probability measure on a measurable space `Ω`, and let `Z x u ω ∈ [0, 1]`, for `x ∈ X`, `u ∈ ℕ` and
`ω ∈ Ω`, be reward stacks such that the rewards `Z x u` with `x ∈ P_H` (the centers of the nodes of
depth at most `H`) and `u < k` are measurable, independent (`iIndepFun`) and of mean `f x`. For each
`ω`, let the rewards `y ω` read the stacks (`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run
of StoSOO (`IsRun`) with the rewards `y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`.
Then, with probability at least `1 - 2δ`, the returned point `x(n)` has loss (`loss`) at most
`(2 + 2 (K H m) ^ (1/2) / γ) ε + c γ ^ ((n / k) ^ (1/2) / (4 C) - 2)`. The probability is `μ.real`,
the outer measure for a set not known to be measurable; `γ ^ h` is a natural power, and the other
powers are real powers.

The sources' statement is corrected here. The sources' numbered statements give this bound only in
expectation (`integral_loss_le_of_eq_mul_pow`), and their proofs state it on the event of accurate
estimates. In the 2013 paper it is the step of the proof of Corollary 1 (p. 24) that reads: "By
Theorem 1, we have that in the event ξ, the regret of StoSOO is at most: R_n ≤ 2ε + w(min{h(n) − 1,
h_ε, h_max}) ≤ 2ε + w(h_ε) + w(min{h(n) − 1, h_max}) ≤ (2 + 1/γ)ε + cγ^{√(n/k) min{0.5/C,1}−2}", for
StoSOO "run with parameters k, h_max = √(n/k), and δ > 0" (p. 24). In the monograph (HAL
version hal-00747575v5) it is the step of the proof of Theorem 4.7 (p. 81) that bounds "the loss of
StoSOO in the event ξ" by "(1 + 1/γ)ε + cγ^{√m min(1/C,1)−2}". These steps rest on the paper's
Theorem 1 and on the monograph's Theorem 4.6 applied to StoSOO with `m = n/k`, whose published
arguments do not establish them for StoSOO; the loss of StoSOO (`measureReal_loss_le_ge`) replaces
them. With its threshold `2 ε (K H m) ^ (1/2)` in place of `ε`, the term `w(h_ε)` is less than
`2 ε (K H m) ^ (1/2) / γ` rather than `ε / γ`; with its count `4 C k H` in place of
`C (k + 1) h_max`, `h(n) - 1 ≥ (n / k) ^ (1/2) / (4 C) - 2`, which replaces the exponent
`√(n/k) min{0.5/C, 1} − 2`; and its event has probability at least `1 - 2δ` rather than `1 − δ`, for
rewards in `[0, 1]` rather than `|r_t| ≤ 1` (see `measureReal_loss_le_ge`). The depth `√(n/k)` need
not be an integer: here `H = ⌊(n / k) ^ (1/2)⌋`, with the hypothesis `4 K H m ≤ k` of the loss of
StoSOO; a run has `H ≥ 1` (`IsRun.one_le_maxDepth`).

The numbers `c > 0` and `0 < γ ≤ 1` follow from the bound on the diameters, and `C ≥ 1` from the
near-optimality condition applied to the maximizer alone; `γ = 1` is allowed. The bound holds for
every rule to break ties, for every real `ν`, while the sources take `ν > 0`, and for every `ℓ` and
`w` that satisfy the hypotheses, which StoSOO does not use. In Lean, `hf` is the local smoothness,
`hm` says that for every `x` at most `m` nodes `a` of `nodesUpTo K (H - 1)` have `point P a = x`,
`hmeas`, `hindep` and `hmean` are the hypotheses on the stacks with `centersUpTo P H` for `P_H` and
`Fin k` for the counts `u < k`, and `hy` and `hrun` give the rewards and the runs.
