# Loss of StoSOO

Let `(X_{h,i}, x_{h,i})` be a hierarchical partition `P` of a set `X` with
branching factor `K`, let `ℓ` be a semi-metric on `X`, and let `f : X → ℝ` be locally smooth around
a maximizer with respect to `ℓ` (`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the
cells (`BoundsDiameters`), let the cells be well shaped for `ℓ` and `w` with constant `ν`
(`WellShaped`), and let `d ≥ 0` and `C > 0` satisfy the `ν/3`-near-optimality condition up to
`3 w 0` for `f` (`NearOptimalityCondition`). Let `k`, `H`, `n` and `m` be integers with
`4 K H m ≤ k`, such that at most `m` nodes of depth at most `H - 1` have the same center, let `δ`
be a real number, `τ` a rule to break ties (`TieRule`), and `ε = (log (n k / δ) / (2 k)) ^ (1/2)`
(`eps`). Let `μ` be a probability measure on a measurable space `Ω`, and let `Z x u ω ∈ [0, 1]`,
for `x ∈ X`, `u ∈ ℕ` and `ω ∈ Ω`, be reward stacks such that the rewards `Z x u` with `x ∈ P_H`
(the centers of the nodes of depth at most `H`) and `u < k` are measurable, independent
(`iIndepFun`) and of mean `f x`. For each `ω`, let the rewards `y ω` read the stacks
(`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run of StoSOO (`IsRun`) with the rewards
`y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`. Then the least integer `h(n) ≥ 0`
with `n ≤ 4 C k H ∑_{l=0}^{h(n)} (w l + 2 ε) ^ (-d)` exists, and with probability at least
`1 - 2δ` the returned point `x(n)` has loss (`loss`) at most `2 ε + w h` for `h = 0` and for
every integer `h` with `1 ≤ h ≤ H`, `h + 1 ≤ h(n)` and `2 ε (K H m) ^ (1/2) ≤ w h`. The
probability is `μ.real`, the outer measure for a set not known to be measurable, and the powers
are real powers.

The sources' statement is corrected here. The 2013 paper's Theorem 1 (p. 23) reads: "Assume that
Assumptions A1-2 hold. Let d be the ν/3-near-optimality dimension and C be the corresponding
constant. Then the loss of StoSOO run with parameters k, h_max, and δ > 0, after n iterations is
bounded, with probability 1 − δ, as: R_n ≤ 2ε + w(min(h(n) − 1, h_ε, h_max)) where ε =
√(log(nk/δ)/(2k)) and h(n) is the smallest h ∈ N, such that: C(k + 1)h_max ∑\_\{l=0\}^\{h\} (w(l) +
2ε)^\{−d\} ≥ n.", with "h_ε = arg min\{h ∈ N : w(h + 1) < ε\}" ((8), p. 23). The monograph's Theorem 4.6
(HAL version hal-00747575v5, Section 4.2.1, p. 80), for an "ε-optimistic" SOO after "m ε-positively
perturbed evaluations of f", reads: "Let d be the ν/2-near-optimality dimension and h(m) be the
smallest integer h such that C h_max(m) ∑\_\{l=0\}^\{h\} (δ(l) + ε)^\{−d\} ≥ m. (4.4) Then the loss of
ε-optimistic SOO is bounded as r_m ≤ ε + δ(min(h(m) − 1, h_max(m), h_ε)). (4.5)", with "h_ε ≝ min\{h
≥ 0, s.t. δ(h + 1) < ε\}" (p. 79), and the monograph applies it to StoSOO through its reduction to an
ε-optimistic SOO with the budget of expansions "m = n/k" (pp. 78–79). The count `C(k + 1)h_max ∑_l`
comes from the 2013 paper's depth lemma (its Lemma 2), and the budget `n/k` from the monograph's
expansion estimate. The 2013 depth lemma and the monograph's `n/k` expansion estimate fail for
StoSOO, so these arguments do not establish the published StoSOO loss guarantee. This does not
refute Theorem 4.6 on its own inputs, `m` perturbed evaluations of an ε-optimistic SOO, and the
failure of the count of the 2013 Lemma 2 invalidates the derivation of Theorem 1, not necessarily
its final inequality. That derivation has a second gap (p. 24): for the deepest expanded node
`(h, j)` and the expanded node `(h*_n, i*)` of the optimal branch, it says: "As ◦[h, j] was
expanded, the true value of its representative point and the representative point of ◦[h\*\_n, i*] is
in the event ξ at most 2ε away", and concludes "f(x\_\{h,j\}) ≥ f(x\_\{h\*\_n,i*\}) − 2ε". The event bounds
the distance between each average and the value at its own center only. The expansion rule of
Algorithm 1 (p. 21) compares the b-value of `(h, j)` only with those of the leaves of its own depth
and with `b_max`, which is `−∞` at the start of each sweep and then the b-value of the node last
expanded in the sweep, and Algorithm 1 returns the point of largest average among the deepest
expanded nodes only (p. 21). So the averages of the two nodes are not compared. The corrected depth
lemma (`IsRun.exists_expanded_mem_cell_le_fst`) needs strictly more than
`2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|` evaluations, where `I_l` is the set of the cells of depth `l`
whose centers are `3 w l`-optimal, and it needs `w h ≥ 2 ε (K H m) ^ (1/2)`, with `4 K H m ≤ k`. For
`1 ≤ h ≤ h_ε`, the depths that Theorem 1 admits, the minimality of `h_ε` gives `w h ≥ ε`, the
condition that the threshold `2 ε (K H m) ^ (1/2)` replaces. The probability `1 − δ` is that of the
2013 paper's Lemma 1, for rewards with `|r_t| ≤ 1`. Here the rewards are in `[0, 1]`, and the event
of the concentration of the estimates has probability at least `1 - 2δ` (`measureReal_accurate_ge`):
at the width `(log (n k / δ) / (2 u)) ^ (1/2)`, Hoeffding's inequality bounds the probability that
an average of `u` rewards in an interval of length `1` is off by more than the width by
`2 δ / (n k)`, the factor `2` coming from the two sides. For rewards in an interval of length `2`,
as `|r_t| ≤ 1` allows, the exponent of Hoeffding's bound is divided by `4`, so the same width gives
only `2 (δ / (n k)) ^ (1/4)`. Here the count is `4 C k H ∑_{l=0}^{h} (w l + 2 ε) ^ (-d)`, which
bounds the corrected one by the near-optimality condition (`card_nearOptimalCells_le`), the
threshold is `2 ε (K H m) ^ (1/2)`, the probability is `1 - 2δ`, and the depth is a constant `H`, as
in StoSOO here. The returned point is the center of the expanded node of largest average among all
the expanded nodes, as in the monograph, so that its average is compared with that of the expanded
node of the optimal branch; the hypothesis on `d` and `C` is the local near-optimality condition,
which the `ν/3`-near-optimality dimension of the 2013 paper implies, and the bound is stated for
every admissible `h`, so that `w(-1)` does not arise when `h(n) = 0`.

The sources' form follows by taking `h = max {0, min (h(n) - 1, h_ε, H)}`, where `h_ε` is the
least `h ≥ 0` with `w (h + 1) < 2 ε (K H m) ^ (1/2)`, when there is one; when there is none, `h_ε`
is dropped from the minimum. The bound holds for every rule to break ties, for every real `ν`,
while the sources take `ν > 0`, and for every `ℓ`, `w`, `d` and `C` that satisfy the hypotheses,
which StoSOO does not use. A run has `H ≥ 1` (`IsRun.one_le_maxDepth`). In Lean, `hf` is the
local smoothness, `hm` says that for every `x` at most `m` nodes `a` of `nodesUpTo K (H - 1)` have
`point P a = x`, `hmeas`, `hindep` and `hmean` are the hypotheses on the stacks with
`centersUpTo P H` for `P_H` and `Fin k` for the counts `u < k`, `hy` and `hrun` give the rewards
and the runs, and `h(n)` is the least element of a set of natural numbers (`IsLeast`).
