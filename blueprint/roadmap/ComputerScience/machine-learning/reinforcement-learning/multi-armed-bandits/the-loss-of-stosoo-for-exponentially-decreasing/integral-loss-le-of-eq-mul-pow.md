# Expected loss of StoSOO for exponentially decreasing diameters

Let `(X_{h,i}, x_{h,i})` be
a hierarchical partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on
`X`, and let `f : X → ℝ` be locally smooth around a maximizer with respect to `ℓ`
(`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the cells (`BoundsDiameters`) and
decrease exponentially, `w h = c γ ^ h` for every `h ≥ 0`, with real numbers `c` and `γ`, let the
cells be well shaped for `ℓ` and `w` with constant `ν` (`WellShaped`), and let `C` satisfy the
`ν/3`-near-optimality condition up to `3 w 0` with `d = 0` for `f` (`NearOptimalityCondition`).
Assume that `f` takes its values in `[0, 1]`. Let `k`, `n` and `m` be integers and
`H = ⌊(n / k) ^ (1/2)⌋`, with `4 K H m ≤ k`, such that at most `m` nodes of depth at
most `H - 1` have the same center, let `δ` be a real number, `τ` a rule to break ties (`TieRule`),
and `ε = (log (n k / δ) / (2 k)) ^ (1/2)` (`eps`). Let `μ` be a probability measure on a measurable
space `Ω`, and let `Z x u ω ∈ [0, 1]`, for `x ∈ X`, `u ∈ ℕ` and `ω ∈ Ω`, be reward stacks such that
the rewards `Z x u` with `x ∈ P_H` (the centers of the nodes of depth at most `H`) and `u < k` are
measurable, independent (`iIndepFun`) and of mean `f x`. For each `ω`, let the rewards `y ω` read
the stacks (`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run of StoSOO (`IsRun`) with the
rewards `y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`. Then the expected loss of the
returned point, `∫ loss f (x(n)(ω)) dμ(ω)` (`loss`), is at most
`(2 + 2 (K H m) ^ (1/2) / γ) ε + c γ ^ ((n / k) ^ (1/2) / (4 C) - 2) + 2 δ`. The integral is the
Bochner integral; `γ ^ h` is a natural power, and the other powers are real powers.

The sources' statement is corrected here. The 2013 paper's Corollary 1 (p. 24) reads: "Assume that
the diameters of the cells decrease exponentially fast, i.e., w(h) = cγ^h for some c > 0 and γ < 1.
Assume that the ν/3-near-optimality dimension is d = 0 and let C be the corresponding constant. Then
the expected loss of StoSOO run with parameters k, h_max = √(n/k), and δ > 0, is bounded as: E[R_n]
≤ (2 + 1/γ)ε + cγ^{√(n/k) min{0.5/C,1}−2} + 2δ. (10)", and its proof ends: "We obtain the upper
bound on the expected loss (10), by considering that by Lemma 1, ξ holds with probability 1 − δ and
|r_t| ≤ 1." The monograph's Theorem 4.7 (HAL version hal-00747575v5, Section 4.2.1, pp. 80–81)
reads: "Assume there exists a semi-metric ℓ such that Assumptions 1, 2, 3, 4 hold. Assume that the
diameter (measured with ℓ) of the cells decrease exponentially fast, i.e. δ(h) = cγ^h for some c > 0
and γ < 1. Assume that the ν/2-near-optimality dimension is d = 0 (and write C the corresponding
constant). Then the expected loss of StoSOO run with parameters k, h_max(t) = √(t/k), and η > 0, is
bounded as: E[r_n] ≤ (2 + 1/γ)√(log(n²/η)/(2k)) + cγ^{√(n/k) min(1/C,1)−1} + η. (4.6)" Its proof
(p. 81) takes "ε = √(2 log(n²/η)/k)", which is `2 (log (n² / η) / (2 k)) ^ (1/2)`, and "at least m =
n/k rounds (node expansions)", and ends, on the event ξ, with "(1 + 1/γ)ε + cγ^{√m min(1/C,1)−2}":
the factor `2 + 2/γ` in front of `(log (n² / η) / (2 k)) ^ (1/2)` and the exponent
`√(n/k) min(1/C, 1) − 2`, where the statement has `2 + 1/γ` and `− 1`. Both rest on the loss bounds
of the sources for StoSOO, the 2013 paper's Theorem 1 and the monograph's Theorem 4.6 applied to
StoSOO, which the published arguments do not establish for StoSOO; the loss of StoSOO
(`measureReal_loss_le_ge`) replaces them, and the high-probability bound
(`measureReal_loss_le_of_eq_mul_pow`) says what this changes: the factor `2 + 1/γ` becomes
`2 + 2 (K H m) ^ (1/2) / γ`, the exponent becomes `(n / k) ^ (1/2) / (4 C) - 2`, the depth is
`H = ⌊(n / k) ^ (1/2)⌋`, with `4 K H m ≤ k`, and the event of accurate estimates has probability at
least `1 - 2δ`. Here the rewards take their values in `[0, 1]`, while the 2013 paper allows
`|r_t| ≤ 1`, for which the same widths give a weaker concentration (see `measureReal_loss_le_ge`).
Off that event the loss is at most `1`, as `f` takes its values in `[0, 1]`, which gives the term
`2 δ`.

The integral is the Bochner integral of the scalar loss `ω ↦ loss f (x(n)(ω))`, which is `0` for
a function that is not integrable; the inequality holds in either case. If the scalar loss is a.e.
measurable, its bound in `[0, 1]` makes it integrable. The remarks of
`measureReal_loss_le_of_eq_mul_pow` on `c`, `γ`, `C`, the rule to break
ties, `ν` and the Lean hypotheses apply here too, and `hf01` says that `f` takes its values in
`[0, 1]`.
