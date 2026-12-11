# Expected loss of StoSOO for exponentially decreasing diameters, for a choice of the parameters

**Expected loss of StoSOO for exponentially decreasing diameters, for a choice of the
parameters.** Let `(X_{h,i}, x_{h,i})` be a hierarchical partition `P` of a set `X` with branching
factor `K`, let `ℓ` be a semi-metric on `X`, and let `f : X → ℝ` be locally smooth around a
maximizer with respect to `ℓ` (`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the cells
(`BoundsDiameters`) and decrease exponentially, `w h = c γ ^ h` for every `h ≥ 0`, with real numbers
`c` and `γ`, let the cells be well shaped for `ℓ` and `w` with constant `ν` (`WellShaped`), and let
`C` satisfy the `ν/3`-near-optimality condition up to `3 w 0` with `d = 0` for `f`
(`NearOptimalityCondition`). Assume that `f` takes its values in `[0, 1]`. Let `n ≥ 4` and `m` be
integers with `4 K m (log n) ^ (9/2) ≤ n`, let `k = ⌈n / (log n) ^ 3⌉`, `δ = n ^ (-1/2)` and
`H = ⌊(n / k) ^ (1/2)⌋`, such that at most `m` nodes of depth at most `H - 1` have the same center,
and let `τ` be a rule to break ties (`TieRule`). Let `μ` be a probability measure on a measurable
space `Ω`, and let `Z x u ω ∈ [0, 1]`, for `x ∈ X`, `u ∈ ℕ` and `ω ∈ Ω`, be reward stacks such that
the rewards `Z x u` with `x ∈ P_H` (the centers of the nodes of depth at most `H`) and `u < k` are
measurable, independent (`iIndepFun`) and of mean `f x`. For each `ω`, let the rewards `y ω` read
the stacks (`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run of StoSOO (`IsRun`) with the
rewards `y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`. Then the expected loss of the
returned point, `∫ loss f (x(n)(ω)) dμ(ω)` (`loss`), is at most `A + B + 2 / n ^ (1/2)`, where
`A = (5/4) ^ (1/2) (2 + 2 (K m) ^ (1/2) (log n) ^ (3/4) / γ) (log n) ^ 2 / n ^ (1/2)`,
`B = c γ ^ ((log n) ^ (3/2) / (4 · 2 ^ (1/2) C) - 2)` and `log` is the natural logarithm. The
integral is the Bochner integral; `γ ^ h` and `(log n) ^ 2` and `(log n) ^ 3` are natural powers,
and the other powers are real powers.

The sources' statement is corrected here. The 2013 paper's Corollary 2 (p. 24) reads: "For the
choice k = n/log³(n) and δ = 1/√n, we have: E[R_n] = O(log²(n)/√n).", and its proof says: "Now for n
bigger than a quantity exponential in C/log(1/γ), the second term in (10) becomes negligible and the
upper bound for this choice follows." The monograph's Theorem 4.7 (HAL version hal-00747575v5,
p. 81) adds: "In particular, for the choice k = n/(log n)³ and η = 1/√n, we have E[r_n] =
O((log n)²/√n)." Both follow from the bounds in expectation that the expected loss
(`integral_loss_le_of_eq_mul_pow`) replaces. With its factor `2 + 2 (K H m) ^ (1/2) / γ` and
`H ≤ (n / k) ^ (1/2) ≤ (log n) ^ (3/2)`, the first term `A` carries the factor
`(K m) ^ (1/2) (log n) ^ (3/4)`, which the sources' `(log n) ^ 2 / n ^ (1/2)` does not. The 2013
paper gives no explicit bound for its "quantity exponential in C/log(1/γ)". Here `k` is the integer
`⌈n / (log n) ^ 3⌉`, the hypothesis `4 K H m ≤ k` of the expected loss follows from the explicit
threshold `n ≥ 4` and `4 K m (log n) ^ (9/2) ≤ n`, which is this formalization's, and the second
term is kept in the bound rather than neglected.

Informally, for fixed `K`, `c`, `C` and `0 < γ < 1`, the term `B` decreases faster than every power
of `n`, and with `m = 1`, for distinct centers of the nodes of depth at most `H - 1`, the bound is
of order `(log n) ^ (11/4) / n ^ (1/2)`. Two nodes of the same depth have distinct centers, so
`m = H` always satisfies `hm`; this specialization also requires `4 K H (log n) ^ (9/2) ≤ n`, and
then, since `H ≤ (log n) ^ (3/2)`, the bound is of order `(log n) ^ (7/2) / n ^ (1/2)`. For `γ = 1`,
which the statement allows, `B` is the constant `c`, and only `A` has these rates. These rates are
not proved here. The remarks of `measureReal_loss_le_of_eq_mul_pow` apply here too.
