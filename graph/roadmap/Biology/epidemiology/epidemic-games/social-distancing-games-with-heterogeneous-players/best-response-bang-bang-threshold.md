# Bang-bang threshold best responses in the social distancing game

Fix one player, `N`
decision intervals, an infection rate `r > 0`, action bounds `uMin ≤ uMax` and the aggregates of
the intervals as data: `I k = I^f_k > 0` and `ubar k = ū_k`. Write `U = [uMin, uMax]^N`
(`actionSet`), `J̃_b = auxCost r b I ubar`, `f = exposureValue r uMin uMax I ubar`,
`A_m = r * uMin * ∑ k, I k` and `A_M = r * uMax * ∑ k, I k`. Then:

* **Reduction of `J_i`.** Let `t_0 < ⋯ < t_N` be decision times, `s > 0`, and `IfF`, `ubarF`
  time functions with `I k = ∫_{t_k}^{t_{k+1}} IfF` and `ubar k = ∫_{t_k}^{t_{k+1}} ubarF`, both
  integrable on each `[t_k, t_{k+1}]` and `IfF` continuous on each `(t_k, t_{k+1})`. Let each
  `u ∈ U` have a function `S u`, continuous on `[t_0, t_N]`, with `S u t_0 = S₀`, that solves
  `Ṡ(τ) = -r u(τ) S(τ) IfF(τ)` on each `(t_k, t_{k+1})`, where `u(τ) = piecewiseAction t u τ` is
  `u k` on `[t_k, t_{k+1})`. Then for `u ∈ U`: `S u t_N = S₀ exp(-r ∫_{t_0}^{t_N} u IfF)`, that
  integral is `∑ k, u k * I k`, and `G (1 - S u t_N) - s ∫_{t_0}^{t_N} u ubarF = G + s J̃_b(u)`
  with `b = S₀ G / s`; and `u ∈ U` minimizes this cost over `U` iff it minimizes `J̃_b`.
* **(1)** If `0 ≤ b` and (`0 < b` or every `ubar k ≠ 0`), every minimizer `u ∈ U` of `J̃_b`
  over `U` has every `u k ∈ {uMin, uMax}`.
* **(2)** For every `b`, `⨅ u ∈ U, J̃_b u = ⨅ A, (-b e^{-A} + f A)` in `EReal`, and `u ∈ U`
  minimizes `J̃_b` over `U` iff some `A` minimizes `A ↦ -b e^{-A} + f A` over `ℝ` with
  `∑ k, u k * I k = A / r` and `f A = -∑ k, u k * ubar k`.
* **(3)** `f A = ⊤` for `A ∉ [A_m, A_M]`, and there is `φ : ℝ → ℝ` with `f = φ` on `[A_m, A_M]`
  that is continuous and convex on `[A_m, A_M]`, antitone there when every `ubar k ≥ 0`, and
  affine on each `[a_j, a_{j+1}]` for some `p ≤ N` and monotone `a_0 ≤ ⋯ ≤ a_p` with `a_0 = A_m`
  and `a_p = A_M`.
* **(4)** Under the hypotheses of (1), the set of minimizers in `U` has at most `N + 1` elements.
* **(5)** Under the hypotheses of (1), for every minimizer `u ∈ U` there is `λ'` with `u k = uMin`
  whenever `ubar k / I k ≤ λ'` and `u k = uMax` whenever `λ' < ubar k / I k`.
* **(Corollary 1)** If `0 ≤ b`, then for `λ'` in `Λ = {ubar k / I k} ∪ {0}` such that
  `J̃_b (thresholdAction uMin uMax λ' I ubar) ≤ J̃_b (thresholdAction uMin uMax μ I ubar)` for
  every `μ ∈ Λ`, the action `thresholdAction uMin uMax λ' I ubar` lies in `U` and minimizes
  `J̃_b` over `U`.
* **(Proposition 2)** If `0 ≤ b₁ < b₂` and `u₁, u₂ ∈ U` minimize `J̃_{b₁}` and `J̃_{b₂}` over
  `U`, then `r ∑ k, u₂ k * I k ≤ r ∑ k, u₁ k * I k` and `u₂ ≤ u₁` coordinatewise. If `u₁, u₂ ∈ U`
  both minimize `J̃_b` and the hypotheses of (1) hold, then `u₁ ≤ u₂` or `u₂ ≤ u₁`.

The hypothesis of (1), (4), (5) and the comparability is needed: for `b = 0`, `uMin < uMax` and
some `ubar k = 0`, `J̃_b` does not depend on `u k`, so changing the `k`-th entry of a minimizer
within `[uMin, uMax]` gives another minimizer, and (1), (4) and (5) fail; with two such periods
`j ≠ k`, the minimizers that play `uMin` at `j` and `uMax` at `k`, and the reverse, are not
comparable. In the source's model `κ > 0` and `u_m > 0`, so every `ū_k > 0`; this gives that
hypothesis and the hypothesis of the antitone clause of (3).

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, Dynamic Games and Applications 12 (2022), 214–236: Equations (1), (6) and (7), Assumption 2 and the remark before Equation (8) for the reduction; Equations (9) and (10) and Proposition 1 for (1)–(5), including in (3) that `f = ∞` outside `[A_m, A_M]` and that `f` has at most `N` affine pieces; Corollary 1; Proposition 2. The cases with some `ubar k ≤ 0`, the hypotheses "`0 < b` or every `ubar k ≠ 0`" and "every `ubar k ≥ 0`", and the regularity hypotheses on `IfF` and `ubarF`: not stated in the cited source, which takes `κ`, `u_m` and `u_M` positive, so that every `ū_k > 0`. Reading "piecewise affine with at most `N` pieces" as a monotone subdivision of `[A_m, A_M]` into `p ≤ N` intervals with `f` affine on each: standard.
