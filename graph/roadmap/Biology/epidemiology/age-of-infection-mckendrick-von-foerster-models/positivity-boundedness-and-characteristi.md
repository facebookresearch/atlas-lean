# Positivity, boundedness and characteristic roots of the logistic delay epidemic equation

**Positivity, boundedness and characteristic roots of the logistic delay epidemic
equation** (Sauer 2025; theorem numbers of the journal version, with those of arXiv:2206.03133
in brackets where they differ). Let `β, γ, τ > 0` be the infection rate, the recovery rate and
the infectious period, and let `β̃ = β τ`, `β* = β / (β + γ)`, `b = β̃ β*`, `ρ = γ / β`, `c = ρ b`
(which equals `β̃ γ / (β + γ)`), `B = ρ b e^b` and `k(x) = √(c² e^{-2x} - (x + b)²)`. Then:

1. (Section 3) If a solution `F` of `F'(t) = F(t) {β [1 - F(t)] - γ F(t - τ)}` (`IsSolution`,
   with any history) converges to a limit `L ≠ 0` as `t → ∞`, then `L = β / (β + γ)`.
2. (Theorems 4.1 and 4.2) Let `φ` be continuous and positive on `[-1, 0]` and `f₀ = φ(0)`. The
   scaled equation `f'(t) = β̃ f(t) {1 - β* f(t) - γ* f(t - 1)}`, `γ* = γ / (β + γ)`, has a
   solution with history `φ` (`IsScaledSolution`), and every such solution satisfies
   `0 < f(t) < f₀ / (β* f₀ + (1 - β* f₀) e^{-β̃ t})` for `t > 0`; hence `f(t) < max f₀ (1/β*)`
   for `t > 0` and, for every `δ > 0`, `f(t) < 1/β* + δ` for all large `t`; and if `f(t)`
   converges as `t → ∞`, its limit is `1`.
3. (Theorem 6.4 [6.1], with Lemma 6.1, Propositions 6.2 [6.1] and 6.3(c) [6.2(c)] and
   eq. (6.4)) Assume `B > 1`. All zeros of the characteristic function
   `h(s) = s + b (1 + ρ e^{-s})` (`charFun b ρ`) are simple (`h'(s) ≠ 0`), and all lie in a
   half-plane `Re s < p` for some `p > 0`. There is a unique real `x_M > -b` with
   `c e^{-x_M} = x_M + b`, and: `c² e^{-2x} - (x + b)² ≥ 0` for `x ≤ x_M`; for `x ≤ x_M`,
   `k(x) = 0` iff `x = x_M`; every zero `s` of `h` with `Im s ≠ 0` has `Re s ≤ x_M` and
   `|Im s| = k(Re s)`; there is a strictly decreasing sequence `x_n → -∞` with `x_n < x_M`,
   `k(x_n) > 0` and `h(x_n + i k(x_n)) = h(x_n - i k(x_n)) = 0`; and `x_M > 0` iff `ρ > 1`, which
   holds iff `γ > β`.
4. (Corollary 8.3 [8.1], under the standing assumption (6.5) `B > 1`) Assume `B > 1`, that
   every zero of `h` has negative real part, and `c < π`. There are `μ > 0` and `K` such that, for
   every `M`, every solution `ε` of `ε'(t) + b ε(t) + c ε(t - 1) = 0`
   (`IsLinearSolution b c 0`) whose history is continuous on `[-1, 0]` and bounded there in
   absolute value by `M` satisfies `|ε(t)| ≤ K M e^{-μ t}` for all `t ≥ 0`: the solutions decay
   to `0` exponentially, uniformly in the history.
5. (Theorem 9.1, under (6.5)) Under the hypotheses of 4, let `φ` be continuous and positive on
   `[-1, 0]`, `f` a solution of the scaled equation with history `φ`, and `ε₀` a solution of
   `ε'(t) + b ε(t) + c ε(t - 1) = 0` with history `φ - 1`. If
   `v(t) = -(f(t) - 1) [b (f(t) - 1) + c (f(t - 1) - 1)]` converges as `t → ∞`, then
   `f(t) - 1 - ε₀(t) → 0`. Here `f - 1` solves the linear equation forced by `v` with history
   `φ - 1` (`IsScaledSolution.isLinearSolution_deviation`), so `f - 1 - ε₀` is the response to
   `v` from the zero history.
