# Invasion paradox on the cancer stem cell slow manifold

**Invasion paradox on the cancer stem cell slow manifold** (Shyntar et al., Theorem 1). Let
`F` be a volume-limitation function (`VolumeLimitation`: `F(0) = 1`, `F = 0` on `[1, ∞)`,
`F' < 0` on `[0, 1]`) that is moreover continuously differentiable on `[0, 1]`, let `α > 0` be the
tumour-cell death rate and `d > 0` the stem-cell motility, and let `f(u) = F(u + v_α(u)) u` be the
reaction term of the reduced equation `u_τ = d u_xx + f(u)` on the slow manifold. Write
`σ* = 2 √(d min(α, 1))` (`invasionSpeed d α`), that is `2 √(d α)` for `α < 1` and `2 √d` for
`α ≥ 1`. Then:

1. **Minimal front speed.** A travelling front `u(x, τ) = φ(x - σ τ)` with `0 < φ < 1`,
   `φ(-∞) = 1` and `φ(∞) = 0` (`IsTravellingFront`) exists exactly for `σ ≥ σ*`.
2. **Convergence to the minimal front.** Every classical solution `u` with values in `[0, 1]`
   (`IsReducedSolution`) whose initial data `u₀` are invasion data (`IsInvasionData`: continuous,
   nonincreasing, `u₀(-∞) = 1`, `u₀ = 0` to the right of some `x*`) converges in shape to a front
   `φ` of the minimal speed `σ*`: there is a position `m(τ)` with `m(τ) / τ → σ*` such that
   `u(x + m(τ), τ) → φ(x)` uniformly in `x ∈ ℝ` as `τ → ∞`.

So the invasion speed `σ*` increases with `α` up to `α = 1` and is constant beyond it
(`invasionSpeed_paradox`). Item 2 is the sense given here to "converges to a travelling wave
with minimum wave speed" in Theorem 1 of Shyntar et al., who derive the minimal speed
`2 √(d f'(0))` from the linear determinacy condition `f(u) ≤ f'(0) u`,
`f'(0) = F(v*_α) = min(α, 1)`. The continuity of `F'` on `[0, 1]` is a regularity hypothesis
added for the parabolic theory behind both statements; assumption A3 of Shyntar et al. asks for
differentiability with `F' < 0`. The nonexistence of fronts with `σ² < 4 d f'(0)` is
`not_isTravellingFront_of_sq_lt`.

## Sources

- Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767), Definition 2 and Theorem 1.
