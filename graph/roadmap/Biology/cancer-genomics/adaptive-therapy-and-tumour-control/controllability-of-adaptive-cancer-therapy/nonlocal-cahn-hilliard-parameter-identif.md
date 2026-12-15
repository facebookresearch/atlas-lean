# Parameter identification in the nonlocal Cahn–Hilliard tumour model

**Parameter identification in the nonlocal Cahn–Hilliard tumour model** (Rocca, Scarpa and
Signori, Theorems 2.2, 3.1, 3.2, 3.3, 3.4 and 3.6). Let the model data `M` satisfy the standing
assumptions (`Assumptions M`: `d ∈ {2, 3}`, `Ω` a smooth bounded domain, `T > 0` and A1–A5, A7),
with no active transport, `ηmax = 0` (so every admissible control has `η = 0`), let the cost data
`c` satisfy C1–C3 (`c.Admissible M`), let `C₀ > 0` with `a_* + F''(r) ≥ C₀` for every
`r ∈ (-ℓ, ℓ)`, let `0 < ε < ε₀` (`epsZero M C₀`) and `0 < τ < 1` (A6), and let the initial data
`(φ₀, μ₀, σ₀)` satisfy (2.13) with level `r₀` (`InitialData M φ₀ μ₀ σ₀ r₀`). Then:

1. **Well-posedness.** For every `u ∈ U_ad` there is a strong solution of the state system, and
   any two agree a.e. on `Q`.
2. **Existence of a minimizer.** Some control `u` with a strong solution `S` is optimal for
   `(CP)_{ε,τ}` (`IsOptimal`).

If moreover `f ∈ C²_b(ℝ)` (assumption C4, `IsC2Bounded M.f`), then for every `ū ∈ U_ad` with strong
solution `S̄`:

3. **Linearized system.** For every increment `h ∈ ℝ⁴` the linearized system around `S̄` has a
   solution, and any two agree a.e. on `Q`.
4. **Fréchet differentiability.** For every `δ > 0` there is `ρ > 0` such that, for every `h` with
   `‖h‖ < ρ` and `ū + h ∈ U_ad`, every strong solution `S` for `ū + h` and every linearized
   solution `L` for `h` satisfy `‖S - S̄ - L‖_X ≤ δ ‖h‖` (`xNorm` of the three remainders): the
   control-to-state map `U_ad → X` is Fréchet differentiable within `U_ad` at `ū`, with derivative
   `h ↦ (ξ, ν, ζ)`.
5. **Adjoint system.** The adjoint system for `S̄` and `c` has a solution, and any two agree a.e.
   on `Q`.
6. **First-order condition.** If `S̄` is optimal, then every adjoint solution `(p, q, r)` for `S̄`
   satisfies the variational inequality `viLhs c S̄ (p, q, r) v ≥ 0` for every `v ∈ U_ad`.

`‖h‖` is the sup norm of `ℝ⁴` and `‖·‖_X` (`xNorm`) an equivalent norm of `X`, which does not
change Fréchet differentiability.

## Sources

- Rocca–Scarpa–Signori, arXiv:2009.11159, the case `ηmax = 0` of Theorems 2.2, 3.1, 3.2, 3.3, 3.4 and 3.6, with Fréchet differentiability relative to `U_ad`: Theorem 2.2 (well-posedness, citing Scarpa and Signori), Theorem 3.1 (minimizer), Theorems 3.2 and 3.3 (linearized system and Fréchet differentiability), Theorem 3.4 (adjoint system) and Theorem 3.6 (variational inequality (3.77)).
