/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification

/-!
# Optimal-control identification of parameters in a nonlocal Cahn–Hilliard tumour model

Rocca, Scarpa and Signori's main theorem for the identification problem `(CP)_{ε,τ}` of
`Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification`, with both regularizations
`ε ∈ (0, ε₀)` and `τ ∈ (0, 1)` in force and without active transport (`ηmax = 0`): the state
system is well posed in the strong sense, the identification problem has a minimizer, the
control-to-state map is Fréchet differentiable on the admissible box with the linearized system as
derivative, the adjoint system is well posed, and every optimal control satisfies the first-order
variational inequality. The standalone minimizer statement also covers the full admissible box,
without restricting the active-transport bound.

## References

* E. Rocca, L. Scarpa and A. Signori, "Parameter identification for nonlocal phase field models
  for tumor growth via optimal control and asymptotic analysis", *Math. Models Methods Appl.
  Sci.* 31 (2021) 2643–2694, <https://doi.org/10.1142/s0218202521500585>; preprint
  arXiv:2009.11159v1, whose numbering is used: Theorems 2.2, 3.1, 3.2, 3.3, 3.4 and 3.6.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardIdentificationWanted

/-- **Parameter identification in the nonlocal Cahn–Hilliard tumour model** (Rocca, Scarpa and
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

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, the case `ηmax = 0` of Theorems 2.2, 3.1, 3.2,
3.3, 3.4 and 3.6, with Fréchet differentiability relative to `U_ad`: Theorem 2.2 (well-posedness,
citing Scarpa and Signori), Theorem 3.1 (minimizer), Theorems 3.2 and 3.3 (linearized system and
Fréchet differentiability), Theorem 3.4 (adjoint system) and Theorem 3.6 (variational inequality
(3.77)).
-/
public theorem_wanted nonlocalCahnHilliard_parameterIdentification {d : ℕ} (M : ModelData d)
    (c : CostData d) (hM : Assumptions M) (hη : M.ηmax = 0) (hc : c.Admissible M) {C₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hconv : ∀ r ∈ potentialDomain M.ℓ, C₀ ≤ aLower M + deriv (deriv M.F) r)
    {ε τ : ℝ} (hε : 0 < ε) (hεε₀ : ε < epsZero M C₀) (hτ : 0 < τ) (hτ₁ : τ < 1)
    {φ₀ μ₀ σ₀ : E d → ℝ} {r₀ : ℝ} (h₀ : InitialData M φ₀ μ₀ σ₀ r₀) :
    (∀ u ∈ Uad M, Nonempty (StateSolution M ε τ φ₀ μ₀ σ₀ u) ∧
      ∀ S S' : StateSolution M ε τ φ₀ μ₀ σ₀ u, AEEqOnCyl M.Ω M.T S.φ S'.φ ∧
        AEEqOnCyl M.Ω M.T S.μ S'.μ ∧ AEEqOnCyl M.Ω M.T S.σ S'.σ) ∧
    (∃ (u : ℝ × ℝ × ℝ × ℝ) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u), IsOptimal M c S) ∧
    (IsC2Bounded M.f →
      (∀ ubar ∈ Uad M, ∀ Sbar : StateSolution M ε τ φ₀ μ₀ σ₀ ubar,
        (∀ h : ℝ × ℝ × ℝ × ℝ, Nonempty (LinearizedSolution Sbar h) ∧
          ∀ L L' : LinearizedSolution Sbar h, AEEqOnCyl M.Ω M.T L.ξ L'.ξ ∧
            AEEqOnCyl M.Ω M.T L.ν L'.ν ∧ AEEqOnCyl M.Ω M.T L.ζ L'.ζ) ∧
        (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ × ℝ × ℝ × ℝ, ‖h‖ < ρ → ubar + h ∈ Uad M →
          ∀ (S : StateSolution M ε τ φ₀ μ₀ σ₀ (ubar + h)) (L : LinearizedSolution Sbar h),
            xNorm M.Ω M.T (S.φ - Sbar.φ - L.ξ) (S.μ - Sbar.μ - L.ν) (S.σ - Sbar.σ - L.ζ) ≤
              ENNReal.ofReal (δ * ‖h‖)) ∧
        Nonempty (AdjointSolution c Sbar) ∧
          ∀ a a' : AdjointSolution c Sbar, AEEqOnCyl M.Ω M.T a.p a'.p ∧
            AEEqOnCyl M.Ω M.T a.q a'.q ∧ AEEqOnCyl M.Ω M.T a.r a'.r) ∧
      ∀ (ubar : ℝ × ℝ × ℝ × ℝ) (Sbar : StateSolution M ε τ φ₀ μ₀ σ₀ ubar), IsOptimal M c Sbar →
        ∀ a : AdjointSolution c Sbar, ∀ v ∈ Uad M, 0 ≤ viLhs c Sbar a v)

/-- **Existence of a minimizer over the full parameter box.** Let `M` satisfy the standing
assumptions (`d ∈ {2, 3}`, a smooth bounded domain, `T > 0` and A1–A5, A7), and let `c` satisfy
C1–C3. Assume `C₀ > 0` and `a_* + F'' ≥ C₀` on `(-ℓ, ℓ)`, fix `0 < ε < ε₀` and `0 < τ < 1`,
and take initial data satisfying (2.13), as in `InitialData M φ₀ μ₀ σ₀ r₀`. Then there is an
admissible quadruple `(P, χ, η, C)` and a corresponding strong state whose tracking cost is at
most that of every admissible quadruple and strong state for the same initial data. The bound
`ηmax` need not be zero, and the minimizing `η` is not required to be positive.

Source: Rocca–Scarpa–Signori, [arXiv:2009.11159v1](https://arxiv.org/abs/2009.11159v1),
Theorem 3.1 and its proof, with Theorem 2.2 and (2.13)–(2.16) for the strong states. -/
public theorem_wanted nonlocalCahnHilliard_exists_optimal_fullBox {d : ℕ} (M : ModelData d)
    (c : CostData d) (hM : Assumptions M) (hc : c.Admissible M) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hconv : ∀ r ∈ potentialDomain M.ℓ, C₀ ≤ aLower M + deriv (deriv M.F) r)
    {ε τ : ℝ} (hε : 0 < ε) (hεε₀ : ε < epsZero M C₀) (hτ : 0 < τ) (hτ₁ : τ < 1)
    {φ₀ μ₀ σ₀ : E d → ℝ} {r₀ : ℝ} (h₀ : InitialData M φ₀ μ₀ σ₀ r₀) :
    ∃ (u : ℝ × ℝ × ℝ × ℝ) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u), IsOptimal M c S

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardIdentificationWanted
