/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Well-posedness, stability and optimal therapies in colon cancer Fokker–Planck control

Roy and Pal's results on the Fokker–Planck control problem of
`Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck`, for a bounded Lipschitz domain
`Ω ⊆ ℝ⁴₊` and admissible therapies `U ∈ U_ad`: the state system has a unique weak solution in
`L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))`, and it is nonnegative for nonnegative `f₀ ∈ H¹(Ω)`
(Proposition 3.1); every state satisfies the `L²` stability bound (3.12) (Proposition 3.3); and
the tracking cost (3.11) has a minimizer over `U_ad` whose state lies in `C([0, T_f]; H¹(Ω))`
(Theorem 3.1). Conservation of mass (Proposition 3.2) is
`MathlibExt.Analysis.PDE.NoFluxFokkerPlanck.integral_eq_integral_initial`.

The statements take model coefficients with `k > 0` and `s > 0`, dispersions `σⱼ > 0` and dose
bounds `Dᵢ > 0`. Well-posedness (Proposition 3.1) and the existence of optimal therapies
(Theorem 3.1) also take a final time `T_f > 0` and a nonnegative initial density `f₀ ∈ H¹(Ω)`,
and Theorem 3.1 takes cost weights `ν₁ ≥ 0` and `ν₂ ≥ 0` and a target density `f* ∈ L²(Q)`.
The norm `‖S⁻¹‖₂` of (3.12) is the operator norm of the matrix `S⁻¹ = diag(σ₁⁻¹, …, σ₄⁻¹)` on
Euclidean `ℝ⁴` (`Matrix.Norms.L2Operator`).

## References

* S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune response
  using a Fokker-Planck framework", arXiv:2209.03812 (2022): Section 3.2 (the Fokker–Planck
  system (3.7)–(3.10), the admissible set `U_ad` and the cost (3.11)) and Section 3.3
  (Propositions 3.1–3.3, the bound (3.12), and Theorem 3.1). Published as "Optimal Personalized
  Therapies in Colon Cancer Induced Immune Response using a Fokker-Planck Framework",
  *Mathematics and Computer Science Volume 2* (2023), 33–47,
  <https://doi.org/10.1002/9781119896715.ch3>; numbering here follows arXiv:2209.03812.
-/

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder MemCSobolev)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ColonCancerFokkerPlanckWanted

/-- **Existence, uniqueness and nonnegativity of the Fokker–Planck state** (Roy and Pal,
Proposition 3.1). Let `Ω ⊆ ℝ⁴` be a bounded Lipschitz domain (`IsBoundedLipschitzDomain`)
contained in the closed orthant `ℝ⁴₊ = {x | 0 ≤ x i for every i}`, let the model coefficients
`P` have `k > 0` and `s > 0`, let the dispersions satisfy `σⱼ > 0` for every `j`, let `T_f > 0`,
let the dose bounds satisfy `Dᵢ > 0` for both `i`, let `U` be an admissible therapy
(`U ∈ admissibleControls T_f D`), and let `f₀ ∈ H¹(Ω)` (`MemH1On`) with `f₀ ≥ 0` almost everywhere
in `Ω`. Then the Fokker–Planck system for `U` has a weak solution `f` (`IsStateSolution`, a
solution in `L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))`) with `f(t) ≥ 0` almost everywhere in `Ω`
for every `t ∈ [0, T_f]`, and every weak solution `g` for the same data has `g(t) = f(t)` almost
everywhere in `Ω` for every `t ∈ [0, T_f]`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Proposition 3.1. -/
public theorem_wanted existsUnique_nonneg_stateSolution (P : Params) {σ : Fin 4 → ℝ}
    {Ω : Set (E 4)} {Tf : ℝ} {D : Fin 2 → ℝ} {U : ℝ → Fin 2 → ℝ} {f₀ : E 4 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hΩp : ∀ x ∈ Ω, ∀ i, 0 ≤ x i) (hk : 0 < P.k)
    (hs : 0 < P.s) (hσ : ∀ j, 0 < σ j) (hTf : 0 < Tf) (hD : ∀ i, 0 < D i)
    (hU : U ∈ admissibleControls Tf D) (hf₀ : MemH1On Ω f₀)
    (hf₀p : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f₀ x) :
    ∃ f : ℝ → E 4 → ℝ, IsStateSolution P σ Ω Tf U f₀ f ∧
      (∀ t ∈ Icc 0 Tf, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f t x) ∧
        ∀ g : ℝ → E 4 → ℝ, IsStateSolution P σ Ω Tf U f₀ g →
          ∀ t ∈ Icc 0 Tf, g t =ᵐ[volume.restrict Ω] f t

/-- **`L²` stability of the Fokker–Planck state** (Roy and Pal, Proposition 3.3). Let `Ω ⊆ ℝ⁴` be
a bounded Lipschitz domain (`IsBoundedLipschitzDomain`) contained in the closed orthant
`ℝ⁴₊ = {x | 0 ≤ x i for every i}`, let the model coefficients `P` have `k > 0` and `s > 0`, let
the dispersions satisfy `σⱼ > 0` for every `j`, let the dose bounds satisfy `Dᵢ > 0` for both
`i`, let `U` be an admissible therapy (`U ∈ admissibleControls T_f D`), and let `f` be a weak
solution of the Fokker–Planck system for `U` with initial density `f₀` (`IsStateSolution`). Then
for every `t ∈ [0, T_f]`,
`‖f(t)‖_{L²(Ω)} ≤ ‖f₀‖_{L²(Ω)} exp(‖S⁻¹‖₂² N² t)`,
where `‖S⁻¹‖₂` is the Euclidean operator norm of `S⁻¹ = diag(σ₁⁻¹, …, σ₄⁻¹)` and
`N = driftSup P Ω D` is the supremum of `|F(x, v)|` over `x ∈ Ω` and doses `v ∈ [0, D₁] × [0, D₂]`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Proposition 3.3,
(3.12). -/
public theorem_wanted eLpNorm_le_exp (P : Params) {σ : Fin 4 → ℝ} {Ω : Set (E 4)} {Tf : ℝ}
    {D : Fin 2 → ℝ} {U : ℝ → Fin 2 → ℝ} {f₀ : E 4 → ℝ} {f : ℝ → E 4 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hΩp : ∀ x ∈ Ω, ∀ i, 0 ≤ x i) (hk : 0 < P.k)
    (hs : 0 < P.s) (hσ : ∀ j, 0 < σ j) (hD : ∀ i, 0 < D i) (hU : U ∈ admissibleControls Tf D)
    (hf : IsStateSolution P σ Ω Tf U f₀ f) {t : ℝ} (ht : t ∈ Icc 0 Tf) :
    eLpNorm (f t) 2 (volume.restrict Ω) ≤
      eLpNorm f₀ 2 (volume.restrict Ω) *
        ENNReal.ofReal (Real.exp
          (‖(Matrix.diagonal fun j => (σ j)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ)‖ ^ 2 *
            driftSup P Ω D ^ 2 * t))

/-- **Existence of optimal combination therapies** (Roy and Pal, Theorem 3.1). Let `Ω ⊆ ℝ⁴` be a
bounded Lipschitz domain (`IsBoundedLipschitzDomain`) contained in the closed orthant
`ℝ⁴₊ = {x | 0 ≤ x i for every i}`, let the model coefficients `P` have `k > 0` and `s > 0`, let
the dispersions satisfy `σⱼ > 0` for every `j`, let `T_f > 0`, let the dose bounds satisfy
`Dᵢ > 0` for both `i`, let the cost weights satisfy `ν₁ ≥ 0` and `ν₂ ≥ 0` (the weight `α` is any
real number), let the target density satisfy `f* ∈ L²(Q)` with `Q = (0, T_f) × Ω`, and let
`f₀ ∈ H¹(Ω)` (`MemH1On`) with `f₀ ≥ 0` almost everywhere in `Ω`. Then there are an admissible
therapy `U* ∈ U_ad` (`admissibleControls T_f D`) and a weak solution `f_opt` of the Fokker–Planck
system for `U*` (`IsStateSolution`) with `f_opt ∈ C([0, T_f]; H¹(Ω))` (`MemCSobolev 1`) such that
`J(f_opt, U*) ≤ J(g, U)` (`cost`) for every `U ∈ U_ad` and every weak solution `g` of the
Fokker–Planck system for `U`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Theorem 3.1, with the
cost (3.11). -/
public theorem_wanted exists_optimalTherapy (P : Params) {σ : Fin 4 → ℝ} {Ω : Set (E 4)}
    {Tf : ℝ} {D : Fin 2 → ℝ} {f₀ : E 4 → ℝ} {α ν₁ ν₂ : ℝ} {fstar : ℝ → E 4 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hΩp : ∀ x ∈ Ω, ∀ i, 0 ≤ x i) (hk : 0 < P.k)
    (hs : 0 < P.s) (hσ : ∀ j, 0 < σ j) (hTf : 0 < Tf) (hD : ∀ i, 0 < D i) (hν₁ : 0 ≤ ν₁)
    (hν₂ : 0 ≤ ν₂) (hfstar : MemLp (Function.uncurry fstar) 2 (volume.restrict (cylinder Tf Ω)))
    (hf₀ : MemH1On Ω f₀) (hf₀p : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f₀ x) :
    ∃ Uopt ∈ admissibleControls Tf D, ∃ fopt : ℝ → E 4 → ℝ,
      IsStateSolution P σ Ω Tf Uopt f₀ fopt ∧ MemCSobolev 1 Tf Ω fopt ∧
        ∀ U ∈ admissibleControls Tf D, ∀ g : ℝ → E 4 → ℝ, IsStateSolution P σ Ω Tf U f₀ g →
          cost Ω Tf α ν₁ ν₂ fstar fopt Uopt ≤ cost Ω Tf α ν₁ ν₂ fstar g U

end WantedExt.Biology.CancerGenomics.ColonCancerFokkerPlanckWanted
