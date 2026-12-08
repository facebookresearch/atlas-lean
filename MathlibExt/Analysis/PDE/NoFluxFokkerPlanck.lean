/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.PDE.CylinderSobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Weak solutions of no-flux Fokker–Planck problems

`IsNoFluxWeakSolution Ω T_f σ V f₀ f`: for a set `Ω ⊆ ℝⁿ`, a final time `T_f`, dispersions
`σ = (σ₁, …, σₙ)` and a drift field `V : ℝ → ℝⁿ → ℝⁿ`, the map `f` is a weak solution of the
Fokker–Planck equation `∂ₜf + ∇ · (V f) = ½ ∑ⱼ σⱼ² ∂ⱼ²f` in `Q = (0, T_f) × Ω` with the no-flux
boundary condition `(σⱼ² ∂ⱼf / 2 - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and initial density `f₀`, in the class
`L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))`. The theorem `integral_eq_integral_initial` (conservation
of mass) tests the weak form against a function equal to `1` near a bounded `Ω`.

## Conventions

* `ℝⁿ = EuclideanSpace ℝ (Fin n)`. A time-dependent density is a map `f : ℝ → ℝⁿ → ℝ`, `f t`
  being its profile at time `t`; space-time integrals are over `cylinder T_f Ω = (0, T_f) × Ω`
  (time first) with Lebesgue measure.
* Spatial test functions are those of `IsTestFunctionOn univ`, smooth with compact support in
  `ℝⁿ`; they need not vanish on `∂Ω`. Weak derivatives are those of
  `MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn`, and `C([0, T_f]; L²(Ω))` is
  `MemCSobolev 0`.
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable.

## References

* S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune response
  using a Fokker-Planck framework", arXiv:2209.03812 (2022): Section 3.2 (the Fokker–Planck
  equation (3.7), the flux (3.8)–(3.9) and the no-flux condition (3.10)) and Section 3.3
  (Proposition 3.1, the solution class, and Proposition 3.2, conservativeness), for the colon
  cancer–immune drift of `Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck`.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder IsWeakDerivOn MemCSobolev)

@[expose] public section

namespace MathlibExt.Analysis.PDE.NoFluxFokkerPlanck

/-- **Weak solution of a no-flux Fokker–Planck problem.** For `Ω ⊆ ℝⁿ`, a final time `T_f`,
dispersions `σ = (σ₁, …, σₙ)`, a drift field `V : ℝ → ℝⁿ → ℝⁿ` and an initial density `f₀`, a
map `f : ℝ → ℝⁿ → ℝ` is a weak solution of `∂ₜf + ∇ · (V f) = ½ ∑ⱼ σⱼ² ∂ⱼ²f` in
`Q = (0, T_f) × Ω` with `(σⱼ² ∂ⱼf / 2 - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and `f(0) = f₀` if

* `f₀ ∈ L²(Ω)`, `f ∈ C([0, T_f]; L²(Ω))` (`MemCSobolev 0`) and `f ∈ L²(Q)`;
* there are `Dⱼf ∈ L²(Q)` such that, for almost every `t ∈ (0, T_f)` and every `j`, `Dⱼf t` is
  the weak partial derivative `∂ⱼ(f t)` on `Ω` (`IsWeakDerivOn Ω (Pi.single j 1)`);
* for every test function `ψ` on `ℝⁿ` (`IsTestFunctionOn univ`) and every `t ∈ [0, T_f]`,
  `∫_Ω f(t) ψ = ∫_Ω f₀ ψ - ∫₀ᵗ ∫_Ω ∑ⱼ (σⱼ² Dⱼf(τ) / 2 - Vⱼ(τ) f(τ)) ∂ⱼψ dx dτ`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.7)–(3.10), and
Section 3.3, Proposition 3.1 (the class `L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))`). -/
def IsNoFluxWeakSolution {n : ℕ} (Ω : Set (E n)) (Tf : ℝ) (σ : Fin n → ℝ)
    (V : ℝ → E n → E n) (f₀ : E n → ℝ) (f : ℝ → E n → ℝ) : Prop :=
  MemLp f₀ 2 (volume.restrict Ω) ∧ MemCSobolev 0 Tf Ω f ∧
    MemLp (Function.uncurry f) 2 (volume.restrict (cylinder Tf Ω)) ∧
    ∃ Df : Fin n → ℝ → E n → ℝ,
      (∀ j, MemLp (Function.uncurry (Df j)) 2 (volume.restrict (cylinder Tf Ω))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 Tf), ∀ j,
        IsWeakDerivOn Ω (Pi.single j 1) (f t) (Df j t)) ∧
      ∀ ψ : E n → ℝ, IsTestFunctionOn univ ψ → ∀ t ∈ Icc 0 Tf,
        ∫ x in Ω, f t x * ψ x = (∫ x in Ω, f₀ x * ψ x) -
          ∫ τ in Ioo 0 t, ∫ x in Ω,
            ∑ j, (σ j ^ 2 / 2 * Df j τ x - V τ x j * f τ x) * partialDeriv j ψ x

/-- **Conservation of mass** (Roy and Pal, Proposition 3.2). Let `Ω ⊆ ℝⁿ` be bounded and
measurable, `T_f` a final time, `σ` dispersions, `V : ℝ → ℝⁿ → ℝⁿ` a drift field and `f₀` an
initial density. Every weak solution `f` of the no-flux Fokker–Planck problem
(`IsNoFluxWeakSolution Ω T_f σ V f₀ f`) satisfies `∫_Ω f(x, t) dx = ∫_Ω f₀(x) dx` for every
`t ∈ [0, T_f]`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Proposition 3.2. -/
theorem integral_eq_integral_initial {n : ℕ} {Ω : Set (E n)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {Tf : ℝ} {σ : Fin n → ℝ} {V : ℝ → E n → E n} {f₀ : E n → ℝ}
    {f : ℝ → E n → ℝ} (hf : IsNoFluxWeakSolution Ω Tf σ V f₀ f) {t : ℝ} (ht : t ∈ Icc 0 Tf) :
    ∫ x in Ω, f t x = ∫ x in Ω, f₀ x := by
  obtain ⟨-, -, -, Df, -, -, hweak⟩ := hf
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E n)
  let φ : ContDiffBump (0 : E n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hin : ∀ x ∈ Ω, x ∈ Metric.ball (0 : E n) (|R| + 1) := fun x hx => by
    have := hR hx
    simp only [Metric.mem_ball] at this ⊢
    linarith [le_abs_self R]
  have h1 : ∀ x ∈ Ω, φ x = 1 := fun x hx =>
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hin x hx))
  have hd : ∀ x ∈ Ω, ∀ j, partialDeriv j φ x = 0 := by
    intro x hx j
    have hev : (φ : E n → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hin x hx)] with y hy
      exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [partialDeriv, hev.fderiv_eq]
  have htest : IsTestFunctionOn univ (φ : E n → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have key := hweak φ htest t ht
  have hinner : ∀ τ, (∫ x in Ω, ∑ j, (σ j ^ 2 / 2 * Df j τ x - V τ x j * f τ x) *
      partialDeriv j φ x) = 0 := by
    intro τ
    rw [setIntegral_congr_fun hΩm (g := fun _ => (0 : ℝ)) (fun x hx => by simp [hd x hx])]
    simp
  simp only [hinner, integral_zero, sub_zero] at key
  rw [setIntegral_congr_fun hΩm (g := fun x => f t x * φ x) (fun x hx => by simp [h1 x hx]), key]
  exact setIntegral_congr_fun hΩm (fun x hx => by simp [h1 x hx])

end MathlibExt.Analysis.PDE.NoFluxFokkerPlanck
