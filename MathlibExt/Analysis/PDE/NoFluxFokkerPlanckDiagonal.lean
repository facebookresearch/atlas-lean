/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NoFluxFokkerPlanck
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# No-flux Fokker–Planck problems with diagonal state-dependent diffusion

`IsDiagonalNoFluxWeakSolution Ω T_f a V f₀ f`: for a set `Ω ⊆ ℝⁿ`, a final time `T_f`, diagonal
diffusion coefficients `a : ℝ → ℝⁿ → (Fin n → ℝ)` (`a t x j = aⱼ(t, x)`, for instance squared
noise intensities `σⱼ²`) and a drift field `V : ℝ → ℝⁿ → ℝⁿ`, the map `f` is a weak solution of
the Fokker–Planck equation `∂ₜf + ∇ · (V f) = ½ ∑ⱼ ∂ⱼ²(aⱼ f)` in `Q = (0, T_f) × Ω` with the
no-flux boundary condition `(½ ∂ⱼ(aⱼ f) - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and initial density `f₀`, in the
class `L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))` of
`MathlibExt.Analysis.PDE.NoFluxFokkerPlanck.IsNoFluxWeakSolution`, which treats constant
diffusion coefficients `aⱼ = σⱼ²`.

## Main results

* `integral_eq_integral_initial`: on a bounded measurable `Ω`, every weak solution conserves
  mass, `∫_Ω f(t) = ∫_Ω f₀` for `t ∈ [0, T_f]`.
* `isDiagonalNoFluxWeakSolution_const_iff`: for constant coefficients `aⱼ = σⱼ²` the weak
  solutions are those of `IsNoFluxWeakSolution` with dispersions `σ`.

## Conventions

* `ℝⁿ = EuclideanSpace ℝ (Fin n)`. A time-dependent density is a map `f : ℝ → ℝⁿ → ℝ`, `f t`
  being its profile at time `t`; space-time integrals are over `cylinder T_f Ω = (0, T_f) × Ω`
  (time first) with Lebesgue measure.
* Spatial test functions are those of `IsTestFunctionOn univ`, smooth with compact support in
  `ℝⁿ`; they need not vanish on `∂Ω`. Weak derivatives are those of
  `MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn`, and `C([0, T_f]; L²(Ω))` is
  `MemCSobolev 0`.
* The weak form writes the flux `½ ∂ⱼ(aⱼ f)` as `½ (aⱼ Dⱼf + (∂ⱼaⱼ) f)`, with `Dⱼf` the weak
  spatial derivative of `f` and `∂ⱼaⱼ` the classical partial derivative (`partialDeriv`) of
  `x ↦ aⱼ(t, x)`, which is `0` at points where that map is not differentiable.
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable.

## References

* C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
  arXiv:2601.20181 (2026): Section 2 (the Fokker–Planck equation (6) with the flux (7) and the
  zero-flux boundary condition, and Proposition 2.1, mass conservation of the density).
  Published in *Journal of Mathematical Biology* 93 (2026) 47,
  <https://doi.org/10.1007/s00285-026-02462-7>.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder IsWeakDerivOn MemCSobolev)
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanck (IsNoFluxWeakSolution)

@[expose] public section

namespace MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal

/-- **Weak solution of a no-flux Fokker–Planck problem with diagonal diffusion.** For
`Ω ⊆ ℝⁿ`, a final time `T_f`, diffusion coefficients `a t x j = aⱼ(t, x)`, a drift field
`V : ℝ → ℝⁿ → ℝⁿ` and an initial density `f₀`, a map `f : ℝ → ℝⁿ → ℝ` is a weak solution of
`∂ₜf + ∇ · (V f) = ½ ∑ⱼ ∂ⱼ²(aⱼ f)` in `Q = (0, T_f) × Ω` with
`(½ ∂ⱼ(aⱼ f) - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and `f(0) = f₀` if

* `f₀ ∈ L²(Ω)`, `f ∈ C([0, T_f]; L²(Ω))` (`MemCSobolev 0`) and `f ∈ L²(Q)`;
* there are `Dⱼf ∈ L²(Q)` such that, for almost every `t ∈ (0, T_f)` and every `j`, `Dⱼf t` is
  the weak partial derivative `∂ⱼ(f t)` on `Ω` (`IsWeakDerivOn Ω (Pi.single j 1)`);
* for every test function `ψ` on `ℝⁿ` (`IsTestFunctionOn univ`) and every `t ∈ [0, T_f]`,
  `∫_Ω f(t) ψ = ∫_Ω f₀ ψ - ∫₀ᵗ ∫_Ω ∑ⱼ (½ (aⱼ Dⱼf + (∂ⱼaⱼ) f) - Vⱼ f)(τ) ∂ⱼψ dx dτ`, where
  `∂ⱼaⱼ` is the classical partial derivative `partialDeriv j` of `x ↦ aⱼ(τ, x)`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the Fokker–Planck equation (6) with the flux (7), the zero-flux
boundary condition and Proposition 2.1 (the solution class). -/
def IsDiagonalNoFluxWeakSolution {n : ℕ} (Ω : Set (E n)) (Tf : ℝ) (a : ℝ → E n → Fin n → ℝ)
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
            ∑ j, ((a τ x j * Df j τ x + partialDeriv j (fun y => a τ y j) x * f τ x) / 2 -
              V τ x j * f τ x) * partialDeriv j ψ x

/-- **Conservation of mass.** Let `Ω ⊆ ℝⁿ` be bounded and measurable, `T_f` a final time, `a`
diagonal diffusion coefficients, `V : ℝ → ℝⁿ → ℝⁿ` a drift field and `f₀` an initial density.
Every weak solution `f` of the no-flux Fokker–Planck problem
(`IsDiagonalNoFluxWeakSolution Ω T_f a V f₀ f`) satisfies `∫_Ω f(x, t) dx = ∫_Ω f₀(x) dx` for
every `t ∈ [0, T_f]`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, Proposition 2.1 (the unit mass of the density). -/
theorem integral_eq_integral_initial {n : ℕ} {Ω : Set (E n)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {Tf : ℝ} {a : ℝ → E n → Fin n → ℝ} {V : ℝ → E n → E n}
    {f₀ : E n → ℝ} {f : ℝ → E n → ℝ} (hf : IsDiagonalNoFluxWeakSolution Ω Tf a V f₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 Tf) : ∫ x in Ω, f t x = ∫ x in Ω, f₀ x := by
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
  have hinner : ∀ τ, (∫ x in Ω, ∑ j, ((a τ x j * Df j τ x +
      partialDeriv j (fun y => a τ y j) x * f τ x) / 2 - V τ x j * f τ x) *
        partialDeriv j φ x) = 0 := by
    intro τ
    rw [setIntegral_congr_fun hΩm (g := fun _ => (0 : ℝ)) (fun x hx => by simp [hd x hx])]
    simp
  simp only [hinner, integral_zero, sub_zero] at key
  rw [setIntegral_congr_fun hΩm (g := fun x => f t x * φ x) (fun x hx => by simp [h1 x hx]), key]
  exact setIntegral_congr_fun hΩm (fun x hx => by simp [h1 x hx])

/-- **Constant diffusion coefficients.** For `Ω ⊆ ℝⁿ`, a final time `T_f`, dispersions
`σ = (σ₁, …, σₙ)`, a drift field `V`, an initial density `f₀` and a map `f`, `f` is a weak
solution of the no-flux problem with the constant diffusion coefficients `aⱼ = σⱼ²`
(`IsDiagonalNoFluxWeakSolution`) if and only if it is a weak solution of the no-flux problem with
dispersions `σ` (`IsNoFluxWeakSolution`).

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the Fokker–Planck equation (6) with the flux (7) (the case of
constant noise intensities). -/
theorem isDiagonalNoFluxWeakSolution_const_iff {n : ℕ} (Ω : Set (E n)) (Tf : ℝ)
    (σ : Fin n → ℝ) (V : ℝ → E n → E n) (f₀ : E n → ℝ) (f : ℝ → E n → ℝ) :
    IsDiagonalNoFluxWeakSolution Ω Tf (fun _ _ j => σ j ^ 2) V f₀ f ↔
      IsNoFluxWeakSolution Ω Tf σ V f₀ f := by
  have key : ∀ (Df : Fin n → ℝ → E n → ℝ) (τ : ℝ) (x : E n) (j : Fin n) (ψ : E n → ℝ),
      ((σ j ^ 2 * Df j τ x + partialDeriv j (fun _ : E n => σ j ^ 2) x * f τ x) / 2 -
          V τ x j * f τ x) * partialDeriv j ψ x =
        (σ j ^ 2 / 2 * Df j τ x - V τ x j * f τ x) * partialDeriv j ψ x := by
    intro Df τ x j ψ
    have hz : partialDeriv j (fun _ : E n => σ j ^ 2) x = 0 := by simp [partialDeriv]
    rw [hz]
    ring
  simp only [IsDiagonalNoFluxWeakSolution, IsNoFluxWeakSolution, key]

end MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal
