/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.GouyChapman
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Debye rescaling of the planar Poisson–Boltzmann equation

For a `1:1` electrolyte with positive elementary charge `e`, permittivity `ε`, Boltzmann
constant `k_B`, temperature `T` and bulk number density `C₀` of each ion species, assume that
`ψ'` is the within-derivative of the potential `ψ` on `[0, ∞)` and that its own within-derivative
is `(2 e C₀ / ε) sinh(e ψ / (k_B T))`. Rescaling distance by the Debye length and potential by
`e / (k_B T)` gives the stated first derivative and the dimensionless equation `Φ_XX = sinh Φ`,
including at the endpoint. If `ψ` is nonzero somewhere on `[0, ∞)`, the Debye length is the only
positive distance scale yielding that dimensionless equation.

## References

* Andrei Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (2021),
  §6.7, “Ion Distributions Near a Charged Interface,” subsection “Gouy–Chapman Model” (the
  unnumbered reduced-potential, reduced-distance and reduced-equation formulas). The uniqueness
  of the positive scaling for nonzero potentials follows by comparing the coefficients.
-/

namespace Domains.Biology.Biophysics.GouyChapmanRescaling

open Set
open WantedExt.Biology.Biophysics.GouyChapmanWanted (debye)

/-- **Reduction to the dimensionless equation** (Tokmakoff, Section 6.7): for `e, ε, k_B, T, C₀ > 0`
and `λ = λ_D`, if on `[0, ∞)` `ψ` has within-derivative `ψ'` and `ψ'` has within-derivative
`(2 e C₀ / ε) sinh(e ψ(x) / (k_B T))`, then on `[0, ∞)` the rescaled potential
`Φ(X) = e ψ(λ X) / (k_B T)` has within-derivative `Φ'(X) = e λ ψ'(λ X) / (k_B T)` and `Φ'` has
within-derivative `sinh Φ(X)`; conversely, if for some `λ > 0` such a `ψ` with `ψ(x₁) ≠ 0` at
some `x₁ ≥ 0` makes `Φ'` have within-derivative `sinh Φ` on `[0, ∞)`, then `λ = λ_D`.

Source: Tokmakoff, Section 6.7. -/
public theorem reduced_equation_iff_debye (e ε kB T C₀ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (ψ ψ' : ℝ → ℝ)
    (hψ : ∀ x, 0 ≤ x → HasDerivWithinAt ψ (ψ' x) (Ici 0) x ∧
      HasDerivWithinAt ψ' (2 * e * C₀ / ε * Real.sinh (e * ψ x / (kB * T))) (Ici 0) x) :
    (∀ X, 0 ≤ X →
      HasDerivWithinAt (fun X => e * ψ (debye e ε kB T C₀ * X) / (kB * T))
        (e * debye e ε kB T C₀ * ψ' (debye e ε kB T C₀ * X) / (kB * T)) (Ici 0) X ∧
      HasDerivWithinAt (fun X => e * debye e ε kB T C₀ * ψ' (debye e ε kB T C₀ * X) / (kB * T))
        (Real.sinh (e * ψ (debye e ε kB T C₀ * X) / (kB * T))) (Ici 0) X) ∧
      ∀ lam : ℝ, 0 < lam → (∃ x₁, 0 ≤ x₁ ∧ ψ x₁ ≠ 0) →
        (∀ X, 0 ≤ X → HasDerivWithinAt (fun X => e * lam * ψ' (lam * X) / (kB * T))
          (Real.sinh (e * ψ (lam * X) / (kB * T))) (Ici 0) X) →
        lam = debye e ε kB T C₀ := by
  have hscale (lam : ℝ) (hlam : 0 < lam) (X : ℝ) (hX : 0 ≤ X) :
      HasDerivWithinAt (fun Y => e * ψ (lam * Y) / (kB * T))
        (e * lam * ψ' (lam * X) / (kB * T)) (Ici 0) X ∧
      HasDerivWithinAt (fun Y => e * lam * ψ' (lam * Y) / (kB * T))
        (lam ^ 2 * (2 * e ^ 2 * C₀) / (ε * kB * T) * Real.sinh (e * ψ (lam * X) / (kB * T)))
        (Ici 0) X := by
    have hmap : MapsTo (fun Y : ℝ => lam * Y) (Ici 0) (Ici 0) :=
      fun _ hY => mul_nonneg hlam.le hY
    have hlin : HasDerivWithinAt (fun Y : ℝ => lam * Y) lam (Ici 0) X := by
      simpa only [id, mul_one] using ((hasDerivAt_id X).const_mul lam).hasDerivWithinAt
    obtain ⟨hfirst, hsecond⟩ := hψ (lam * X) (mul_nonneg hlam.le hX)
    constructor
    · convert ((hfirst.comp X hlin hmap).const_mul e).div_const (kB * T) using 1 <;>
        first | rfl | ring
    · convert ((hsecond.comp X hlin hmap).const_mul (e * lam)).div_const (kB * T) using 1 <;>
        first | rfl | field_simp
  have hD : 0 < debye e ε kB T C₀ := by unfold debye; positivity
  have hD_sq : debye e ε kB T C₀ ^ 2 = ε * kB * T / (2 * e ^ 2 * C₀) :=
    Real.sq_sqrt (by positivity)
  constructor
  · intro X hX
    obtain ⟨hfirst, hsecond⟩ := hscale _ hD X hX
    have hcoeff : debye e ε kB T C₀ ^ 2 * (2 * e ^ 2 * C₀) / (ε * kB * T) = 1 := by
      rw [hD_sq, div_mul_cancel₀ _ (by positivity), div_self (by positivity)]
    exact ⟨hfirst, by simpa only [hcoeff, one_mul] using hsecond⟩
  · rintro lam hlam ⟨x₁, hx₁, hψ₁⟩ hPB
    have hX : 0 ≤ x₁ / lam := div_nonneg hx₁ hlam.le
    have hx : lam * (x₁ / lam) = x₁ := mul_div_cancel₀ _ hlam.ne'
    have hsinh : Real.sinh (e * ψ (lam * (x₁ / lam)) / (kB * T)) ≠ 0 := by
      rw [hx, Real.sinh_ne_zero]
      exact div_ne_zero (mul_ne_zero he.ne' hψ₁) (mul_ne_zero hkB.ne' hT.ne')
    have huniq : UniqueDiffWithinAt ℝ (Ici 0) (x₁ / lam) := uniqueDiffOn_Ici _ _ hX
    have hcompare := ((hscale lam hlam (x₁ / lam) hX).2.derivWithin huniq).symm.trans
      ((hPB _ hX).derivWithin huniq)
    have hcoeff : lam ^ 2 * (2 * e ^ 2 * C₀) / (ε * kB * T) = 1 :=
      mul_right_cancel₀ hsinh (hcompare.trans (one_mul _).symm)
    have hsq : lam ^ 2 = ε * kB * T / (2 * e ^ 2 * C₀) :=
      (eq_div_iff (by positivity)).2 (by simpa only [one_mul] using
        ((div_eq_iff (by positivity)).1 hcoeff))
    unfold debye
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) hlam.le).2 hsq.symm).symm

end Domains.Biology.Biophysics.GouyChapmanRescaling
