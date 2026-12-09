/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.AnisotropicFourierEntropyProduction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section

/-!
# Tests for anisotropic Fourier conduction

The examples use a nonempty open half-space, unit density and heat capacity, and the positive
space- and time-dependent temperature `⟪e, x⟫ + 2 + t²`, where `e` is the first unit vector.
They check the flux, supply, energy equation, and nonzero entropy production at `x = e`, `t = 1`.
The conductivity cases include a nonsymmetric matrix with positive symmetric part, a negative
direction, and positive and negative isotropic conductivities.
An additional position-dependent conductivity gives conductive divergence `4` and flux
divergence `-4`, testing the energy equation with a nonzero divergence term.

Sources: J. Fourier, *Théorie analytique de la chaleur* (Firmin Didot, 1822), English translation
by A. Freeman (Cambridge University Press, 1878); S. R. de Groot and P. Mazur,
*Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter IV, Section 2;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, second edition (Pergamon Press, 1987),
Section 49, https://doi.org/10.1016/C2013-0-03799-1.
-/

namespace MathlibExtTest.Physics.AnisotropicFourierEntropyProduction

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private noncomputable def e : Space := WithLp.toLp 2 ![1, 0, 0]
private noncomputable def solid : Set Space := {x | 0 < inner ℝ e x}
private noncomputable def temperature (x : Space) (t : ℝ) : ℝ :=
  inner ℝ e x + 2 + t ^ 2
private noncomputable def flux (A : Mat) (_x : Space) (_t : ℝ) : Space :=
  -Matrix.toEuclideanLin A e
private noncomputable def entropy (A : Mat) (x : Space) (t : ℝ) : ℝ :=
  inner ℝ (flux A x t) (gradient (fun y => 1 / temperature y t) x)

private lemma temperature_gradient (t : ℝ) (x : Space) :
    HasGradientAt (fun y => temperature y t) e x := by
  apply (hasGradientAt_iff_hasFDerivAt).2
  simpa only [temperature, InnerProductSpace.toDual_apply_apply] using
    (((InnerProductSpace.toDual ℝ Space e).hasFDerivAt.add_const 2).add_const (t ^ 2))

private lemma e_mem : e ∈ solid := by
  norm_num [solid, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

private theorem law (A : Mat) : ∀ x ∈ solid, ∀ t : ℝ,
    (temperature x t)⁻¹ • flux A x t = (1 / temperature x t) • flux A x t ∧
    (2 * t) / temperature x t = (2 * t) / temperature x t ∧
    (deriv (temperature x) t +
        LinearMap.trace ℝ Space (fderiv ℝ (fun y => flux A y t) x).toLinearMap = 2 * t →
      deriv (temperature x) t =
        LinearMap.trace ℝ Space (fderiv ℝ (fun y => Matrix.toEuclideanLin A
          (gradient (fun z => temperature z t) y)) x).toLinearMap + 2 * t) ∧
    entropy A x t = -inner ℝ (flux A x t) (gradient (fun y => temperature y t) x) /
      (temperature x t) ^ 2 ∧
    entropy A x t = inner ℝ (gradient (fun y => temperature y t) x)
      (Matrix.toEuclideanLin A (gradient (fun y => temperature y t) x)) /
        (temperature x t) ^ 2 ∧
    ((∀ g : Space, 0 ≤ inner ℝ g (Matrix.toEuclideanLin A g) / (temperature x t) ^ 2) ↔
      ((1 / 2 : ℝ) • (A + A.transpose)).PosSemidef) ∧
    (∀ k : ℝ, A = k • (1 : Mat) →
      ((∀ g : Space, 0 ≤ inner ℝ g (Matrix.toEuclideanLin A g) / (temperature x t) ^ 2) ↔
        0 ≤ k)) := by
  simpa only [one_mul, entropy] using
    MathlibExt.Physics.anisotropic_fourier_entropy_production solid
      (isOpen_lt continuous_const (continuous_const.inner continuous_id))
      (fun _ => 1) (fun _ => 1) temperature (fun _ t => 2 * t) (fun _ => A) (flux A)
      (by intros; norm_num) (by intros; norm_num)
      (by
        intro x hx t
        change 0 < inner ℝ e x at hx
        dsimp only [temperature]
        nlinarith [sq_nonneg t])
      (by
        intro t x hx
        exact (temperature_gradient t x).differentiableAt.differentiableWithinAt)
      (by
        intro x hx
        exact (differentiable_const (inner ℝ e x + 2)).add (differentiable_id.pow 2))
      (by intro t; exact differentiableOn_const _)
      (by intro x hx t; rw [(temperature_gradient t x).gradient]; rfl)


private lemma temperature_at : temperature e 1 = 4 := by
  simp only [temperature, EuclideanSpace.inner_eq_star_dotProduct]
  norm_num [e, dotProduct, Fin.sum_univ_three]

private lemma energy_balance (A : Mat) :
    deriv (temperature e) 1 +
      LinearMap.trace ℝ Space (fderiv ℝ (fun y => flux A y 1) e).toLinearMap = 2 := by
  have hd : HasDerivAt (temperature e) 2 1 := by
    change HasDerivAt (fun t : ℝ => inner ℝ e e + 2 + t ^ 2) 2 1
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).const_add (inner ℝ e e + 2)
  rw [hd.deriv]
  simp [flux]
private abbrev anisotropic : Mat := !![2, 1, 0; -1, 3, 0; 0, 0, 4]
private abbrev negative : Mat := Matrix.diagonal ![-2, 3, 4]

private noncomputable def varyingConductivity (x : Space) : Mat :=
  (2 * inner ℝ e x) • anisotropic

private noncomputable def varyingFlux (x : Space) (_t : ℝ) : Space :=
  -Matrix.toEuclideanLin (varyingConductivity x) e

private lemma conduction_derivative (x : Space) (t : ℝ) :
    HasFDerivAt (fun y => Matrix.toEuclideanLin (varyingConductivity y)
      (gradient (fun z => temperature z t) y))
      (((2 : ℝ) • InnerProductSpace.toDual ℝ Space e).smulRight
        (Matrix.toEuclideanLin anisotropic e)) x := by
  simpa only [(temperature_gradient t _).gradient, varyingConductivity, map_smul,
    LinearMap.smul_apply, InnerProductSpace.toDual_apply_apply] using
    (((InnerProductSpace.toDual ℝ Space e).hasFDerivAt.const_mul 2).smul_const
      (Matrix.toEuclideanLin anisotropic e))

private lemma conduction_divergence (x : Space) (t : ℝ) :
    LinearMap.trace ℝ Space (fderiv ℝ (fun y =>
      Matrix.toEuclideanLin (varyingConductivity y)
        (gradient (fun z => temperature z t) y)) x).toLinearMap = 4 := by
  rw [(conduction_derivative x t).fderiv]
  change LinearMap.trace ℝ Space
    (((2 : ℝ) • (InnerProductSpace.toDual ℝ Space e).toLinearMap).smulRight
      (Matrix.toEuclideanLin anisotropic e)) = 4
  rw [LinearMap.trace_smulRight]
  norm_num [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    e, anisotropic, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

private lemma varying_flux_derivative (x : Space) (t : ℝ) :
    HasFDerivAt (fun y => varyingFlux y t)
      (-(((2 : ℝ) • InnerProductSpace.toDual ℝ Space e).smulRight
        (Matrix.toEuclideanLin anisotropic e))) x := by
  have heq : ((2 : ℝ) • InnerProductSpace.toDual ℝ Space e).smulRight
      (-Matrix.toEuclideanLin anisotropic e) =
      -(((2 : ℝ) • InnerProductSpace.toDual ℝ Space e).smulRight
        (Matrix.toEuclideanLin anisotropic e)) := by
    ext y
    simp
  rw [← heq]
  simpa only [varyingFlux, varyingConductivity, map_smul, LinearMap.smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_neg] using
    (((InnerProductSpace.toDual ℝ Space e).hasFDerivAt.const_mul 2).smul_const
      (-Matrix.toEuclideanLin anisotropic e))

example :
    LinearMap.trace ℝ Space (fderiv ℝ (fun y =>
      Matrix.toEuclideanLin (varyingConductivity y)
        (gradient (fun z => temperature z 1) y)) e).toLinearMap = 4 ∧
    LinearMap.trace ℝ Space (fderiv ℝ (fun y => varyingFlux y 1) e).toLinearMap = -4 ∧
    deriv (temperature e) 1 +
      LinearMap.trace ℝ Space (fderiv ℝ (fun y => varyingFlux y 1) e).toLinearMap = -2 ∧
    deriv (temperature e) 1 =
      LinearMap.trace ℝ Space (fderiv ℝ (fun y =>
        Matrix.toEuclideanLin (varyingConductivity y)
          (gradient (fun z => temperature z 1) y)) e).toLinearMap + (-2) := by
  have hdiv := conduction_divergence e 1
  have hflux : LinearMap.trace ℝ Space
      (fderiv ℝ (fun y => varyingFlux y 1) e).toLinearMap = -4 := by
    rw [(varying_flux_derivative e 1).fderiv]
    rw [(conduction_derivative e 1).fderiv] at hdiv
    simpa only [ContinuousLinearMap.toLinearMap_neg, map_neg] using congrArg Neg.neg hdiv
  have hd : HasDerivAt (temperature e) 2 1 := by
    change HasDerivAt (fun t : ℝ => inner ℝ e e + 2 + t ^ 2) 2 1
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).const_add (inner ℝ e e + 2)
  have hbalance : deriv (temperature e) 1 +
      LinearMap.trace ℝ Space (fderiv ℝ (fun y => varyingFlux y 1) e).toLinearMap = -2 := by
    rw [hd.deriv, hflux]
    norm_num
  have h := MathlibExt.Physics.anisotropic_fourier_entropy_production solid
    (isOpen_lt continuous_const (continuous_const.inner continuous_id))
    (fun _ => 1) (fun _ => 1) temperature (fun _ t => 2 * t - 4)
    varyingConductivity varyingFlux (by intros; norm_num) (by intros; norm_num)
    (by
      intro x hx t
      change 0 < inner ℝ e x at hx
      dsimp only [temperature]
      nlinarith [sq_nonneg t])
    (by
      intro t x hx
      exact (temperature_gradient t x).differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      exact (differentiable_const (inner ℝ e x + 2)).add (differentiable_id.pow 2))
    (by
      intro t x hx
      exact (varying_flux_derivative x t).differentiableAt.differentiableWithinAt)
    (by intro x hx t; rw [(temperature_gradient t x).gradient]; rfl) e e_mem 1
  refine ⟨hdiv, hflux, hbalance, ?_⟩
  have hs : (2 : ℝ) - 4 = -2 := by norm_num
  simpa only [one_mul, mul_one, hs] using h.2.2.1
    (by simpa only [one_mul, mul_one, hs] using hbalance)

example : anisotropic ≠ anisotropic.transpose := by
  intro h
  have := congrArg (fun A : Mat => A 0 1) h
  norm_num [anisotropic, Matrix.transpose_apply] at this

example :
    (temperature e 1)⁻¹ • flux anisotropic e 1 = (1 / 4 : ℝ) • flux anisotropic e 1 ∧
    (2 * 1 : ℝ) / temperature e 1 = 1 / 2 ∧
    deriv (temperature e) 1 =
      LinearMap.trace ℝ Space
        (fderiv ℝ (fun y => Matrix.toEuclideanLin anisotropic
          (gradient (fun z => temperature z 1) y)) e).toLinearMap + 2 ∧
    entropy anisotropic e 1 = -inner ℝ (flux anisotropic e 1) e / (4 : ℝ) ^ 2 ∧
    entropy anisotropic e 1 = 1 / 8 ∧
    (∀ g : Space, 0 ≤ inner ℝ g (Matrix.toEuclideanLin anisotropic g) /
      (temperature e 1) ^ 2) := by
  have h := law anisotropic e e_mem 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [temperature_at] using h.1
  · calc
      _ = (2 * 1) / temperature e 1 := h.2.1
      _ = 1 / 2 := by norm_num [temperature_at]
  · simpa only [one_mul, mul_one] using h.2.2.1
      (by simpa only [one_mul, mul_one] using energy_balance anisotropic)
  · simpa only [temperature_at, (temperature_gradient 1 e).gradient] using h.2.2.2.1
  · rw [h.2.2.2.2.1, (temperature_gradient 1 e).gradient, temperature_at,
      EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [e, anisotropic, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · apply h.2.2.2.2.2.1.mpr
    have heq : (1 / 2 : ℝ) • (anisotropic + anisotropic.transpose) =
        Matrix.diagonal ![2, 3, 4] := by
      ext i j
      change (1 / 2 : ℝ) * (anisotropic i j + anisotropic j i) =
        (Matrix.diagonal ![2, 3, 4]) i j
      fin_cases i <;> fin_cases j <;> norm_num [anisotropic, Matrix.diagonal_apply]
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num

example : entropy negative e 1 = -1 / 8 ∧
    ¬(∀ g : Space, 0 ≤ inner ℝ g (Matrix.toEuclideanLin negative g) /
      (temperature e 1) ^ 2) := by
  have h := law negative e e_mem 1
  constructor
  · rw [h.2.2.2.2.1, (temperature_gradient 1 e).gradient, temperature_at,
      EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [e, negative, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_apply]
  · intro hn
    have hp := h.2.2.2.2.2.1.mp hn
    have hd := hp.diag_nonneg (i := 0)
    norm_num [negative, Matrix.transpose_apply] at hd

example : (∀ g : Space,
    0 ≤ inner ℝ g (Matrix.toEuclideanLin ((2 : ℝ) • (1 : Mat)) g) /
      (temperature e 1) ^ 2) := by
  exact (law ((2 : ℝ) • (1 : Mat)) e e_mem 1).2.2.2.2.2.2 2 rfl |>.mpr (by norm_num)

example : ¬(∀ g : Space,
    0 ≤ inner ℝ g (Matrix.toEuclideanLin ((-2 : ℝ) • (1 : Mat)) g) /
      (temperature e 1) ^ 2) := by
  intro h
  have := (law ((-2 : ℝ) • (1 : Mat)) e e_mem 1).2.2.2.2.2.2 (-2) rfl |>.mp h
  norm_num at this

end MathlibExtTest.Physics.AnisotropicFourierEntropyProduction
