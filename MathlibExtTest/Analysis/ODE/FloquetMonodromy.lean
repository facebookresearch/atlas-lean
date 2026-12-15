/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.FloquetMonodromy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Floquet spectra of zero and constant-coefficient linear systems -/

namespace MathlibExtTest.Analysis.ODE

open MathlibExt.Analysis.ODE
open scoped Matrix.Norms.Elementwise

private noncomputable def zeroSystem : PeriodicLinearSystem 2 where
  dimension_pos := by decide
  coeff := fun _ ↦ 0
  continuous_coeff := continuous_const
  period := 1
  period_pos := zero_lt_one
  periodic_coeff := fun _ ↦ rfl

private theorem zeroSystem_monodromy (s : ℝ) : zeroSystem.monodromy s = 1 := by
  have h (t : ℝ) : HasDerivAt (zeroSystem.principalMatrix s) 0 t := by
    simpa only [zeroSystem, zero_mul] using zeroSystem.hasDerivAt_principalMatrix s t
  rw [PeriodicLinearSystem.monodromy, is_const_of_deriv_eq_zero
    (fun t ↦ (h t).differentiableAt) (fun t ↦ (h t).deriv) (s + zeroSystem.period) s,
    zeroSystem.principalMatrix_self]

private noncomputable def zeroLogarithm : zeroSystem.FloquetLogarithm where
  matrix := fun _ ↦ 0
  periodic := fun _ ↦ rfl
  exp_eq s := by rw [smul_zero, NormedSpace.exp_zero, zeroSystem_monodromy]; simp

-- Both spectra count algebraic multiplicity: each repeated eigenvalue occurs twice.
example (s : ℝ) : zeroSystem.floquetMultipliers s = 2 • ({1} : Multiset ℂ) := by
  rw [PeriodicLinearSystem.floquetMultipliers, zeroSystem_monodromy,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.charpoly_one, Polynomial.roots_pow]
  change 2 • (Polynomial.X - 1 : Polynomial ℂ).roots = _
  rw [← Polynomial.C_1, Polynomial.roots_X_sub_C]

example (s : ℝ) : zeroLogarithm.floquetExponents s = 2 • ({0} : Multiset ℂ) := by
  simp [PeriodicLinearSystem.FloquetLogarithm.floquetExponents, zeroLogarithm,
    Matrix.charpoly_zero]

private noncomputable def unitCoefficientSystem : PeriodicLinearSystem 1 where
  dimension_pos := by decide
  coeff := fun _ ↦ 1
  continuous_coeff := continuous_const
  period := 2
  period_pos := by norm_num
  periodic_coeff := fun _ ↦ rfl

private theorem unitCoefficientSystem_principalMatrix (s t : ℝ) :
    unitCoefficientSystem.principalMatrix s t = Real.exp (t - s) • 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  let x : ℝ → Fin 1 → ℝ := fun r ↦ Real.exp (r - s) • v
  have h₀ : x s = v := by simp [x]
  have hx (r : ℝ) : HasDerivAt x ((unitCoefficientSystem.coeff r).mulVec (x r)) r := by
    simp only [unitCoefficientSystem, Matrix.one_mulVec]
    apply hasDerivAt_pi.mpr
    intro i
    have h := (((hasDerivAt_id r).sub_const s).exp).mul_const (v i)
    simpa [x, Pi.smul_apply, smul_eq_mul] using h
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (congrFun ((unitCoefficientSystem.principalMatrix_mulVec_solves s v).2 x h₀ hx) t).symm

private theorem unitCoefficientSystem_monodromy (s : ℝ) :
    unitCoefficientSystem.monodromy s = Real.exp 2 • 1 := by
  rw [PeriodicLinearSystem.monodromy, unitCoefficientSystem_principalMatrix]
  change Real.exp (s + 2 - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Real.exp 2 • 1
  rw [show s + 2 - s = 2 by ring]

-- The nontrivial monodromy distinguishes the one-period value from the initial matrix and
-- distinguishes the complexified monodromy spectrum from the inverse-monodromy spectrum.
example (s : ℝ) : unitCoefficientSystem.floquetMultipliers s = {(Real.exp 2 : ℂ)} := by
  rw [PeriodicLinearSystem.floquetMultipliers, unitCoefficientSystem_monodromy,
    Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero _), Matrix.charpoly_diagonal,
    Fin.prod_univ_one, Polynomial.roots_X_sub_C]
  rfl

private noncomputable def unitLogarithm : unitCoefficientSystem.FloquetLogarithm where
  matrix := fun _ ↦ 1
  periodic := fun _ ↦ rfl
  exp_eq s := by
    rw [unitCoefficientSystem_monodromy]
    change NormedSpace.exp ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = _
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    let ev := Pi.evalRingHom (fun _ : Fin 1 ↦ ℂ) i
    change ev (NormedSpace.exp (fun _ ↦ (2 : ℂ))) = (Real.exp 2 : ℂ)
    rw [NormedSpace.map_exp ev (continuous_apply i), Real.exp_eq_exp_ℝ]
    change NormedSpace.exp (2 : ℂ) = Complex.ofReal (NormedSpace.exp (2 : ℝ))
    simpa only [Complex.ofReal_ofNat] using (NormedSpace.ofReal_exp_ℝ_ℝ (2 : ℝ)).symm

-- Period two is essential: the logarithm is one, not two.
example (s : ℝ) : unitLogarithm.floquetExponents s = ({1} : Multiset ℂ) := by
  change (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly.roots = _
  rw [Matrix.charpoly_one, Fintype.card_fin, pow_one, ← Polynomial.C_1,
    Polynomial.roots_X_sub_C]

end MathlibExtTest.Analysis.ODE
