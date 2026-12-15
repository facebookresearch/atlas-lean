/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.FloquetMonodromy
import Mathlib.Analysis.Calculus.MeanValue

/-! # The monodromy and Floquet spectra of the zero linear system -/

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

end MathlibExtTest.Analysis.ODE
