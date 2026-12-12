/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Basis.OrientationPath

namespace MathlibExtTest.LinearAlgebra.Basis.OrientationPath

open Module unitInterval

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Positive rescaling of each vector admits a deformation through bases.
example (b : Basis ι ℝ E) (w : ι → ℝˣ) (hw : ∀ i, 0 < (w i : ℝ)) :
    ∃ p : I → Basis ι ℝ E, p 0 = b ∧ p 1 = b.unitsSMul w ∧ ∀ i, Continuous (fun t ↦ p t i) := by
  apply (b.orientation_eq_iff_exists_continuous_family _).mp
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul_self]
  exact Finset.prod_pos fun i _ ↦ hw i

-- Reversing one basis vector does not: any path would have to leave the set of bases.
example (b : Basis ι ℝ E) (j : ι) : ¬ ∃ p : I → Basis ι ℝ E,
    p 0 = b ∧ p 1 = b.unitsSMul (Function.update 1 j (-1)) ∧ ∀ i, Continuous (fun t ↦ p t i) := by
  intro h
  have hor := (b.orientation_eq_iff_exists_continuous_family _).mpr h
  rw [Basis.orientation_neg_single] at hor
  exact Module.Ray.ne_neg_self _ hor

end MathlibExtTest.LinearAlgebra.Basis.OrientationPath
