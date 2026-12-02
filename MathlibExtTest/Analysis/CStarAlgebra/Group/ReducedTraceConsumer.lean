/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.Group.Reduced
import Mathlib.Data.ZMod.Basic

/-!
# A nonidentity group basis vector and the reduced canonical trace

On the three-element group the generator differs from its inverse. Its nonreal
basis coefficient acts on the identity delta vector at the generator, while the
canonical trace selects the identity coefficient. The tests use the actual
reduced closure, its C-star structure and its group unitaries.
-/

noncomputable section

open MathlibExt.Analysis.CStarAlgebra.Group

namespace MathlibExtTest.ReducedTraceConsumer

private abbrev G := Multiplicative (ZMod 3)
private def generator : G := Multiplicative.ofAdd (1 : ZMod 3)
private theorem generator_ne_one : generator ≠ (1 : G) := by decide
private theorem generator_ne_inverse : generator ≠ generator⁻¹ := by decide

example : CStarAlgebra (ReducedGroupCStarAlgebra G) := inferInstance

example : StarRing (ComplexGroupAlgebra G) := inferInstance

example :
    (ComplexGroupAlgebra.single generator (1 + Complex.I)).coeff (1 : G) = 0 := by
  simp [ComplexGroupAlgebra.coeff_single, generator_ne_one]

example :
    star (ComplexGroupAlgebra.single generator (1 + Complex.I)) =
      ComplexGroupAlgebra.single generator⁻¹ (1 - Complex.I) := by
  rw [MathlibExt.Analysis.CStarAlgebra.Group.star_single]
  simp [sub_eq_add_neg]

example :
    (integratedLeftRegular G (ComplexGroupAlgebra.single generator (1 + Complex.I))
      (delta (1 : G))) generator = 1 + Complex.I := by
  rw [integratedLeftRegular_single_apply, inv_mul_cancel, delta_apply]
  simp [kroneckerDelta]

example :
    ((groupUnitary generator : ReducedGroupCStarAlgebra G) :
      GroupL2 G →L[ℂ] GroupL2 G) (delta (1 : G)) = delta generator := by
  simpa only [mul_one] using groupUnitary_delta generator (1 : G)

example :
    ((groupUnitary generator : ReducedGroupCStarAlgebra G) :
      GroupL2 G →L[ℂ] GroupL2 G) (delta (1 : G)) ≠ delta generator⁻¹ := by
  rw [groupUnitary_delta, mul_one]
  intro h
  have hv := congrArg (fun ξ : GroupL2 G => ξ generator) h
  simp [delta_apply, kroneckerDelta, Ne.symm generator_ne_inverse] at hv

example : canonicalTrace G (groupUnitary generator : ReducedGroupCStarAlgebra G) = 0 := by
  rw [canonicalTrace_groupUnitary]
  simp [kroneckerDelta, generator_ne_one]

example :
    canonicalTrace G
      (algebraicMap G (ComplexGroupAlgebra.single generator (1 + Complex.I))) = 0 := by
  rw [canonicalTrace_algebraicMap]
  simp [ComplexGroupAlgebra.coeff_single, generator_ne_one]

example : canonicalTrace G (1 : ReducedGroupCStarAlgebra G) = 1 :=
  canonicalTrace_one G

example :
    canonicalTrace G
      (algebraicMap G (ComplexGroupAlgebra.single (1 : G) (2 + Complex.I))) =
        2 + Complex.I := by
  rw [canonicalTrace_algebraicMap]
  simp [ComplexGroupAlgebra.coeff_single]

example : ‖(groupUnitary generator : ReducedGroupCStarAlgebra G)‖ = 1 := by
  exact CStarRing.norm_coe_unitary (groupUnitary generator)

end MathlibExtTest.ReducedTraceConsumer
