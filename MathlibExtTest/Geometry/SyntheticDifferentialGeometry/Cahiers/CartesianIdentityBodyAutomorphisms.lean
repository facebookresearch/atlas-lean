/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianIdentityBodyAutomorphisms
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianFirstOrderIdentityBodyAutomorphismsTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber ℝ
private abbrev A := S ⊗[ℝ] W
private local instance : CommRing A :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S) (B := W)
private abbrev basis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private abbrev aug := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)
private abbrev K := RingHom.ker (familyAugmentation aug 1).toRingHom
private abbrev Aut := identityBodyAut aug 1

private theorem bound : RingHom.ker aug.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def two : E := EuclideanSpace.single 0 2

private def epsilonOffset (f : S) : K := ⟨f ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩

private def linearOffset : Fin 1 → K := fun _ ↦ epsilonOffset coord
private def quadraticOffset : Fin 1 → K := fun _ ↦ epsilonOffset (coord ^ 2)

private def classify : Aut ≃* Multiplicative (Fin 1 → K) :=
  identityBodyAutOffsetEquiv aug basis bound

private def linearShift : Aut := classify.symm (Multiplicative.ofAdd linearOffset)
private def quadraticShift : Aut := classify.symm (Multiplicative.ofAdd quadraticOffset)

private theorem shift_x (t : Fin 1 → K) :
    (classify.symm (Multiplicative.ofAdd t)).val x = x + (t 0).val := by
  change ((identityBodyAutOffsetEquiv aug basis bound).symm
    (Multiplicative.ofAdd t)).val.toAlgHom x = _
  rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
  simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate]

private theorem fixes_kernel (a : Aut) (z : K) : a.val z.val = z.val := by
  have hm := (mem_identityBodyAut aug a.val).mp a.property
  let φ : CoefficientFixedBodyFiber aug (id : E → E) contDiff_id :=
    ⟨⟨a.val.toAlgHom, hm.1⟩, by
      have hs : smoothPullback (id : E → E) contDiff_id = AlgHom.id ℝ S := by
        apply AlgHom.ext
        intro f
        apply Subtype.ext
        funext y
        rw [smoothPullback_apply]
        rfl
      rw [hs, AlgHom.id_comp]
      exact hm.2⟩
  apply S.tensorEval_ext basis
  intro y
  exact tensorEval_bodyFiber_ker aug bound contDiff_id φ y z

private theorem eval_linear : S.tensorEval W two (linearOffset 0).val = (2 : ℝ) • (ε : W) := by
  rw [show (linearOffset 0).val = coord ⊗ₜ[ℝ] (ε : W) from rfl, Subalgebra.tensorEval_tmul]
  congr 1
  change (two - 0) 0 = 2
  simp [two]

private theorem eval_quadratic :
    S.tensorEval W two (quadraticOffset 0).val = (4 : ℝ) • (ε : W) := by
  rw [show (quadraticOffset 0).val = (coord ^ 2) ⊗ₜ[ℝ] (ε : W) from rfl,
    Subalgebra.tensorEval_tmul]
  congr 1
  change ((two - 0) 0) ^ 2 = 4
  norm_num [two]

example :
    let hu := (mem_identityBodyAut aug linearShift.val).mp linearShift.property
    familyBody aug (coefficientFixedCoordinateEquiv basis aug 1 bound
      ⟨linearShift.val.toAlgHom, hu.1⟩) = id := by
  intro hu
  exact (augmentation_comp_eq_self_iff_familyBody_eq_id aug basis bound
    ⟨linearShift.val.toAlgHom, hu.1⟩).mp hu.2

-- Read the native product on the smooth generator, independently of the group equivalence law.
example : (S.tensorEval W two ((linearShift * quadraticShift).val x)).snd = 6 := by
  have hfirst : linearShift.val x = x + (linearOffset 0).val := shift_x linearOffset
  have hsecond : quadraticShift.val x = x + (quadraticOffset 0).val := shift_x quadraticOffset
  change (S.tensorEval W two (linearShift.val (quadraticShift.val x))).snd = 6
  rw [hsecond, map_add, hfirst, fixes_kernel, map_add, map_add, eval_linear, eval_quadratic]
  unfold x
  rw [Subalgebra.tensorEval_tmul]
  norm_num

example : (classify (linearShift * quadraticShift)).toAdd = linearOffset + quadraticOffset := by
  rw [map_mul, toAdd_mul]
  simp [linearShift, quadraticShift]

example : (classify (1 : Aut)).toAdd = 0 := by rw [map_one, toAdd_one]

example : (classify linearShift⁻¹).toAdd = -linearOffset := by
  rw [map_inv, toAdd_inv]
  simp [linearShift]

-- The inverse's actual smooth coordinate has the negative of the varying offset.
example : (S.tensorEval W two ((linearShift⁻¹ : Aut).val x)).snd = -2 := by
  have hleft : ((classify linearShift⁻¹).toAdd 0).val =
      (linearShift⁻¹ : Aut).val x - x :=
    identityBodyAutOffsetEquiv_apply_val aug basis bound linearShift⁻¹ (0 : Fin 1)
  have hc : (classify linearShift⁻¹).toAdd = -linearOffset := by
    rw [map_inv, toAdd_inv]
    simp [linearShift]
  rw [hc] at hleft
  change -(linearOffset 0).val = (linearShift⁻¹ : Aut).val x - x at hleft
  have hcoord : (linearShift⁻¹ : Aut).val x = x - (linearOffset 0).val :=
    (sub_eq_iff_eq_add.mp hleft.symm).trans (by rw [add_comm, ← sub_eq_add_neg])
  rw [hcoord, map_sub, eval_linear, x, Subalgebra.tensorEval_tmul]
  norm_num

-- The proposed inverse coordinate maps to the ordinary coordinate under the forward shift.
private theorem linearShift_sub_offset : linearShift.val (x - (linearOffset 0).val) = x := by
  have hforward : linearShift.val x = x + (linearOffset 0).val := shift_x linearOffset
  rw [map_sub, hforward, fixes_kernel, add_sub_cancel_right]

-- Injectivity of the forward equivalence identifies the actual inverse coordinate.
example : (S.tensorEval W two ((linearShift⁻¹ : Aut).val x)).snd = -2 := by
  have hcoord : (linearShift⁻¹ : Aut).val x = x - (linearOffset 0).val := by
    apply linearShift.val.injective
    change linearShift.val (linearShift.val.symm x) = linearShift.val (x - (linearOffset 0).val)
    rw [AlgEquiv.apply_symm_apply, linearShift_sub_offset]
  rw [hcoord, map_sub, eval_linear, x, Subalgebra.tensorEval_tmul]
  norm_num

end CartesianFirstOrderIdentityBodyAutomorphismsTest
