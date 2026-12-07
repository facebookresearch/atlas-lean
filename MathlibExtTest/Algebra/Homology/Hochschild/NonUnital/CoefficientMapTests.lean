/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Maps
import MathlibExt.Algebra.Homology.Hochschild.HomologyZero
import Mathlib.Algebra.Module.ULift
import Mathlib.Tactic.NormNum

/-!
# Nonunital coefficient maps on nonzero signed integer boundaries

The coefficient module is ULift ℤ in universe one, independently of the
universe-zero ring and algebra. Both nonunital coefficient actions are zero.
The zero algebra map does not preserve the unit, yet its coefficient map
multiplies degree-zero coefficients by three.

For the identity algebra map, the degree-two boundary of the word (2, 3)
has coordinate −6. Multiplication by three gives coordinate −18 through both
the mapped-boundary and boundary-of-map routes. Composing coefficient maps
by two and three gives degree-zero coordinate six.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace NonunitalCoefficientMapTests

private abbrev M := ULift.{1} ℤ
private abbrev l : ℤ →ₙₐ[ℤ] Module.End ℤ M := 0
private abbrev r : ℤᵐᵒᵖ →ₙₐ[ℤ] Module.End ℤ M := 0

private lemma commute (a : ℤ) (b : ℤᵐᵒᵖ) (m : M) : l a (r b m) = r b (l a m) := by
  simp [l, r]

private abbrev C := ModuleCat.Algebra.Hochschild.NonUnital.complex l r commute
private abbrev gZero : ℤ →ₙₐ[ℤ] ℤ := 0
private abbrev gId : ℤ →ₙₐ[ℤ] ℤ := NonUnitalAlgHom.id ℤ ℤ

private def scale (c : ℤ) : M →ₗ[ℤ] M := c • LinearMap.id

private lemma scale_up (c m : ℤ) :
    scale c (ULift.up m) = (ULift.up (c * m) : M) := by
  apply ULift.ext
  change (c : ℤ) • m = c * m
  exact smul_eq_mul c m

private lemma leftCompatibility (g : ℤ →ₙₐ[ℤ] ℤ) (c : ℤ) (a : ℤ) (m : M) :
    scale c (l a m) = l (g a) (scale c m) := by
  simp [l]

private lemma rightCompatibility (g : ℤ →ₙₐ[ℤ] ℤ) (c : ℤ) (a : ℤ) (m : M) :
    scale c (r (MulOpposite.op a) m) = r (MulOpposite.op (g a)) (scale c m) := by
  simp [r]

private def chainMap (g : ℤ →ₙₐ[ℤ] ℤ) (c : ℤ) : C ⟶ C :=
  ModuleCat.Algebra.Hochschild.NonUnital.complexMap l r commute l r commute
    g (scale c) (leftCompatibility g c) (rightCompatibility g c)

private def coordinate0 : M ⊗[ℤ] TensorPower ℤ 0 ℤ ≃ₗ[ℤ] ℤ :=
  (ModuleCat.Algebra.Hochschild.zeroEquiv ℤ ℤ M).trans
    (ULift.moduleEquiv : M ≃ₗ[ℤ] ℤ)

private def coordinate1 : M ⊗[ℤ] TensorPower ℤ 1 ℤ ≃ₗ[ℤ] ℤ :=
  (ModuleCat.Algebra.Hochschild.oneEquiv ℤ ℤ M).trans
    ((TensorProduct.rid ℤ M).trans (ULift.moduleEquiv : M ≃ₗ[ℤ] ℤ))

private lemma coordinate0_pure (m : ℤ) (a : Fin 0 → ℤ) :
    coordinate0 (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) = m := by
  change (ULift.moduleEquiv : M ≃ₗ[ℤ] ℤ)
    (ModuleCat.Algebra.Hochschild.zeroEquiv ℤ ℤ M
      (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a)) = m
  rw [ModuleCat.Algebra.Hochschild.zeroEquiv_tprod]
  rfl

private lemma coordinate1_pure (m a : ℤ) :
    coordinate1
      (ULift.up m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) = a * m := by
  rw [← ModuleCat.Algebra.Hochschild.oneEquiv_symm_tmul ℤ ℤ M (ULift.up m) a]
  change (ULift.moduleEquiv : M ≃ₗ[ℤ] ℤ)
    (TensorProduct.rid ℤ M
      (ModuleCat.Algebra.Hochschild.oneEquiv ℤ ℤ M
        ((ModuleCat.Algebra.Hochschild.oneEquiv ℤ ℤ M).symm (ULift.up m ⊗ₜ[ℤ] a)))) =
      a * m
  rw [LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul]
  change (a : ℤ) • m = a * m
  exact smul_eq_mul a m

private def word0 : M ⊗[ℤ] TensorPower ℤ 0 ℤ :=
  ULift.up 1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 0 => 0)

private def word1 : M ⊗[ℤ] TensorPower ℤ 1 ℤ :=
  ULift.up 1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => 1)

private def word23 : M ⊗[ℤ] TensorPower ℤ 2 ℤ :=
  ULift.up 1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (![2, 3] : Fin 2 → ℤ)

example : gZero 1 = 0 ∧ gZero 1 ≠ 1 := by
  norm_num [gZero]

example : coordinate0 (((chainMap gZero 3).f 0).hom word0) = 3 := by
  unfold chainMap word0
  rw [ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod, scale_up]
  change coordinate0
    (ULift.up 3 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 0 => 0)) = 3
  exact coordinate0_pure 3 _

example : ((chainMap gZero 3).f 1).hom word1 = 0 := by
  unfold chainMap word1
  apply coordinate1.injective
  rw [map_zero, ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod, scale_up]
  change coordinate1
    (ULift.up 3 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => 0)) = 0
  rw [coordinate1_pure]
  norm_num

example : coordinate1 ((C.d 2 1).hom word23) = -6 := by
  unfold word23
  rw [ModuleCat.Algebra.Hochschild.NonUnital.complex_d_two_tprod]
  simp only [map_add, map_sub]
  norm_num [l, r, coordinate1_pure]

example :
    coordinate1 (((chainMap gId 3).f 1).hom ((C.d 2 1).hom word23)) = -18 ∧
    coordinate1 ((C.d 2 1).hom (((chainMap gId 3).f 2).hom word23)) = -18 := by
  unfold chainMap word23
  constructor
  · rw [ModuleCat.Algebra.Hochschild.NonUnital.complex_d_two_tprod]
    simp only [map_add, map_sub, map_neg]
    norm_num [l, r, chainMap,
      ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod, scale_up, coordinate1_pure]
    have hmap :
        ((ModuleCat.Algebra.Hochschild.NonUnital.complexMap l r commute l r commute
          gId (scale 3) (leftCompatibility gId 3) (rightCompatibility gId 3)).f 1).hom
          (ULift.up 1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => 6)) =
        ULift.up 3 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => 6) := by
      have hm := ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod
        l r commute l r commute gId (scale 3)
        (leftCompatibility gId 3) (rightCompatibility gId 3)
        1 (ULift.up 1) (fun _ : Fin 1 => 6)
      change
        ((ModuleCat.Algebra.Hochschild.NonUnital.complexMap l r commute l r commute
          gId (scale 3) (leftCompatibility gId 3) (rightCompatibility gId 3)).f 1).hom
          (ULift.up 1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => 6)) =
        scale 3 (ULift.up 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => 6) at hm
      rw [scale_up] at hm
      exact hm
    exact (congrArg coordinate1 hmap).trans (by simpa using coordinate1_pure 3 6)
  · rw [ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod, scale_up]
    change coordinate1
      ((C.d 2 1).hom
        (ULift.up 3 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (![2, 3] : Fin 2 → ℤ))) = -18
    rw [ModuleCat.Algebra.Hochschild.NonUnital.complex_d_two_tprod]
    simp only [map_add, map_sub]
    norm_num [l, r, coordinate1_pure]
    simpa using coordinate1_pure 3 6

example :
    coordinate0 (((chainMap gZero 2 ≫ chainMap gId 3).f 0).hom word0) = 6 := by
  unfold word0
  have h := ModuleCat.Algebra.Hochschild.NonUnital.complexMap_comp
    (lA := l) (rA := r) (hA := commute) (lB := l) (rB := r) (hB := commute)
    (g := gZero) (f := scale 2)
    (hl := leftCompatibility gZero 2) (hr := rightCompatibility gZero 2)
    (lC := l) (rC := r) (hC := commute) (g' := gId) (f' := scale 3)
    (hl' := leftCompatibility gId 3) (hr' := rightCompatibility gId 3)
  change coordinate0
    (((ModuleCat.Algebra.Hochschild.NonUnital.complexMap l r commute l r commute
        gZero (scale 2) (leftCompatibility gZero 2) (rightCompatibility gZero 2) ≫
      ModuleCat.Algebra.Hochschild.NonUnital.complexMap l r commute l r commute
        gId (scale 3) (leftCompatibility gId 3) (rightCompatibility gId 3)).f 0).hom
        (ULift.up 1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 0 => 0))) = 6
  rw [← h, ModuleCat.Algebra.Hochschild.NonUnital.complexMap_f_tprod]
  change coordinate0
    (ULift.up 6 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 0 => 0)) = 6
  exact coordinate0_pure 6 _

example : chainMap gId 1 = 𝟙 C := by
  unfold chainMap
  simp only [scale, one_smul]
  exact ModuleCat.Algebra.Hochschild.NonUnital.complexMap_id l r commute

end NonunitalCoefficientMapTests
