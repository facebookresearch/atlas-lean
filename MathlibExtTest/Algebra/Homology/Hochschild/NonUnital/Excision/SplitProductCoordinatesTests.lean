/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.SplitWordDirectSum
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.NaiveFiltrationComplex
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.PositiveBarAssociatedGraded
public import Mathlib.Algebra.Algebra.Bilinear
public meta import Mathlib.Tactic.NormNum

/-!
# Concrete quotient sections and colored tensor coordinates

The first factor in Q×Q is a two-sided ideal. The second-coordinate functional descends to
its quotient, and inserting it into the second factor gives an actual linear section. The
four colored coordinates of (2,3)⊗(5,7) are detected by products 10,14,15,21. Their sum returns
the original word. The finite direct-sum map has the same concrete coordinate, and the
lower/associated filtered complexes have the specified zero endpoint.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators NonUnitalSubalgebra.Quotient

namespace MathlibExtTest.HochschildExcisionSplitProduct

private abbrev A := ℚ × ℚ
private def I : NonUnitalSubalgebra ℚ A where
  carrier := {a | a.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.2 + b.2 = 0
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    rw [ha, hb, add_zero]
  mul_mem' {a b} _ha hb := by
    change a.2 * b.2 = 0
    change b.2 = 0 at hb
    rw [hb, mul_zero]
  smul_mem' r a ha := by
    change r • a.2 = 0
    change a.2 = 0 at ha
    rw [ha, smul_zero]
private instance : I.IsTwoSided where
  mul_mem_left a {x} hx := by
    change a.2 * x.2 = 0
    change x.2 = 0 at hx
    rw [hx, mul_zero]
  mul_mem_right {x} hx a := by
    change x.2 * a.2 = 0
    change x.2 = 0 at hx
    rw [hx, zero_mul]

private def quotientCoordinate : I.Quotient →ₗ[ℚ] ℚ :=
  I.toSubmodule.liftQ (LinearMap.snd ℚ ℚ ℚ) (by
    intro a ha
    change a.2 = 0
    change a.2 = 0 at ha
    exact ha)
private def splitting : I.KSplit where
  sectionMap := (0 : I.Quotient →ₗ[ℚ] ℚ).prod quotientCoordinate
  section_spec := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on I.toSubmodule q ?_
    intro a
    change (Submodule.Quotient.mk ((0, a.2) : A) : I.Quotient) = Submodule.Quotient.mk a
    apply (Submodule.Quotient.eq I.toSubmodule).2
    change a.2 - a.2 = 0
    exact sub_self _

private theorem entry_end (c : Bool) (a : A) :
    splitWordEntryMap ℚ A I splitting c (splitWordEntryProjection ℚ A I splitting c a) =
      if c then (0, a.2) else (a.1, 0) := by
  cases c
  · change (splitting.projection a : A) = (a.1, 0)
    rw [splitting.projection_val]
    change a - (0, a.2) = (a.1, 0)
    ext <;> simp
  · rfl

private abbrev a : Fin 2 → A := Fin.cons (2, 3) (fun _ : Fin 1 => (5, 7))
private abbrev word := PiTensorProduct.tprod ℚ a
private def component (colour : Fin 2 → Bool) : TensorPower ℚ 2 A →ₗ[ℚ] TensorPower ℚ 2 A :=
  (splitWordToAmbient ℚ A I splitting colour).comp
    (splitAmbientToWord ℚ A I splitting colour)
private theorem component_word (colour : Fin 2 → Bool) :
    component colour word = PiTensorProduct.tprod ℚ
      (fun i => if colour i then (0, (a i).2) else ((a i).1, 0)) := by
  change splitWordToAmbient ℚ A I splitting colour
    (splitAmbientToWord ℚ A I splitting colour (PiTensorProduct.tprod ℚ a)) = _
  rw [splitAmbientToWord_tprod, splitWordToAmbient_tprod]
  apply congrArg (PiTensorProduct.tprod ℚ)
  funext i
  exact entry_end (colour i) (a i)

private def projection (c : Bool) : A →ₗ[ℚ] ℚ :=
  if c then LinearMap.snd ℚ ℚ ℚ else LinearMap.fst ℚ ℚ ℚ
private abbrev oneFactor : TensorPower ℚ 1 A ≃ₗ[ℚ] A :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0
private def coordinate (c d : Bool) : TensorPower ℚ 2 A →ₗ[ℚ] ℚ :=
  (LinearMap.mul' ℚ ℚ).comp
    ((TensorProduct.map (projection c) ((projection d).comp oneFactor.toLinearMap)).comp
      (TensorPower.consEquiv ℚ A 1).symm.toLinearMap)
private theorem coordinate_tprod (c d : Bool) (b : Fin 2 → A) :
    coordinate c d (PiTensorProduct.tprod ℚ b) = projection c (b 0) * projection d (b 1) := by
  change LinearMap.mul' ℚ ℚ
    (TensorProduct.map (projection c) ((projection d).comp oneFactor.toLinearMap)
      ((TensorPower.consEquiv ℚ A 1).symm (PiTensorProduct.tprod ℚ b))) = _
  rw [TensorPower.consEquiv_symm_tprod, TensorProduct.map_tmul]
  change projection c (b 0) * projection d (oneFactor (PiTensorProduct.tprod ℚ (Fin.tail b))) = _
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

private abbrev ff : Fin 2 → Bool := fun _ => false
private abbrev ft : Fin 2 → Bool := Fin.cons false (fun _ : Fin 1 => true)
private abbrev tf : Fin 2 → Bool := Fin.cons true (fun _ : Fin 1 => false)
private abbrev tt : Fin 2 → Bool := fun _ => true

example : splitting.sectionMap (NonUnitalSubalgebra.Quotient.mkL I (2, 3)) = (0, 3) := rfl
example : (splitting.projection (2, 3) : A) = (2, 0) := by
  rw [splitting.projection_val]
  change (2, 3) - (0, 3) = (2, 0)
  norm_num
example : coordinate false false (component ff word) = 10 := by
  rw [component_word, coordinate_tprod]
  norm_num [projection, ff, a]
private theorem ft_value : coordinate false true (component ft word) = 14 := by
  rw [component_word, coordinate_tprod]
  norm_num [projection, ft, a]
example : coordinate false true (component ft word) = 14 := ft_value
example : coordinate true false (component tf word) = 15 := by
  rw [component_word, coordinate_tprod]
  norm_num [projection, tf, a]
example : coordinate true true (component tt word) = 21 := by
  rw [component_word, coordinate_tprod]
  norm_num [projection, tt, a]
example : coordinate true false (component ft word) = 0 := by
  rw [component_word, coordinate_tprod]
  norm_num [projection, ft, a]

example : component ft word ≠ 0 := by
  intro h
  have hz : coordinate false true (component ft word) = 0 :=
    (congrArg (coordinate false true) h).trans (coordinate false true).map_zero
  have : (14 : ℚ) = 0 := ft_value.symm.trans hz
  norm_num at this

example : ∑ colour : Fin 2 → Bool, component colour word = word :=
  splitWord_reconstruct ℚ A I splitting word

example : coordinate false true (splitWordDirectSumEquiv ℚ A I splitting 2
    (DirectSum.lof ℚ (Fin 2 → Bool) (fun c => splitWordTensor ℚ A I c) ft
      (splitAmbientToWord ℚ A I splitting ft word))) = 14 := by
  rw [splitWordDirectSumEquiv_lof]
  change coordinate false true (component ft word) = 14
  rw [component_word, coordinate_tprod]
  norm_num [projection, ft, a]

example : IsZero ((naiveLowerWordComplex ℚ A I 0).X 1) := by
  rw [naiveLowerWordComplex_zero_X]
  exact ModuleCat.isZero_of_subsingleton _
example : IsZero ((barAssociatedWordComplex ℚ A I ℚ 0).X 0) :=
  barAssociatedWordComplex_isZero_zero ℚ A I ℚ 0

end MathlibExtTest.HochschildExcisionSplitProduct
