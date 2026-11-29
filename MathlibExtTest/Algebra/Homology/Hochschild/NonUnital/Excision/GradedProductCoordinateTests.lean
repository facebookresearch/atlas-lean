/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.GradedSplitWordIso
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.SplitWordTensorGrouping
public import Mathlib.Algebra.Algebra.Bilinear
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Actual associated-grade representatives and a signed bar word

For the first-factor ideal of Q×Q, the quotient section is constructed from the second
coordinate. A mixed word (2,0)⊗(0,7) is reconstructed in the actual relative kernel, placed
in filtration 1 and projected to its layer. Its graded coordinate has value 14 and the class
is nonzero. Grouping places quotient factors before ideal factors. Separately, the raw
positive-bar word (0,7),(2,0),(5,0), with coefficient 3, has signed coordinate -210: only its
second adjacent face survives. The comparison owners give term isomorphisms; this client
uses their actual representatives rather than an assumed comparison outcome.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators NonUnitalSubalgebra.Quotient

namespace MathlibExtTest.HochschildExcisionGradedProduct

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
    apply Submodule.Quotient.induction_on q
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

private abbrev a : Fin 2 → A := Fin.cons (2, 0) (fun _ : Fin 1 => (0, 7))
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

private abbrev mask : Fin 2 → Bool := Fin.cons false (fun _ : Fin 1 => true)
private def colour : splitWordGradeColours 1 2 := ⟨mask, by
  classical
  unfold quotientEntryCount
  have h : Finset.univ.filter (fun i : Fin 2 => mask i = true) = {1} := by
    ext i
    fin_cases i <;> simp [mask]
  rw [h]
  simp⟩
private abbrev Γ := naiveSplitWordGradeCoordinates ℚ A I 1 1
private abbrev RelativeCoordinates := naiveRelativeSplitWordGradeCoordinates ℚ A I 1 1
private def data : Γ := by
  classical
  exact Pi.single colour (splitAmbientToWord ℚ A I splitting mask word)
private def relativeData : RelativeCoordinates := ⟨data, by
  rw [naiveRelativeSplitWordGradeSpace_eq_top ℚ A I 1 1 (by decide)]
  trivial⟩
private def stage : naiveWordFiltration ℚ A I 1 1 :=
  naiveFixedGradeToStage ℚ A I splitting 1 1 relativeData
private def classZ : naiveWordLayer ℚ A I 1 1 := naiveWordLayerProjection ℚ A I 1 1 stage
private def e := naiveGradedSplitWordIso ℚ A I splitting 1 1

private theorem decoded : e classZ = relativeData := by
  have h := congrArg (fun f : RelativeCoordinates →ₗ[ℚ] RelativeCoordinates => f relativeData)
    (naiveLayerToRelativeFixedGrade_comp_inverse ℚ A I splitting 1 1)
  change naiveLayerToRelativeFixedGrade ℚ A I splitting 1 1
    (naiveRelativeFixedGradeToLayer ℚ A I splitting 1 1 relativeData) = relativeData at h
  exact h

private theorem physical_representative : relativeNaiveWordMap ℚ A I 1 stage.val = word := by
  classical
  have h := naiveFixedGradeToStage_word ℚ A I splitting 1 1 relativeData
  change relativeNaiveWordMap ℚ A I 1 stage.val =
    ∑ c : splitWordGradeColours 1 2, splitWordToAmbient ℚ A I splitting c.val (data c) at h
  have hs : (∑ c : splitWordGradeColours 1 2,
      splitWordToAmbient ℚ A I splitting c.val (data c)) = component mask word := by
    calc
      _ = splitWordToAmbient ℚ A I splitting colour.val (data colour) := by
        apply Finset.sum_eq_single colour
        · intro c _ hc
          simp only [data, Pi.single_eq_of_ne hc, map_zero]
        · simp
      _ = component mask word := by
        simp only [data, Pi.single_eq_same]
        rfl
  refine h.trans (hs.trans ?_)
  rw [component_word]
  apply congrArg (PiTensorProduct.tprod ℚ)
  funext i
  fin_cases i <;> rfl

private def readCoordinate : naiveWordLayer ℚ A I 1 1 →ₗ[ℚ] ℚ :=
  (coordinate false true).comp ((splitWordToAmbient ℚ A I splitting mask).comp
    ((LinearMap.proj colour).comp
      ((naiveRelativeSplitWordGradeSpace ℚ A I 1 1).subtype.comp e.toLinearMap)))
private theorem class_value : readCoordinate classZ = 14 := by
  classical
  change coordinate false true
    (splitWordToAmbient ℚ A I splitting mask ((e classZ).val colour)) = 14
  rw [decoded]
  change coordinate false true (splitWordToAmbient ℚ A I splitting mask (data colour)) = 14
  simp only [data, Pi.single_eq_same]
  change coordinate false true (component mask word) = 14
  rw [component_word, coordinate_tprod]
  norm_num [projection, mask, a]

example : relativeNaiveWordMap ℚ A I 1 stage.val = word := physical_representative
example : readCoordinate classZ = 14 := class_value
example : classZ ≠ 0 := by
  intro h
  have hz : readCoordinate classZ = 0 := (congrArg readCoordinate h).trans readCoordinate.map_zero
  have : (14 : ℚ) = 0 := class_value.symm.trans hz
  norm_num at this

example : SplitWordTensorGrouping.wordEquiv ℚ A I mask
    (splitAmbientToWord ℚ A I splitting mask word) =
    PiTensorProduct.tprod ℚ (SplitWordTensorGrouping.quotientEntries ℚ A I mask
      (fun i => splitWordPositionProjection ℚ A I splitting mask i (a i))) ⊗ₜ[ℚ]
      PiTensorProduct.tprod ℚ (SplitWordTensorGrouping.idealEntries ℚ A I mask
        (fun i => splitWordPositionProjection ℚ A I splitting mask i (a i))) := by
  rw [splitAmbientToWord_tprod, SplitWordTensorGrouping.wordEquiv_tprod]

private abbrev triple : Fin 3 → A :=
  Fin.cons (0, 7) (Fin.cons (2, 0) (fun _ : Fin 1 => (5, 0)))
private theorem raw_sign : coordinate true false
    (regularWordTruncatedBoundary ℚ A 1 (PiTensorProduct.tprod ℚ triple)) = -70 := by
  rw [regularWordTruncatedBoundary_eq_sum, Fin.sum_univ_two, LinearMap.add_apply]
  change coordinate true false
    ((1 : ℤ) • regularWordFace ℚ A 1 (0 : Fin 2).castSucc (PiTensorProduct.tprod ℚ triple) +
      (-1 : ℤ) • regularWordFace ℚ A 1 (1 : Fin 2).castSucc
        (PiTensorProduct.tprod ℚ triple)) = -70
  rw [map_add, map_zsmul, map_zsmul,
    regularWordFace_castSucc_tprod ℚ A 1 (0 : Fin 2),
    regularWordFace_castSucc_tprod ℚ A 1 (1 : Fin 2), coordinate_tprod, coordinate_tprod]
  norm_num [projection, triple, hochschildMulAdjacent]
private def coefficientRead : ℚ ⊗[ℚ] TensorPower ℚ 2 A →ₗ[ℚ] ℚ :=
  (LinearMap.mul' ℚ ℚ).comp (TensorProduct.map LinearMap.id (coordinate true false))

example : coordinate true false
    (regularWordTruncatedBoundary ℚ A 1 (PiTensorProduct.tprod ℚ triple)) = -70 := raw_sign
example : coefficientRead (coefficientWordBoundary ℚ A ℚ 1
    ((3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ triple)) = -210 := by
  change LinearMap.mul' ℚ ℚ
    (TensorProduct.map LinearMap.id (coordinate true false)
      (TensorProduct.map LinearMap.id (regularWordTruncatedBoundary ℚ A 1)
        ((3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ triple))) = -210
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  change (3 : ℚ) * coordinate true false
    (regularWordTruncatedBoundary ℚ A 1 (PiTensorProduct.tprod ℚ triple)) = -210
  rw [raw_sign]
  norm_num

example (z : naiveWordLayer ℚ A I 1 0) : z = 0 :=
  naiveWordLayer_eq_zero_of_wordLength_le ℚ A I splitting 1 0 (by decide) z

end MathlibExtTest.HochschildExcisionGradedProduct
