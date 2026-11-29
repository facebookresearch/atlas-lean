/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.IdealFiltrationZeroIso
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.FiltrationExhaustive
public import Mathlib.Algebra.Algebra.Bilinear
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero ideal words at filtration zero

The first-factor ideal of Q×Q has an explicit linear quotient section. Its ideal word
(2,0)⊗(5,0) maps to filtration zero with ambient product coordinate 10, and the inverse
returns the original ideal word. The nonzero word and its image are actual cycles. With
passive coefficient 3 the positive word has coordinate 30.
The stage exhausts degree 1 at cutoff 2 and the positive zero endpoint is retained. These
checks concern actual words and degreewise filtration bounds, with no flatness or
projectivity premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct NonUnitalSubalgebra.Quotient

namespace MathlibExtTest.HochschildIdealFiltrationZero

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

private abbrev u : I.Algebra := ⟨(2, 0), rfl⟩
private abbrev v : I.Algebra := ⟨(5, 0), rfl⟩
private abbrev idealPair : Fin 2 → I.Algebra := Fin.cons u (fun _ : Fin 1 => v)
private abbrev ambientPair : Fin 2 → A := Fin.cons (2, 0) (fun _ : Fin 1 => (5, 0))
private def idealWord : (bComplex ℚ I.Algebra).X 1 :=
  (TensorPower.consEquiv ℚ I.Algebra 1).symm (PiTensorProduct.tprod ℚ idealPair)
private def e := naiveFiltrationZeroIdealIso ℚ A I splitting
private def image : naiveWordFiltration ℚ A I 0 1 := (e.hom.f 1).hom idealWord

private theorem forward_word : relativeNaiveWordMap ℚ A I 1 image.val =
    PiTensorProduct.tprod ℚ ambientPair := by
  have h := congrArg (fun f => f idealWord) (naiveFiltrationZeroIdealIso_hom_word ℚ A I splitting 1)
  change relativeNaiveWordMap ℚ A I 1 image.val = PiTensorProduct.map
    (fun _ : Fin 2 => (I.subtypeHom : I.Algebra →ₗ[ℚ] A))
    (TensorPower.consEquiv ℚ I.Algebra 1 idealWord) at h
  have hi : TensorPower.consEquiv ℚ I.Algebra 1 idealWord =
      PiTensorProduct.tprod ℚ idealPair :=
    (TensorPower.consEquiv ℚ I.Algebra 1).apply_symm_apply _
  rw [hi, PiTensorProduct.map_tprod] at h
  refine h.trans ?_
  apply congrArg (PiTensorProduct.tprod ℚ)
  funext i
  fin_cases i <;> rfl
private theorem image_value : coordinate false false
    (relativeNaiveWordMap ℚ A I 1 image.val) = 10 := by
  rw [forward_word, coordinate_tprod]
  norm_num [projection, ambientPair]

private theorem ideal_cycle : ((bComplex ℚ I.Algebra).d 1 0).hom idealWord = 0 := by
  have hm : u * v = v * u := by
    apply Subtype.ext
    change ((2, 0) : A) * (5, 0) = (5, 0) * (2, 0)
    norm_num
  have hf : hochschildMulAdjacent (0 : Fin 1) idealPair = (fun _ : Fin 1 => u * v) := by
    funext i
    fin_cases i
    rfl
  have hl : hochschildMulAdjacent (0 : Fin 1)
      (fun i => idealPair ((finRotate 2).symm i)) = (fun _ : Fin 1 => v * u) := by
    funext i
    fin_cases i
    have h0 : (finRotate 2).symm (0 : Fin 2) = 1 := by decide
    have h1 : (finRotate 2).symm (1 : Fin 2) = 0 := by decide
    change idealPair ((finRotate 2).symm 0) * idealPair ((finRotate 2).symm 1) = v * u
    rw [h0, h1]
    rfl
  apply (TensorPower.consEquiv ℚ I.Algebra 0).injective
  rw [map_zero]
  change regularWordBoundary ℚ I.Algebra 0 (PiTensorProduct.tprod ℚ idealPair) = 0
  rw [regularWordBoundary_eq_sum, Fin.sum_univ_two, LinearMap.add_apply]
  change (1 : ℤ) • regularWordFace ℚ I.Algebra 0 (0 : Fin 1).castSucc
      (PiTensorProduct.tprod ℚ idealPair) +
    (-1 : ℤ) • regularWordFace ℚ I.Algebra 0 (Fin.last 1)
      (PiTensorProduct.tprod ℚ idealPair) = 0
  rw [regularWordFace_castSucc_tprod, regularWordFace_last_tprod, hf, hl, hm]
  simp

private theorem image_cycle : ((naiveFilteredWordComplex ℚ A I 0).d 1 0).hom image = 0 := by
  have h := congrArg (fun f => f.hom idealWord) (e.hom.comm 1 0)
  change ((naiveFilteredWordComplex ℚ A I 0).d 1 0).hom image =
    (e.hom.f 0).hom (((bComplex ℚ I.Algebra).d 1 0).hom idealWord) at h
  exact h.trans (by rw [ideal_cycle]; exact (e.hom.f 0).hom.map_zero)

example : ((bComplex ℚ I.Algebra).d 1 0).hom idealWord = 0 := ideal_cycle
example : ((naiveFilteredWordComplex ℚ A I 0).d 1 0).hom image = 0 := image_cycle

example : coordinate false false (relativeNaiveWordMap ℚ A I 1 image.val) = 10 := image_value
private theorem image_ne_zero : image ≠ 0 := by
  intro h
  have hz : image.val = 0 := congrArg Subtype.val h
  have hv : coordinate false false (relativeNaiveWordMap ℚ A I 1 image.val) = 0 :=
    (congrArg (fun z => coordinate false false (relativeNaiveWordMap ℚ A I 1 z)) hz).trans
      ((congrArg (coordinate false false) (relativeNaiveWordMap ℚ A I 1).map_zero).trans
        (coordinate false false).map_zero)
  have : (10 : ℚ) = 0 := image_value.symm.trans hv
  norm_num at this
example : image ≠ 0 := image_ne_zero
example : idealWord ≠ 0 := by
  intro h
  exact image_ne_zero ((congrArg (e.hom.f 1).hom h).trans (e.hom.f 1).hom.map_zero)
example : (e.inv.f 1).hom image = idealWord := by
  have h := congrArg (fun f => (f.f 1).hom idealWord) e.hom_inv_id
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] using h

private def positiveWord : (positiveBarComplex ℚ I.Algebra ℚ).X 2 :=
  (positiveBarWordIso ℚ I.Algebra ℚ 1).inv.hom
    ((3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ idealPair)
private def ePositive := positiveFiltrationZeroIdealIso ℚ A I ℚ splitting
private def positiveImage : barWordFiltration ℚ A I ℚ 0 1 :=
  (ePositive.hom.f 2).hom positiveWord
private def coefficientRead : ℚ ⊗[ℚ] TensorPower ℚ 2 A →ₗ[ℚ] ℚ :=
  (LinearMap.mul' ℚ ℚ).comp (TensorProduct.map LinearMap.id (coordinate false false))

private theorem positive_forward_word : relativePositiveBarWordMap ℚ A I ℚ 1 positiveImage.val =
    (3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ ambientPair := by
  have h := congrArg (fun f => f positiveWord)
    (positiveFiltrationZeroIdealIso_hom_word ℚ A I ℚ splitting 1)
  change relativePositiveBarWordMap ℚ A I ℚ 1 positiveImage.val =
    TensorProduct.map LinearMap.id
      (PiTensorProduct.map (fun _ : Fin 2 => (I.subtypeHom : I.Algebra →ₗ[ℚ] A)))
      ((positiveBarWordIso ℚ I.Algebra ℚ 1).hom.hom positiveWord) at h
  have hi : (positiveBarWordIso ℚ I.Algebra ℚ 1).hom.hom positiveWord =
      (3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ idealPair := by
    have hx := congrArg (fun f => f.hom
      ((3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ idealPair))
      (positiveBarWordIso ℚ I.Algebra ℚ 1).inv_hom_id
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using hx
  rw [hi, TensorProduct.map_tmul, LinearMap.id_apply, PiTensorProduct.map_tprod] at h
  refine h.trans ?_
  apply congrArg (fun t => (3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ t)
  funext i
  fin_cases i <;> rfl

private theorem positive_value : coefficientRead
    (relativePositiveBarWordMap ℚ A I ℚ 1 positiveImage.val) = 30 := by
  rw [positive_forward_word]
  change LinearMap.mul' ℚ ℚ (TensorProduct.map LinearMap.id (coordinate false false)
    ((3 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ ambientPair)) = 30
  rw [TensorProduct.map_tmul, LinearMap.id_apply, coordinate_tprod]
  change (3 : ℚ) * ((2 : ℚ) * 5) = 30
  norm_num
example : coefficientRead (relativePositiveBarWordMap ℚ A I ℚ 1 positiveImage.val) = 30 :=
  positive_value
example : positiveImage ≠ 0 := by
  intro h
  have hz : positiveImage.val = 0 := congrArg Subtype.val h
  have hv : coefficientRead (relativePositiveBarWordMap ℚ A I ℚ 1 positiveImage.val) = 0 :=
    (congrArg (fun z => coefficientRead (relativePositiveBarWordMap ℚ A I ℚ 1 z)) hz).trans
      ((congrArg coefficientRead (relativePositiveBarWordMap ℚ A I ℚ 1).map_zero).trans
        coefficientRead.map_zero)
  have : (30 : ℚ) = 0 := positive_value.symm.trans hv
  norm_num at this
example : (ePositive.inv.f 2).hom positiveImage = positiveWord := by
  have h := congrArg (fun f => (f.f 2).hom positiveWord) ePositive.hom_inv_id
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] using h
example : naiveWordFiltration ℚ A I 2 1 = ⊤ :=
  naiveWordFiltration_eq_top ℚ A I (p := 2) (n := 1) (by decide)
example : IsIso ((naiveFilteredWordInclusion ℚ A I 2).f 1) :=
  naiveFilteredWordInclusion_f_isIso ℚ A I (p := 2) (n := 1) (by decide)
example : IsZero ((barFilteredWordComplex ℚ A I ℚ 0).X 0) :=
  positiveFiltrationZero_isZero_zero ℚ A I ℚ

end MathlibExtTest.HochschildIdealFiltrationZero
