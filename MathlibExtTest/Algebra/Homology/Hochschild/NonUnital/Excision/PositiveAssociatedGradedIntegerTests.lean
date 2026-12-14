/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.PositiveBarAssociatedGraded
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A nonzero positive associated-graded differential over the integers

In A = ℤ×ℤ take I = {0}×ℤ, f = (0,1) in I and e = (1,0) in its quotient section.
The word f⊗f⊗e has one quotient entry. Its positive bar boundary is f⊗e because
f²=f and fe=0. Both words remain in grade one, in actual complex degrees three and two.

An independent second-coordinate/first-coordinate reader kills the all-ideal lower stage,
so it descends to the actual target quotient and reads the differential as one. The all-ideal
word f⊗f⊗f is a separate control killed by projection to this grade.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators NonUnitalSubalgebra.Quotient

namespace MathlibExtTest.PositiveAssociatedGradedInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev A := ℤ × ℤ

private def I : NonUnitalSubalgebra ℤ A where
  carrier := {a | a.1 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1 + b.1 = 0
    change a.1 = 0 at ha
    change b.1 = 0 at hb
    rw [ha, hb, zero_add]
  mul_mem' {a b} ha _hb := by
    change a.1 * b.1 = 0
    change a.1 = 0 at ha
    rw [ha, zero_mul]
  smul_mem' r a ha := by
    change r • a.1 = 0
    change a.1 = 0 at ha
    rw [ha, smul_zero]

private instance : I.IsTwoSided where
  mul_mem_left a {x} hx := by
    change a.1 * x.1 = 0
    change x.1 = 0 at hx
    rw [hx, mul_zero]
  mul_mem_right {x} hx a := by
    change x.1 * a.1 = 0
    change x.1 = 0 at hx
    rw [hx, zero_mul]

private abbrev f : A := (0, 1)
private abbrev e : A := (1, 0)
private abbrev P := positiveBarComplex ℤ A ℤ
private abbrev K := relativePositiveBarComplex ℤ A I ℤ
private abbrev q := positiveBarQuotientMap ℤ A I ℤ
private abbrev E (n : ℕ) := HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)
private abbrev kernelCoordinate (n : ℕ) := PreservesKernel.iso (E n) q
private abbrev wordIso (n : ℕ) := positiveBarWordIso ℤ A ℤ n
private abbrev quotientWordIso (n : ℕ) := positiveBarWordIso ℤ I.Quotient ℤ n

private def raw (n : ℕ) (a : Fin n → A) : P.X (n + 1) :=
  (wordIso n).inv.hom ((1 : ℤ) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons f a))

private lemma raw_word (n : ℕ) (a : Fin n → A) :
    (wordIso n).hom.hom (raw n a) =
      (1 : ℤ) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons f a) := by
  have h := ConcreteCategory.congr_hom (wordIso n).inv_hom_id
    ((1 : ℤ) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons f a))
  exact h

private lemma quotient_f_zero : NonUnitalSubalgebra.Quotient.mkL I f = 0 :=
  (NonUnitalSubalgebra.Quotient.mk_eq_zero I f).2 (by rfl)

private lemma quotient_raw_zero (n : ℕ) (a : Fin n → A) : (q.f (n + 1)).hom (raw n a) = 0 := by
  apply (ModuleCat.mono_iff_injective (quotientWordIso n).hom).1 inferInstance
  have h := ConcreteCategory.congr_hom
    (positiveBarQuotientMap_f_comp_wordIso ℤ A I ℤ n) (raw n a)
  change (quotientWordIso n).hom.hom ((q.f (n + 1)).hom (raw n a)) =
    TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      (PiTensorProduct.map (fun _ : Fin (n + 1) => NonUnitalSubalgebra.Quotient.mkL I))
      ((wordIso n).hom.hom (raw n a)) at h
  rw [raw_word, TensorProduct.map_tmul, LinearMap.id_apply, PiTensorProduct.map_tprod] at h
  have ht : PiTensorProduct.tprod ℤ
      (fun i : Fin (n + 1) => NonUnitalSubalgebra.Quotient.mkL I (Fin.cons f a i)) = 0 :=
    (PiTensorProduct.tprod ℤ).map_coord_zero (0 : Fin (n + 1)) quotient_f_zero
  rw [ht, TensorProduct.tmul_zero] at h
  exact h.trans (map_zero (quotientWordIso n).hom.hom).symm

private def rawMap (n : ℕ) (a : Fin n → A) : Z ⟶ P.X (n + 1) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (P.X (n + 1)) (raw n a))

private lemma rawMap_quotient_zero (n : ℕ) (a : Fin n → A) : rawMap n a ≫ q.f (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (q.f (n + 1)).hom (r • raw n a) = 0
  rw [map_smul, quotient_raw_zero, smul_zero]

private def pointMap (n : ℕ) (a : Fin n → A) : Z ⟶ K.X (n + 1) :=
  kernel.lift (q.f (n + 1)) (rawMap n a) (rawMap_quotient_zero n a) ≫
    (kernelCoordinate n).inv

private lemma pointMap_inclusion (n : ℕ) (a : Fin n → A) :
    pointMap n a ≫ (kernel.ι q).f (n + 1) = rawMap n a := by
  change (kernel.lift (q.f (n + 1)) (rawMap n a) (rawMap_quotient_zero n a) ≫
    (PreservesKernel.iso (E n) q).inv) ≫ (E n).map (kernel.ι q) = rawMap n a
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

private abbrev point (n : ℕ) (a : Fin n → A) : K.X (n + 1) := (pointMap n a).hom (1 : ℤ)

private lemma point_word (n : ℕ) (a : Fin n → A) :
    relativePositiveBarWordMap ℤ A I ℤ n (point n a) =
      (1 : ℤ) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons f a) := by
  have h := ConcreteCategory.congr_hom (pointMap_inclusion n a) (1 : ℤ)
  change ((kernel.ι q).f (n + 1)).hom (point n a) =
    LinearMap.toSpanSingleton ℤ (P.X (n + 1)) (raw n a) (1 : ℤ) at h
  rw [LinearMap.toSpanSingleton_apply_one] at h
  change (wordIso n).hom.hom (((kernel.ι q).f (n + 1)).hom (point n a)) = _
  exact (congrArg (wordIso n).hom.hom h).trans (raw_word n a)

private lemma wordMap_injective (n : ℕ) :
    Function.Injective (relativePositiveBarWordMap ℤ A I ℤ n) := by
  intro x y h
  apply (ModuleCat.mono_iff_injective ((kernel.ι q).f (n + 1))).1 inferInstance
  exact (ModuleCat.mono_iff_injective (wordIso n).hom).1 inferInstance h

private abbrev inputTail : Fin 2 → A := ![f, e]
private abbrev outputTail : Fin 1 → A := ![e]
private abbrev allIdealTail : Fin 2 → A := ![f, f]
private abbrev letters : Fin 3 → A := Fin.cons f inputTail
private abbrev outputLetters : Fin 2 → A := Fin.cons f outputTail
private abbrev allIdealLetters : Fin 3 → A := Fin.cons f allIdealTail
private abbrev word := PiTensorProduct.tprod ℤ letters
private abbrev outputWord := PiTensorProduct.tprod ℤ outputLetters

private lemma input_count : idealEntryCount ℤ A I letters = 2 := by
  classical
  have h : Finset.univ.filter (fun i : Fin 3 => letters i ∈ I.toSubmodule) = {0, 1} := by
    ext i
    fin_cases i <;> simp [letters, inputTail, I, f, e]
  unfold idealEntryCount
  rw [h]
  decide

private lemma output_count : idealEntryCount ℤ A I outputLetters = 1 := by
  classical
  have h : Finset.univ.filter (fun i : Fin 2 => outputLetters i ∈ I.toSubmodule) = {0} := by
    ext i
    fin_cases i <;> simp [outputLetters, outputTail, I, f, e]
  unfold idealEntryCount
  rw [h]
  decide

private lemma allIdeal_count : idealEntryCount ℤ A I allIdealLetters = 3 := by
  classical
  have h : Finset.univ.filter (fun i : Fin 3 => allIdealLetters i ∈ I.toSubmodule) = Finset.univ := by
    ext i
    fin_cases i <;> simp [allIdealLetters, allIdealTail, I, f]
  unfold idealEntryCount
  rw [h]
  decide

private def input : barWordFiltration ℤ A I ℤ 1 2 := ⟨point 2 inputTail, by
  change relativePositiveBarWordMap ℤ A I ℤ 2 (point 2 inputTail) ∈
    coefficientIdealWordSpan ℤ A I ℤ 3 2
  rw [point_word]
  apply Submodule.subset_span
  exact ⟨1, letters, by rw [input_count]; decide, rfl⟩⟩

private def output : barWordFiltration ℤ A I ℤ 1 1 := ⟨point 1 outputTail, by
  change relativePositiveBarWordMap ℤ A I ℤ 1 (point 1 outputTail) ∈
    coefficientIdealWordSpan ℤ A I ℤ 2 1
  rw [point_word]
  apply Submodule.subset_span
  exact ⟨1, outputLetters, by rw [output_count]; decide, rfl⟩⟩

private def allIdeal : barWordFiltration ℤ A I ℤ 1 2 := ⟨point 2 allIdealTail, by
  change relativePositiveBarWordMap ℤ A I ℤ 2 (point 2 allIdealTail) ∈
    coefficientIdealWordSpan ℤ A I ℤ 3 2
  rw [point_word]
  apply Submodule.subset_span
  exact ⟨1, allIdealLetters, by rw [allIdeal_count]; decide, rfl⟩⟩

private def readWord : TensorPower ℤ 2 A →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
    ![LinearMap.snd ℤ ℤ ℤ, LinearMap.fst ℤ ℤ ℤ])

private lemma readWord_tprod (a : Fin 2 → A) :
    readWord (PiTensorProduct.tprod ℤ a) = (a 0).2 * (a 1).1 := by
  simp [readWord, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]

private def readCoefficient : ℤ ⊗[ℤ] TensorPower ℤ 2 A →ₗ[ℤ] ℤ :=
  (LinearMap.mul' ℤ ℤ).comp (TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) readWord)

private lemma readCoefficient_tprod (v : ℤ) (a : Fin 2 → A) :
    readCoefficient (v ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) = v * ((a 0).2 * (a 1).1) := by
  change LinearMap.mul' ℤ ℤ (TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) readWord
    (v ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change v * readWord (PiTensorProduct.tprod ℤ a) = _
  rw [readWord_tprod]

private lemma readCoefficient_allIdeal {x : ℤ ⊗[ℤ] TensorPower ℤ 2 A}
    (hx : x ∈ coefficientIdealWordSpan ℤ A I ℤ 2 2) : readCoefficient x = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, a, hcount, rfl⟩
    have hfull : Finset.univ.filter (fun i : Fin 2 => a i ∈ I.toSubmodule) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simpa only [Finset.card_univ, Fintype.card_fin, idealEntryCount] using hcount
    have hlast : a (1 : Fin 2) ∈ I.toSubmodule := by
      have hmem : (1 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 => a i ∈ I.toSubmodule) := by
        rw [hfull]
        exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
    change (a 1).1 = 0 at hlast
    rw [readCoefficient_tprod, hlast, mul_zero, mul_zero]
  | zero => exact map_zero readCoefficient
  | add x y hx hy hrx hry => rw [map_add, hrx, hry, zero_add]
  | smul r x hx hrx => rw [map_smul, hrx, smul_zero]

private abbrev stage := barWordFiltration ℤ A I ℤ 1 1
private abbrev lower := (barLowerFiltration ℤ A I ℤ 1 1).comap stage.subtype
private def readStage : stage →ₗ[ℤ] ℤ :=
  (readCoefficient.comp (relativePositiveBarWordMap ℤ A I ℤ 1)).domRestrict stage

private def readLayer : barWordLayer ℤ A I ℤ 1 1 →ₗ[ℤ] ℤ :=
  lower.liftQ readStage (by
    intro x hx
    change readCoefficient (relativePositiveBarWordMap ℤ A I ℤ 1 x.val) = 0
    apply readCoefficient_allIdeal
    change relativePositiveBarWordMap ℤ A I ℤ 1 x.val ∈
      coefficientIdealWordSpan ℤ A I ℤ 2 2 at hx
    exact hx)

private lemma readLayer_projection (x : stage) :
    readLayer (barWordLayerProjection ℤ A I ℤ 1 1 x) =
      readCoefficient (relativePositiveBarWordMap ℤ A I ℤ 1 x.val) := rfl

private lemma first_face : regularWordFace ℤ A 1 (0 : Fin 3) word = outputWord := by
  rw [regularWordFace_castSucc_tprod ℤ A 1 (0 : Fin 2)]
  apply congrArg (PiTensorProduct.tprod ℤ)
  decide

private lemma second_face : regularWordFace ℤ A 1 (1 : Fin 3) word = 0 := by
  rw [regularWordFace_castSucc_tprod ℤ A 1 (1 : Fin 2)]
  have h : hochschildMulAdjacent (1 : Fin 2) letters = ![f, 0] := by decide
  rw [h]
  exact (PiTensorProduct.tprod ℤ).map_coord_zero (1 : Fin 2) rfl

private lemma coefficient_boundary :
    coefficientWordBoundary ℤ A ℤ 1 ((1 : ℤ) ⊗ₜ[ℤ] word) = (1 : ℤ) ⊗ₜ[ℤ] outputWord := by
  rw [coefficientWordBoundary, TensorProduct.map_tmul, LinearMap.id_apply]
  have h : regularWordTruncatedBoundary ℤ A 1 word = outputWord := by
    simp [regularWordTruncatedBoundary_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply,
      Fin.sum_univ_two, first_face, second_face]
  rw [h]

private lemma filtered_d_input :
    ((barFilteredWordComplex ℤ A I ℤ 1).d 3 2).hom input = output := by
  apply Subtype.ext
  apply wordMap_injective 1
  have h := congrArg (relativePositiveBarWordMap ℤ A I ℤ 1)
    (barFilteredWordComplex_d_val ℤ A I ℤ 1 2 input)
  change relativePositiveBarWordMap ℤ A I ℤ 1
      ((((barFilteredWordComplex ℤ A I ℤ 1).d 3 2).hom input).val) =
    relativePositiveBarWordMap ℤ A I ℤ 1 ((K.d 3 2).hom input.val) at h
  rw [relativePositiveBarWordMap_d] at h
  change relativePositiveBarWordMap ℤ A I ℤ 1
      ((((barFilteredWordComplex ℤ A I ℤ 1).d 3 2).hom input).val) =
    coefficientWordBoundary ℤ A ℤ 1 (relativePositiveBarWordMap ℤ A I ℤ 2 (point 2 inputTail)) at h
  rw [point_word, coefficient_boundary] at h
  exact h.trans (point_word 1 outputTail).symm

private abbrev associated := barAssociatedWordComplex ℤ A I ℤ 1
private abbrev inputClass : associated.X 3 := barWordLayerProjection ℤ A I ℤ 1 2 input
private abbrev outputClass : associated.X 2 := barWordLayerProjection ℤ A I ℤ 1 1 output
private abbrev allIdealClass : associated.X 3 := barWordLayerProjection ℤ A I ℤ 1 2 allIdeal

private lemma actual_d_input : (associated.d 3 2).hom inputClass = outputClass := by
  rw [barAssociatedWordComplex_d_projection, filtered_d_input]

private lemma output_decode : readLayer outputClass = 1 := by
  rw [readLayer_projection]
  change readCoefficient (relativePositiveBarWordMap ℤ A I ℤ 1 (point 1 outputTail)) = 1
  rw [point_word, readCoefficient_tprod]
  rfl

private lemma allIdeal_class_zero : allIdealClass = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).2
  change relativePositiveBarWordMap ℤ A I ℤ 2 (point 2 allIdealTail) ∈
    coefficientIdealWordSpan ℤ A I ℤ 3 3
  rw [point_word]
  apply Submodule.subset_span
  exact ⟨1, allIdealLetters, by rw [allIdeal_count]; decide, rfl⟩

example : readLayer ((associated.d 3 2).hom inputClass) = 1 := by
  rw [actual_d_input]
  exact output_decode

example : (associated.d 3 2).hom inputClass ≠ 0 := by
  intro h
  have hd := congrArg readLayer h
  rw [actual_d_input, output_decode, map_zero] at hd
  exact (by decide : (1 : ℤ) ≠ 0) hd

example : inputClass ≠ 0 := by
  intro h
  have hd := actual_d_input
  rw [h, map_zero] at hd
  have hr := congrArg readLayer hd
  rw [map_zero, output_decode] at hr
  exact (by decide : (0 : ℤ) ≠ 1) hr

example : allIdealClass = 0 := allIdeal_class_zero

example : (associated.d 3 2).hom allIdealClass = 0 := by
  rw [allIdeal_class_zero, map_zero]

end MathlibExtTest.PositiveAssociatedGradedInteger
