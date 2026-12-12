/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.BifunctorBalanceExactTargetZModFour
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorReaderPostcomposition

/-!
# A noninvertible raw map for exact-target resolution readers

The input is the same original common-total class from the ring-of-order-four
client. Native resolution and postcomposition charts put it into the mapped
complex of the selected resolution. Multiplication by two is an actual raw
chain map. Its compatibility with the target map is proved from additivity,
and the public raw-reader lemma transports it without an invertibility input.

The unscaled and scaled readers give `1` and `2`. A nonzero degree-zero
homology class lies in the kernel of the raw two map, using `2 * 2 = 0` in
the coefficient ring. The existing common-total readers are also tested on
these same classes through their native computing coordinates. No inverse
of the raw two map or new reader equality is used to define an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.BifunctorPartialExactnessZModFour
open MathlibExtTest.BifunctorBalanceExactTargetZModFour

namespace MathlibExtTest.RawTwoResolutionReaderZModFour

abbrev G := sourceTensor.flip.obj unitModule
abbrev Q : ProjectiveResolution unitModule := projectiveResolution unitModule
abbrev model := (G.mapHomologicalComplex (.down ℕ)).obj Q.complex
abbrev targetModel := ((G ⋙ restriction).mapHomologicalComplex (.down ℕ)).obj Q.complex
abbrev modelIso := Q.isoLeftDerivedObj G 0
abbrev targetModelIso := Q.isoLeftDerivedObj (G ⋙ restriction) 0
abbrev coefficientHomologyIso :=
  (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.down ℕ) 0 restriction).app model

/-- Both maps are raw multiplication-by-two chain maps. -/
def rawTwo : model ⟶ model := (2 : ℤ) • 𝟙 model
def targetTwo : (restriction.mapHomologicalComplex (.down ℕ)).obj model ⟶ targetModel :=
  (2 : ℤ) • 𝟙 targetModel

/-- Actual map additivity proves the raw-map compatibility required by the public reader API. -/
theorem rawTwo_compatibility :
    (restriction.mapHomologicalComplex (.down ℕ)).map rawTwo = targetTwo ≫ 𝟙 targetModel := by
  simp only [rawTwo, targetTwo, Functor.map_zsmul, Functor.map_id, Category.comp_id]

def inputClass (x : total.homology 0) : restriction.obj (model.homology 0) :=
  (restriction.map modelIso.hom).hom (restrictedFirstClass x)

def beforeReader (d : model ⟶ model) : restriction.obj (model.homology 0) ⟶
    restriction.obj ((G.leftDerived 0).obj unitModule) :=
  restriction.map (homologyMap d 0 ≫ modelIso.inv)

def afterReader : restriction.obj (model.homology 0) ⟶
    ((transported.flip.obj unitModule).leftDerived 0).obj unitModule :=
  coefficientHomologyIso.inv ≫ homologyMap targetTwo 0 ≫
    homologyMap (𝟙 targetModel) 0 ≫ targetModelIso.inv

def afterIdentityReader : restriction.obj (model.homology 0) ⟶
    ((transported.flip.obj unitModule).leftDerived 0).obj unitModule :=
  coefficientHomologyIso.inv ≫ targetModelIso.inv

theorem afterIdentityReader_class (x : total.homology 0) :
    afterIdentityReader.hom (inputClass x) = firstReader.hom.hom x :=
  ConcreteCategory.congr_hom firstPost.inv_hom_id (firstReader.hom.hom x)

theorem afterIdentityReader_value_one :
    firstReadout.hom (afterIdentityReader.hom (inputClass commonClass)) = 1 :=
  (congrArg firstReadout.hom (afterIdentityReader_class commonClass)).trans firstClass_read

/-- The public supplied-resolution reader lemma applies to the proved noninvertible raw map. -/
theorem raw_reader_square : beforeReader rawTwo ≫ firstPost.hom = afterReader := by
  exact Q.homologyReader_postcomposition_naturality G restriction rawTwo
    (𝟙 targetModel) targetTwo rawTwo_compatibility 0

theorem homologyMap_rawTwo : homologyMap rawTwo 0 = (2 : ℤ) • 𝟙 (model.homology 0) := by
  change (HomologicalComplex.homologyFunctor C (.down ℕ) 0).map
    ((2 : ℤ) • 𝟙 model) = _
  rw [Functor.map_zsmul, Functor.map_id]

theorem homologyMap_targetTwo :
    homologyMap targetTwo 0 = (2 : ℤ) • 𝟙 (targetModel.homology 0) := by
  change (HomologicalComplex.homologyFunctor A (.down ℕ) 0).map
    ((2 : ℤ) • 𝟙 targetModel) = _
  rw [Functor.map_zsmul, Functor.map_id]

/-- The unscaled native reader returns the original pre-restriction derived class. -/
theorem beforeReader_identity (x : total.homology 0) :
    (beforeReader (𝟙 model)).hom (inputClass x) = restrictedFirstClass x := by
  have h := ConcreteCategory.congr_hom (restriction.mapIso modelIso).hom_inv_id
    (restrictedFirstClass x)
  simpa only [beforeReader, homologyMap_id, Category.id_comp] using h

/-- The raw two reader acts by two on that same original input. -/
theorem beforeReader_two (x : total.homology 0) :
    (beforeReader rawTwo).hom (inputClass x) = (2 : ℤ) • restrictedFirstClass x := by
  have hm : restriction.map (homologyMap rawTwo 0) =
      (2 : ℤ) • 𝟙 (restriction.obj (model.homology 0)) := by
    rw [homologyMap_rawTwo, Functor.map_zsmul, Functor.map_id]
  have hv := ConcreteCategory.congr_hom hm (inputClass x)
  have hi := ConcreteCategory.congr_hom (restriction.mapIso modelIso).hom_inv_id
    (restrictedFirstClass x)
  calc
    _ = (restriction.map modelIso.inv).hom
        ((restriction.map (homologyMap rawTwo 0)).hom (inputClass x)) := rfl
    _ = (restriction.map modelIso.inv).hom ((2 : ℤ) • inputClass x) :=
      congrArg (restriction.map modelIso.inv).hom hv
    _ = (2 : ℤ) • (restriction.map modelIso.inv).hom (inputClass x) :=
      (restriction.map modelIso.inv).hom.map_smul _ _
    _ = _ := congrArg (fun z => (2 : ℤ) • z) hi

theorem beforeReader_value_one :
    restrictedFirstReadout.hom ((beforeReader (𝟙 model)).hom (inputClass commonClass)) = 1 :=
  (congrArg restrictedFirstReadout.hom (beforeReader_identity commonClass)).trans
    original_class_readouts.1

theorem beforeReader_value_two :
    restrictedFirstReadout.hom ((beforeReader rawTwo).hom (inputClass commonClass)) = 2 := by
  calc
    _ = restrictedFirstReadout.hom ((2 : ℤ) • restrictedFirstClass commonClass) :=
      congrArg restrictedFirstReadout.hom (beforeReader_two commonClass)
    _ = (2 : ℤ) • restrictedFirstReadout.hom (restrictedFirstClass commonClass) :=
      restrictedFirstReadout.hom.map_smul _ _
    _ = 2 := by
      simpa only [original_class_readouts.1] using
        (show (2 : ℤ) • (1 : R) = 2 by norm_num [zsmul_eq_mul])

/-- The transported raw reader gives the numeric value through the original unit. -/
theorem afterReader_value_two : firstReadout.hom (afterReader.hom (inputClass commonClass)) = 2 := by
  have hs := ConcreteCategory.congr_hom raw_reader_square (inputClass commonClass)
  have hunit : firstPost.hom ≫ firstReadout = restrictedFirstReadout := by
    apply (cancel_epi firstPost.inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using firstPost_original_unit.symm
  have hv := ConcreteCategory.congr_hom hunit
    ((beforeReader rawTwo).hom (inputClass commonClass))
  exact (congrArg firstReadout.hom hs.symm).trans (hv.trans beforeReader_value_two)

def targetClass (x : total.homology 0) : targetModel.homology 0 :=
  targetModelIso.hom.hom (firstReader.hom.hom x)

theorem targetClass_doubled : targetClass doubledCommonClass = (2 : ℤ) • targetClass commonClass := by
  change targetModelIso.hom.hom (firstReader.hom.hom doubledCommonClass) = _
  rw [doubledCommonClass_eq_two_smul, map_smul, map_smul]

theorem targetClass_doubled_ne_zero : targetClass doubledCommonClass ≠ 0 := by
  intro h
  have hi := ConcreteCategory.congr_hom targetModelIso.hom_inv_id firstDoubledClass
  have hv : firstDoubledClass = 0 := by
    simpa only [map_zero] using hi.symm.trans (congrArg targetModelIso.inv.hom h)
  have hf := congrArg firstReadout.hom hv
  rw [firstDoubledClass_read, map_zero] at hf
  exact (by decide : (2 : R) ≠ 0) hf

theorem four_smul_restricted (x : restriction.obj (model.homology 0)) : (4 : ℤ) • x = 0 := by
  change (4 : R) • x = 0
  have h : (4 : R) = 0 := by decide
  rw [h, zero_smul]

theorem four_smul_target (x : targetModel.homology 0) : (4 : ℤ) • x = 0 := by
  apply ((ModuleCat.mono_iff_injective coefficientHomologyIso.hom).1 (by infer_instance))
  calc
    coefficientHomologyIso.hom.hom ((4 : ℤ) • x) =
        (4 : ℤ) • coefficientHomologyIso.hom.hom x := coefficientHomologyIso.hom.hom.map_smul _ _
    _ = 0 := four_smul_restricted _
    _ = coefficientHomologyIso.hom.hom 0 := coefficientHomologyIso.hom.hom.map_zero.symm

/-- A genuinely nonzero original class is killed by the raw two map. -/
theorem targetTwo_original_kernel :
    (homologyMap targetTwo 0).hom (targetClass doubledCommonClass) = 0 := by
  have h := ConcreteCategory.congr_hom homologyMap_targetTwo (targetClass doubledCommonClass)
  calc
    _ = (2 : ℤ) • targetClass doubledCommonClass := h
    _ = (2 : ℤ) • ((2 : ℤ) • targetClass commonClass) :=
      congrArg (fun z => (2 : ℤ) • z) targetClass_doubled
    _ = (4 : ℤ) • targetClass commonClass := by simp only [smul_smul, Int.reduceMul]
    _ = 0 := four_smul_target _

theorem targetTwo_not_isIso : ¬ IsIso targetTwo := by
  intro h
  letI : IsIso targetTwo := h
  letI : IsIso (homologyMap targetTwo 0) := by
    change IsIso ((HomologicalComplex.homologyFunctor A (.down ℕ) 0).map targetTwo)
    infer_instance
  have hi := (ModuleCat.mono_iff_injective (homologyMap targetTwo 0)).1 (by infer_instance)
  exact targetClass_doubled_ne_zero
    (hi (targetTwo_original_kernel.trans (homologyMap targetTwo 0).hom.map_zero.symm))

/-- The original ring, not an invertibility premise, supplies the nilpotence control. -/
example : (2 : R) ≠ 0 ∧ (2 : R) * 2 = 0 ∧ ¬ IsIso targetTwo :=
  ⟨by decide, by decide, targetTwo_not_isIso⟩

abbrev sourceTotal := Functor.projectiveResolutionBifunctorTotal sourceTensor Q Q
abbrev targetTotal := Functor.projectiveResolutionBifunctorTotal transported Q Q
abbrev sourceFirstReader := Functor.projectiveBifunctorFirstDerivedReader sourceTensor Q Q 0
abbrev sourceSecondReader := Functor.projectiveBifunctorSecondDerivedReader sourceTensor Q Q 0
abbrev targetFirstReader := Functor.projectiveBifunctorFirstDerivedReader transported Q Q 0
abbrev targetSecondReader := Functor.projectiveBifunctorSecondDerivedReader transported Q Q 0
abbrev nativeTotalTransport := HomologicalComplex₂.firstQuadrantMapTotalIso restriction
  (Functor.projectiveResolutionBifunctorBicomplex sourceTensor Q Q)
abbrev totalHomologyIso :=
  (mapHomologyFunctorIso (c := ComplexShape.down ℕ) 0 restriction).app sourceTotal

/-- Existing computing coordinates put the same original class into the source total model. -/
def sourceTotalInput (x : total.homology 0) : restriction.obj (sourceTotal.homology 0) :=
  (restriction.mapIso sourceFirstReader).inv.hom (restrictedFirstClass x)

/-- The target total class uses native total transport, not the reader equality under test. -/
def targetTotalInput (x : total.homology 0) : targetTotal.homology 0 :=
  (homologyMap nativeTotalTransport.hom 0).hom (totalHomologyIso.inv.hom (sourceTotalInput x))

theorem sourceTotal_first_coordinate (x : total.homology 0) :
    (restriction.map sourceFirstReader.hom).hom (sourceTotalInput x) = restrictedFirstClass x :=
  ConcreteCategory.congr_hom (restriction.mapIso sourceFirstReader).inv_hom_id
    (restrictedFirstClass x)

theorem sourceTotal_second_coordinate (x : total.homology 0) :
    (restriction.map sourceSecondReader.hom).hom (sourceTotalInput x) = restrictedSecondClass x := by
  have h := congrArg restriction.map
    (Functor.projectiveBifunctorLeftDerivedBalanceIso_reader sourceTensor Q Q 0)
  rw [Functor.map_comp] at h
  have hv := ConcreteCategory.congr_hom h (sourceTotalInput x)
  change restrictedBalance.hom.hom
      ((restriction.map sourceFirstReader.hom).hom (sourceTotalInput x)) =
    (restriction.map sourceSecondReader.hom).hom (sourceTotalInput x) at hv
  rw [sourceTotal_first_coordinate] at hv
  exact hv.symm.trans (balanced_original_class x)

/-- The first public total-reader API acts on the same original class and native transport. -/
theorem targetTotal_first_coordinate (x : total.homology 0) :
    targetFirstReader.hom.hom (targetTotalInput x) = firstReader.hom.hom x := by
  have h := ConcreteCategory.congr_hom
    (Functor.projectiveBifunctorFirstDerivedReader_exact_postcomposition
      sourceTensor restriction unitModule unitModule 0) (sourceTotalInput x)
  change firstPost.hom.hom
      ((restriction.map sourceFirstReader.hom).hom (sourceTotalInput x)) =
    targetFirstReader.hom.hom (targetTotalInput x) at h
  rw [sourceTotal_first_coordinate] at h
  exact h.symm.trans
    (ConcreteCategory.congr_hom firstPost.inv_hom_id (firstReader.hom.hom x))

/-- The second public total-reader API preserves the other reader of that same class. -/
theorem targetTotal_second_coordinate (x : total.homology 0) :
    targetSecondReader.hom.hom (targetTotalInput x) = secondReader.hom.hom x := by
  have h := ConcreteCategory.congr_hom
    (Functor.projectiveBifunctorSecondDerivedReader_exact_postcomposition
      sourceTensor restriction unitModule unitModule 0) (sourceTotalInput x)
  change secondPost.hom.hom
      ((restriction.map sourceSecondReader.hom).hom (sourceTotalInput x)) =
    targetSecondReader.hom.hom (targetTotalInput x) at h
  rw [sourceTotal_second_coordinate] at h
  exact h.symm.trans
    (ConcreteCategory.congr_hom secondPost.inv_hom_id (secondReader.hom.hom x))

/-- The actual public total-reader transport has both original numeric values. -/
theorem totalReader_original_values :
    firstReadout.hom (targetFirstReader.hom.hom (targetTotalInput commonClass)) = 1 ∧
      secondReadout.hom (targetSecondReader.hom.hom (targetTotalInput commonClass)) = 1 ∧
      firstReadout.hom (targetFirstReader.hom.hom (targetTotalInput doubledCommonClass)) = 2 ∧
      secondReadout.hom (targetSecondReader.hom.hom (targetTotalInput doubledCommonClass)) = 2 :=
  ⟨(congrArg firstReadout.hom (targetTotal_first_coordinate commonClass)).trans firstClass_read,
    (congrArg secondReadout.hom (targetTotal_second_coordinate commonClass)).trans secondClass_read,
    (congrArg firstReadout.hom (targetTotal_first_coordinate doubledCommonClass)).trans
      firstDoubledClass_read,
    (congrArg secondReadout.hom (targetTotal_second_coordinate doubledCommonClass)).trans
      secondDoubledClass_read⟩

end MathlibExtTest.RawTwoResolutionReaderZModFour
