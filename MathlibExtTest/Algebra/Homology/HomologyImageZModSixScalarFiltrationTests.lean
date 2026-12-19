/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.HomologyImageAssociatedGraded
import MathlibExt.Algebra.Homology.HomologyImageCoconeCoefficients
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A three-step scalar homology-image filtration over ZMod 6

The native sequential cocone has legs identity, multiplication by two,
and zero. Native single complexes and integer reindexing produce its
homology-image diagram. The first adjacent quotient is nonzero and its
coefficient-two map is zero. The next layer has a nonzero class killed
by three, and coefficient two acts nontrivially on it.

Every quotient reader is constructed from the original projection and
cokernel equations. Reindexing, exact forgetful transport and translation
retain those original projections before the scalar coordinates are read.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace HomologyImageZModSixScalarFiltrationTests

private abbrev R := ZMod 6
private abbrev M := ModuleCat.{0} R
private abbrev N : M := ModuleCat.of R R
private abbrev S := HomologicalComplex.single M (ComplexShape.up ℤ) (0 : ℤ)
private abbrev two : N ⟶ N := (2 : R) • 𝟙 N

private abbrev bonding (n : ℕ) : N ⟶ N :=
  if n = 0 then two else if n = 1 then 0 else 𝟙 N
private abbrev leg (n : ℕ) : N ⟶ N :=
  if n = 0 then 𝟙 N else if n = 1 then two else 0
private abbrev tower : ℕᵒᵖ ⥤ M := Functor.ofOpSequence bonding

private def moduleCocone : Cocone tower where
  pt := N
  ι := NatTrans.ofOpSequence leg (by
    intro n
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    change bonding n ≫ leg n = leg (n + 1) ≫ 𝟙 N
    by_cases h0 : n = 0
    · subst n
      simp [bonding, leg]
    · by_cases h1 : n = 1
      · subst n
        simp [bonding, leg]
      · have hn0 : n + 1 ≠ 0 := by omega
        have hn1 : n + 1 ≠ 1 := by omega
        simp [bonding, leg, h0, h1, hn0, hn1])

private abbrev baseCocone : Cocone (tower ⋙ S) := S.mapCocone moduleCocone
private def clip : ℤᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone Int.toNat from fun _ _ h => by omega).functor.op
private abbrev originalCocone := baseCocone.whisker clip
private abbrev D := clip ⋙ tower ⋙ S
private abbrev I := homologyImageDiagram originalCocone (0 : ℤ)
private abbrev P := homologyImageProjection originalCocone (0 : ℤ)
private abbrev J := homologyImageInclusion originalCocone (0 : ℤ)
private abbrev Q := homologyImageAssociatedGraded originalCocone (0 : ℤ)
private abbrev π (p : ℤ) := homologyImageAssociatedGradedProjection originalCocone (0 : ℤ) p
private abbrev e := singleObjHomologySelfIso (ComplexShape.up ℤ) (0 : ℤ) N

private lemma actualLeg (p : ℤ) :
    originalCocone.ι.app (op p) = S.map (leg p.toNat) := rfl
private lemma leg_zero : leg 0 = 𝟙 N := rfl
private lemma leg_one : leg 1 = two := rfl
private lemma leg_two : leg 2 = 0 := rfl

private def imageEmbedding (p : ℤ) : I.obj (op p) ⟶ N := J.app (op p) ≫ e.hom
private def rawImageProjection (p : ℤ) : N ⟶ I.obj (op p) := e.inv ≫ P.app (op p)
private def rawProjection (p : ℤ) : N ⟶ Q p := rawImageProjection p ≫ π p

private instance imageEmbedding_mono (p : ℤ) : Mono (imageEmbedding p) := by
  change Mono (J.app (op p) ≫ e.hom)
  infer_instance
private instance imageProjection_epi (p : ℤ) : Epi (P.app (op p)) := by
  haveI : Epi P := by
    change Epi (factorThruImage (homologyImageLeg originalCocone (0 : ℤ)))
    infer_instance
  exact (NatTrans.epi_iff_epi_app P).1 (inferInstance) (op p)
private instance rawImageProjection_epi (p : ℤ) : Epi (rawImageProjection p) := by
  change Epi (e.inv ≫ P.app (op p))
  infer_instance
private instance rawProjection_epi (p : ℤ) : Epi (rawProjection p) := by
  change Epi (rawImageProjection p ≫ π p)
  infer_instance

@[reassoc]
private lemma rawImageProjection_embedding (p : ℤ) :
    rawImageProjection p ≫ imageEmbedding p = leg p.toNat := by
  dsimp only [rawImageProjection, imageEmbedding]
  rw [Category.assoc, homologyImageProjection_inclusion_app_assoc, actualLeg,
    singleObjHomologySelfIso_hom_naturality, Iso.inv_hom_id_assoc]

@[reassoc]
private lemma imageEmbedding_step (p : ℤ) :
    I.map (integerAssociatedGradedStep p) ≫ imageEmbedding p = imageEmbedding (p + 1) := by
  dsimp only [imageEmbedding]
  rw [← Category.assoc, homologyImageDiagram_map_inclusion]

private def nativeSubobject (p : ℤ) : Subobject N := Subobject.mk (imageEmbedding p)
private lemma nativeSubobject_image (p : ℤ) :
    nativeSubobject p = Subobject.imageSubobject (leg p.toNat) :=
  Subobject.mk_eq_imageSubobject_of_mono (rawImageProjection p) (imageEmbedding p)
    (rawImageProjection_embedding p)

private def scalarImage : Submodule R R := LinearMap.range two.hom
private abbrev imageModule : M := ModuleCat.of R scalarImage
private def rangeProjection : N ⟶ imageModule := ModuleCat.ofHom two.hom.rangeRestrict
private def rangeInclusion : imageModule ⟶ N := ModuleCat.ofHom scalarImage.subtype
private instance rangeProjection_epi : Epi rangeProjection := by
  apply ConcreteCategory.epi_of_surjective
  rintro ⟨x, hx⟩
  rcases hx with ⟨y, hy⟩
  exact ⟨y, Subtype.ext hy⟩
private instance rangeInclusion_mono : Mono rangeInclusion :=
  ConcreteCategory.mono_of_injective _ Subtype.val_injective
private lemma range_factor : rangeProjection ≫ rangeInclusion = two := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
private lemma nativeSubobject_one_range :
    nativeSubobject 1 = (ModuleCat.subobjectModule N).symm scalarImage := by
  rw [nativeSubobject_image]
  change Subobject.imageSubobject two = Subobject.mk rangeInclusion
  exact (Subobject.mk_eq_imageSubobject_of_mono rangeProjection rangeInclusion range_factor).symm

private lemma originalStep_zero : D.map (integerAssociatedGradedStep 0) = S.map two := by
  calc
    D.map (integerAssociatedGradedStep 0) =
        S.map (tower.map (homOfLE (show (0 : ℕ) ≤ 1 by decide)).op) :=
      congrArg (fun k => S.map (tower.map k)) (Subsingleton.elim _ _)
    _ = S.map two := by
      simpa only [bonding, if_pos rfl] using congrArg S.map
        (Functor.ofOpSequence_map_homOfLE_succ bonding 0)

private lemma projection_step_zero :
    homologyMap (S.map two) (0 : ℤ) ≫ P.app (op 0) =
      P.app (op 1) ≫ I.map (integerAssociatedGradedStep 0) := by
  have h := P.naturality (integerAssociatedGradedStep 0)
  change homologyMap (D.map (integerAssociatedGradedStep 0)) (0 : ℤ) ≫ P.app (op 0) =
    P.app (op 1) ≫ I.map (integerAssociatedGradedStep 0) at h
  simpa only [originalStep_zero] using h

private lemma rawProjection_zero_kills_two : two ≫ rawProjection 0 = 0 := by
  calc
    two ≫ rawProjection 0 = (two ≫ e.inv) ≫ P.app (op 0) ≫ π 0 := by
      simp only [rawProjection, rawImageProjection, Category.assoc]
    _ = (e.inv ≫ homologyMap (S.map two) (0 : ℤ)) ≫ P.app (op 0) ≫ π 0 :=
      congrArg (fun k => k ≫ P.app (op 0) ≫ π 0)
        (singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) (0 : ℤ) two).symm
    _ = e.inv ≫ P.app (op 1) ≫ I.map (integerAssociatedGradedStep 0) ≫ π 0 := by
      simpa only [Category.assoc] using
        congrArg (fun k => e.inv ≫ k ≫ π 0) projection_step_zero
    _ = 0 := by
      rw [homologyImageAssociatedGradedProjection_condition, comp_zero, comp_zero]

private def moduleCoefficient : tower ⟶ tower := NatTrans.ofOpSequence (fun _ => two) (by
  intro n
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  by_cases h0 : n = 0
  · simp [bonding, h0]
  · by_cases h1 : n = 1
    · simp [bonding, h0, h1]
    · simp [bonding, h0, h1])
private abbrev coefficient := Functor.whiskerLeft clip (Functor.whiskerRight moduleCoefficient S)
private lemma leg_coefficient (n : ℕ) : two ≫ leg n = leg n ≫ two := by
  by_cases h0 : n = 0
  · simp [leg, h0]
  · by_cases h1 : n = 1
    · simp [leg, h0, h1]
    · simp [leg, h0, h1]
private lemma coefficient_compatible (j : ℤᵒᵖ) :
    coefficient.app j ≫ originalCocone.ι.app j = originalCocone.ι.app j ≫ S.map two := by
  change S.map two ≫ S.map (leg j.unop.toNat) = S.map (leg j.unop.toNat) ≫ S.map two
  rw [← S.map_comp, ← S.map_comp, leg_coefficient]
private abbrev imageCoefficient := homologyImageMap originalCocone originalCocone coefficient
  (S.map two) coefficient_compatible (0 : ℤ)
private abbrev gradeCoefficient := homologyImageAssociatedGradedMap originalCocone originalCocone
  coefficient (S.map two) coefficient_compatible (0 : ℤ)

private lemma coefficient_projection (p : ℤ) :
    P.app (op p) ≫ imageCoefficient.app (op p) =
      homologyMap (S.map two) (0 : ℤ) ≫ P.app (op p) :=
  homologyImageMap_projection_app originalCocone originalCocone coefficient (S.map two)
    coefficient_compatible (0 : ℤ) (op p)

@[reassoc]
private lemma rawProjection_coefficient (p : ℤ) :
    rawProjection p ≫ gradeCoefficient p = two ≫ rawProjection p := by
  calc
    rawProjection p ≫ gradeCoefficient p =
        e.inv ≫ P.app (op p) ≫ imageCoefficient.app (op p) ≫ π p := by
      simp only [rawProjection, rawImageProjection, Category.assoc,
        homologyImageAssociatedGradedMap_projection]
    _ = e.inv ≫ homologyMap (S.map two) (0 : ℤ) ≫ P.app (op p) ≫ π p := by
      simpa only [Category.assoc] using
        congrArg (fun k => e.inv ≫ k ≫ π p) (coefficient_projection p)
    _ = two ≫ rawProjection p := by
      simpa only [rawProjection, rawImageProjection, Category.assoc] using
        congrArg (fun k => k ≫ P.app (op p) ≫ π p)
          (singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) (0 : ℤ) two)

private lemma gradeCoefficient_zero : gradeCoefficient 0 = 0 := by
  apply (cancel_epi (rawProjection 0)).1
  rw [rawProjection_coefficient, rawProjection_zero_kills_two, comp_zero]

private abbrev reduction : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
private abbrev N2 : M := (ModuleCat.restrictScalars reduction).obj (ModuleCat.of (ZMod 2) (ZMod 2))
private def reduce : N ⟶ N2 := ModuleCat.ofHom
  { toFun := reduction
    map_add' := reduction.map_add
    map_smul' := fun r x => by
      change reduction (r * x) = reduction r * reduction x
      exact reduction.map_mul r x }
private lemma two_reduce_zero : two ≫ reduce = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction ((2 : R) * x) = 0
  rw [map_mul]
  have h : reduction (2 : R) = 0 := by norm_num
  rw [h, zero_mul]

private lemma image_one_reduce_zero : imageEmbedding 1 ≫ reduce = 0 := by
  apply (cancel_epi (rawImageProjection 1)).1
  rw [← Category.assoc, rawImageProjection_embedding, leg_one, two_reduce_zero, comp_zero]
private lemma first_reader_condition :
    I.map (integerAssociatedGradedStep 0) ≫ (imageEmbedding 0 ≫ reduce) = 0 := by
  rw [← Category.assoc, imageEmbedding_step, image_one_reduce_zero]
private def firstReader : Q 0 ⟶ N2 :=
  cokernel.desc (I.map (integerAssociatedGradedStep 0)) (imageEmbedding 0 ≫ reduce)
    first_reader_condition
@[reassoc]
private lemma rawProjection_firstReader : rawProjection 0 ≫ firstReader = reduce := by
  change (rawImageProjection 0 ≫ cokernel.π (I.map (integerAssociatedGradedStep 0))) ≫
    cokernel.desc (I.map (integerAssociatedGradedStep 0)) (imageEmbedding 0 ≫ reduce)
      first_reader_condition = reduce
  rw [Category.assoc, cokernel.π_desc, ← Category.assoc, rawImageProjection_embedding,
    leg_zero, Category.id_comp]

private lemma image_two_zero : imageEmbedding 2 = 0 := by
  apply (cancel_epi (rawImageProjection 2)).1
  rw [rawImageProjection_embedding, leg_two, comp_zero]
private lemma second_reader_condition : I.map (integerAssociatedGradedStep 1) ≫
    imageEmbedding 1 = 0 := by
  rw [imageEmbedding_step, image_two_zero]
private def secondReader : Q 1 ⟶ N :=
  cokernel.desc (I.map (integerAssociatedGradedStep 1)) (imageEmbedding 1) second_reader_condition
@[reassoc]
private lemma rawProjection_secondReader : rawProjection 1 ≫ secondReader = two := by
  change (rawImageProjection 1 ≫ cokernel.π (I.map (integerAssociatedGradedStep 1))) ≫
    cokernel.desc (I.map (integerAssociatedGradedStep 1)) (imageEmbedding 1)
      second_reader_condition = two
  rw [Category.assoc, cokernel.π_desc, rawImageProjection_embedding, leg_one]

private lemma rawImage_three_zero : (3 : R) • 𝟙 N ≫ rawImageProjection 1 = 0 := by
  rw [← Linear.smul_comp]
  apply (cancel_mono (imageEmbedding 1)).1
  rw [Category.assoc, rawImageProjection_embedding, leg_one, zero_comp]
  have h : (3 : R) * 2 = 0 := by decide
  simp only [two, Linear.smul_comp, Category.id_comp, smul_smul, h, zero_smul]
private lemma rawProjection_three_zero : (3 : R) • 𝟙 N ≫ rawProjection 1 = 0 := by
  simpa only [rawProjection, Linear.smul_comp, Category.assoc, zero_comp] using
    congrArg (fun k => k ≫ π 1) rawImage_three_zero
private lemma rawProjection_three_value : rawProjection 1 (3 : R) = 0 := by
  have h := congrArg (fun k : N ⟶ Q 1 => k (1 : R)) rawProjection_three_zero
  rw [← Linear.smul_comp] at h
  change rawProjection 1 ((3 : R) * 1) = 0 at h
  simpa only [mul_one] using h

private def firstClass : Q 0 := rawProjection 0 (1 : R)
private def secondClass : Q 1 := rawProjection 1 (1 : R)
private lemma firstClass_read : firstReader firstClass = 1 := by
  have h := congrArg (fun k : N ⟶ N2 => k (1 : R)) rawProjection_firstReader
  change firstReader firstClass = reduction 1 at h
  simpa only [map_one] using h
private lemma secondClass_read : secondReader secondClass = 2 := by
  calc
    secondReader secondClass = two (1 : R) :=
      congrArg (fun k : N ⟶ N => k (1 : R)) rawProjection_secondReader
    _ = 2 := by norm_num [two]
private lemma secondClass_coefficient_read : secondReader (gradeCoefficient 1 secondClass) = 4 := by
  have h := congrArg (fun k : N ⟶ Q 1 => k (1 : R)) (rawProjection_coefficient 1)
  calc
    secondReader (gradeCoefficient 1 secondClass) =
        secondReader (rawProjection 1 (two (1 : R))) := congrArg secondReader h
    _ = two (two (1 : R)) :=
      congrArg (fun k : N ⟶ N => k (two (1 : R))) rawProjection_secondReader
    _ = 4 := by norm_num [two]

private abbrev U : M ⥤ AddCommGrpCat.{0} := forget₂ M AddCommGrpCat.{0}

private lemma two_not_mono : ¬ Mono two := by
  intro h
  letI := h
  have hinj := ConcreteCategory.injective_of_mono_of_preservesPullback two
  have hx : two (3 : R) = two (0 : R) := by norm_num [two]
  exact (by decide : (3 : R) ≠ 0) (hinj hx)

example : rawImageProjection 1 ≫ (homologyImagePointwiseIso originalCocone (0 : ℤ) (op 1)).hom =
    e.inv ≫ factorThruImage (homologyMap (S.map two) (0 : ℤ)) := by
  simpa only [rawImageProjection, Category.assoc, actualLeg, leg_one] using
    congrArg (fun k => e.inv ≫ k) (homologyImageProjection_pointwise originalCocone (0 : ℤ) (op 1))

example : (homologyImageReindexIso baseCocone clip (0 : ℤ)).hom.app (op 1) ≫
    (homologyImageInclusion baseCocone (0 : ℤ)).app (clip.obj (op 1)) = J.app (op 1) :=
  homologyImageReindexIso_hom_inclusion_app baseCocone clip (0 : ℤ) (op 1)

example : (homologyImageCoefficientIso U originalCocone (0 : ℤ)).hom.app (op 1) ≫
    U.map (J.app (op 1)) =
      (homologyImageInclusion ((U.mapHomologicalComplex (ComplexShape.up ℤ)).mapCocone
        originalCocone) (0 : ℤ)).app (op 1) ≫
        (mapHomologyFunctorIso (0 : ℤ) U).hom.app originalCocone.pt :=
  homologyImageCoefficientIso_hom_inclusion_app U originalCocone (0 : ℤ) (op 1)

example : (rawImageProjection 1 ≫
    integerAssociatedGradedProjection (integerAssociatedGradedTranslationIndex 1 ⋙ I) 0) ≫
    (integerAssociatedGradedTranslationIso I 1).hom 0 = rawProjection 1 := by
  simpa only [rawProjection, Category.assoc, zero_add] using
    congrArg (fun k => rawImageProjection 1 ≫ k)
      (integerAssociatedGradedTranslation_projection I 1 0)

example : nativeSubobject 1 = (ModuleCat.subobjectModule N).symm scalarImage :=
  nativeSubobject_one_range
example : nativeSubobject 0 = Subobject.mk (𝟙 N) := by
  rw [nativeSubobject_image, leg_zero, Subobject.imageSubobject_mono]
example : nativeSubobject 2 = ⊥ := by
  rw [nativeSubobject_image, leg_two, Subobject.imageSubobject_zero]
example : (2 : R) ∈ scalarImage := by
  refine ⟨1, ?_⟩
  norm_num [two]
example : (1 : R) ∉ scalarImage := by
  rintro ⟨x, hx⟩
  fin_cases x <;> norm_num [two] at hx

example : ¬ Mono two := two_not_mono
example : ¬ Mono (S.map two) := by
  intro h
  exact two_not_mono (S.mono_of_mono_map h)
example : gradeCoefficient 0 = 0 := gradeCoefficient_zero
example : firstClass ≠ 0 := by
  intro h
  have hr := firstClass_read
  rw [h, map_zero] at hr
  exact one_ne_zero hr.symm
example : gradeCoefficient 0 firstClass = 0 := by
  simpa using congrArg (fun f : Q 0 ⟶ Q 0 => f firstClass) gradeCoefficient_zero
example : secondClass ≠ 0 := by
  intro h
  have hr := secondClass_read
  rw [h, map_zero] at hr
  exact (by decide : (2 : R) ≠ 0) hr.symm
example : (3 : ℕ) • secondClass = 0 := by
  have h : (rawProjection 1).hom ((3 : ℕ) • (1 : R)) = 0 := by
    simpa only [nsmul_one] using rawProjection_three_value
  simpa only [map_nsmul, secondClass] using h
example : gradeCoefficient 1 secondClass ≠ 0 := by
  intro h
  have hr := secondClass_coefficient_read
  rw [h, map_zero] at hr
  exact (by decide : (4 : R) ≠ 0) hr.symm
example : gradeCoefficient 1 ≠ 0 := by
  intro h
  have hr := secondClass_coefficient_read
  have hz : (0 : R) = 4 := by
    simpa only [h, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] using hr
  exact (by decide : (4 : R) ≠ 0) hz.symm

end HomologyImageZModSixScalarFiltrationTests
