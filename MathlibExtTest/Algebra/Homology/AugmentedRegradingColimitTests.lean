/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.AugmentedModelTransport
import MathlibExt.Algebra.Homology.ChainComplex.SignedRegradingHomology
import MathlibExt.Algebra.Homology.RootAdjoinedUnderCokernelColimits
import MathlibExt.Algebra.Homology.FiniteSupportConeAugmentation
import MathlibExt.CategoryTheory.Limits.Shapes.BiprodPushoutCorner
import MathlibExt.CategoryTheory.Subobject.FiniteFiltrationSingleGrade
import MathlibExt.CategoryTheory.ExactCategory.KernelOfEpiLift
import MathlibExt.CategoryTheory.Preadditive.SemisimpleExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Field.Rat

/-!
# Nonzero augmented, regraded and fixed-source colimit coordinates

Reduction from ZMod6 to ZMod2 gives a coaugmentation with value 3 ↦ 1.
An integer chain with differential multiplication by two acquires the value
four under signed regrading. Its signed homology comparison commutes with
cycle quotient maps. The same nonzero complex is the fixed source of a
supported identity-pair colimit. Adjoining that source recovers the correct
carrier and cokernel colimits; forgetting it fails to preserve this coproduct.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ChainComplex

namespace MathlibExtTest.AugmentedRegradingColimit

private abbrev C := ModuleCat.{0} ℤ
private abbrev N6 : C := ModuleCat.of ℤ (ZMod 6)
private abbrev N2 : C := ModuleCat.of ℤ (ZMod 2)
private def reduction : N6 ⟶ N2 := ModuleCat.ofHom
  ((ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap)
private def coaugmented : CosimplicialObject.Augmented C where
  left := N6
  right := (CosimplicialObject.const C).obj N2
  hom := (CosimplicialObject.const C).map reduction
private abbrev cochainPresentation :=
  CosimplicialObject.Augmented.cochainCoaugmentationFunctor.obj coaugmented

private lemma coaugmentation_value :
    (cochainPresentation.hom.f 0).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  change reduction.hom (3 : ZMod 6) = (1 : ZMod 2)
  decide

example : (cochainPresentation.hom.f 0).hom (3 : ZMod 6) = (1 : ZMod 2) := coaugmentation_value
example : (cochainPresentation.hom.f 0).hom (3 : ZMod 6) ≠ 0 := by
  intro hz
  exact (by decide : (1 : ZMod 2) ≠ 0) (coaugmentation_value.symm.trans hz)

private def augmented : SimplicialObject.Augmented C where
  left := (SimplicialObject.const C).obj N6
  right := N2
  hom := (SimplicialObject.const C).map reduction
private abbrev normalizedPresentation :=
  SimplicialObject.Augmented.normalizedAugmentationFunctor.obj augmented
private abbrev homologyPresentation :=
  (SimplicialObject.Augmented.homologyAugmentationFunctor 0).obj augmented
private abbrev cohomologyPresentation :=
  (CosimplicialObject.Augmented.cohomologyCoaugmentationFunctor 0).obj coaugmented

private def zeroHomologyCoordinate {c : ComplexShape ℕ} (X : HomologicalComplex C c)
    (hf : (X.sc 0).f = 0) (hg : (X.sc 0).g = 0) : X.homology 0 ≅ X.X 0 :=
  (ShortComplex.HomologyData.ofZeros (X.sc 0) hf hg).left.homologyIso

private lemma zeroHomologyMap {c : ComplexShape ℕ} {X Y : HomologicalComplex C c}
    (f : X ⟶ Y) (hfX : (X.sc 0).f = 0) (hgX : (X.sc 0).g = 0)
    (hfY : (Y.sc 0).f = 0) (hgY : (Y.sc 0).g = 0) :
    (zeroHomologyCoordinate X hfX hgX).inv ≫ HomologicalComplex.homologyMap f 0 ≫
      (zeroHomologyCoordinate Y hfY hgY).hom = f.f 0 := by
  let ψ := (HomologicalComplex.shortComplexFunctor C c 0).map f
  let γ := ShortComplex.HomologyMapData.ofZeros ψ hfX hgX hfY hgY
  change (zeroHomologyCoordinate X hfX hgX).inv ≫ ShortComplex.homologyMap ψ ≫
    (zeroHomologyCoordinate Y hfY hgY).hom = _
  rw [γ.left.homologyMap_eq]
  simpa only [zeroHomologyCoordinate, γ, ShortComplex.HomologyMapData.ofZeros,
    ShortComplex.LeftHomologyMapData.ofZeros, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private abbrev normalizedComplex (M : C) :=
  CategoryTheory.Abelian.DoldKan.N.obj ((SimplicialObject.const C).obj M)
private def normalizedZeroIso (M : C) : (normalizedComplex M).X 0 ≅ M := by
  change (⊤ : Subobject M) ≅ M
  exact asIso (⊤ : Subobject M).arrow

private lemma normalized_d10 (M : C) : (normalizedComplex M).d 1 0 = 0 := by
  simp [normalizedComplex, CategoryTheory.Abelian.DoldKan.N,
    AlgebraicTopology.normalizedMooreComplex, AlgebraicTopology.NormalizedMooreComplex.obj,
    ChainComplex.of_d, AlgebraicTopology.NormalizedMooreComplex.objD,
    AlgebraicTopology.NormalizedMooreComplex.objX]

private lemma normalized_d00 (M : C) : (normalizedComplex M).d 0 0 = 0 :=
  (normalizedComplex M).shape 0 0 (by decide)

private def normalizedHomologyIso (M : C) : (normalizedComplex M).homology 0 ≅ M :=
  zeroHomologyCoordinate (normalizedComplex M) (normalized_d10 M) (normalized_d00 M) ≪≫
    normalizedZeroIso M

private lemma normalized_zero_naturality :
    (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)).f 0 ≫
      (normalizedZeroIso N2).hom = (normalizedZeroIso N6).hom ≫ reduction := by
  change Subobject.factorThru (⊤ : Subobject N2)
      ((⊤ : Subobject N6).arrow ≫ reduction) _ ≫ (⊤ : Subobject N2).arrow = _
  exact Subobject.factorThru_arrow _ _ _

private lemma normalized_augmentation_coordinate :
    (normalizedZeroIso N6).inv ≫ normalizedPresentation.hom.f 0 ≫
      (normalizedZeroIso N2).hom = reduction := by
  rw [SimplicialObject.Augmented.normalizedAugmentationFunctor_obj_hom]
  rw [Category.assoc, normalized_zero_naturality, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

example : ((normalizedZeroIso N6).inv ≫ normalizedPresentation.hom.f 0 ≫
    (normalizedZeroIso N2).hom).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  rw [normalized_augmentation_coordinate]
  decide

private lemma homologyPresentation_hom_eq :
    homologyPresentation.hom = HomologicalComplex.homologyMap
      (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)) 0 := by
  simp [homologyPresentation, SimplicialObject.Augmented.homologyAugmentationFunctor]

private lemma homology_augmentation_coordinate :
    (normalizedHomologyIso N6).inv ≫ homologyPresentation.hom ≫
      (normalizedHomologyIso N2).hom = reduction := by
  have h := zeroHomologyMap
    (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction))
    (normalized_d10 N6) (normalized_d00 N6) (normalized_d10 N2) (normalized_d00 N2)
  rw [homologyPresentation_hom_eq]
  simp only [normalizedHomologyIso, Iso.trans_inv, Iso.trans_hom]
  calc
    _ = (normalizedZeroIso N6).inv ≫
        ((zeroHomologyCoordinate _ _ _).inv ≫
          HomologicalComplex.homologyMap
            (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)) 0 ≫
          (zeroHomologyCoordinate _ _ _).hom) ≫ (normalizedZeroIso N2).hom := by
      simp only [Category.assoc]
    _ = (normalizedZeroIso N6).inv ≫
        (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)).f 0 ≫
        (normalizedZeroIso N2).hom := by rw [h]
    _ = reduction := by
      rw [Category.assoc, normalized_zero_naturality, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]

example : ((normalizedHomologyIso N6).inv ≫ homologyPresentation.hom ≫
    (normalizedHomologyIso N2).hom).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  rw [homology_augmentation_coordinate]
  decide

private abbrev cofaceComplex (M : C) :=
  (AlgebraicTopology.alternatingCofaceMapComplex C).obj ((CosimplicialObject.const C).obj M)
private lemma coface_d00 (M : C) : (cofaceComplex M).d 0 0 = 0 :=
  (cofaceComplex M).shape 0 0 (by decide)
private lemma coface_d01 (M : C) : (cofaceComplex M).d 0 1 = 0 := by
  simp [cofaceComplex, AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
private def cofaceHomologyIso (M : C) : (cofaceComplex M).homology 0 ≅ M :=
  zeroHomologyCoordinate (cofaceComplex M) (coface_d00 M) (coface_d01 M)

private lemma cohomologyPresentation_hom_eq :
    cohomologyPresentation.hom = HomologicalComplex.homologyMap cochainPresentation.hom 0 := by
  simp [cohomologyPresentation, cochainPresentation,
    CosimplicialObject.Augmented.cohomologyCoaugmentationFunctor,
    CosimplicialObject.Augmented.cochainCoaugmentationFunctor]

private lemma cohomology_augmentation_coordinate :
    (cofaceHomologyIso N6).inv ≫ cohomologyPresentation.hom ≫
      (cofaceHomologyIso N2).hom = cochainPresentation.hom.f 0 := by
  rw [cohomologyPresentation_hom_eq]
  exact zeroHomologyMap cochainPresentation.hom
    (coface_d00 N6) (coface_d01 N6) (coface_d00 N2) (coface_d01 N2)

example : ((cofaceHomologyIso N6).inv ≫ cohomologyPresentation.hom ≫
    (cofaceHomologyIso N2).hom).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  rw [cohomology_augmentation_coordinate]
  exact coaugmentation_value

private abbrev twice : N6 ⟶ N6 := (2 : ℤ) • 𝟙 N6
private def K : ChainComplex C ℤ where
  X _ := N6
  d i j := if i = 1 ∧ j = 0 then twice else 0
  shape i j hij := by
    by_cases h : i = 1 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      exact (hij (by decide)).elim
    · simp [h]
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · have h' : ¬ (j = 1 ∧ k = 0) := by
        intro hj
        exact (by decide : (0 : ℤ) ≠ 1) (h.2.symm.trans hj.1)
      simp [h, h']
    · simp [h]

private lemma original_d_value : (K.d 1 0).hom (1 : ZMod 6) = (2 : ZMod 6) := by
  change (if (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 then twice else 0).hom (1 : ZMod 6) = _
  change twice.hom (1 : ZMod 6) = (2 : ZMod 6)
  change (2 : ℤ) • (1 : ZMod 6) = (2 : ZMod 6)
  decide

private lemma regraded_d_value :
    ((signedRegrading K 1).d 0 1).hom (1 : ZMod 6) = (4 : ZMod 6) := by
  change (-(2 : ℤ)) • (1 : ZMod 6) = (4 : ZMod 6)
  decide

example : (K.d 1 0).hom (1 : ZMod 6) = (2 : ZMod 6) ∧
    ((signedRegrading K 1).d 0 1).hom (1 : ZMod 6) = (4 : ZMod 6) :=
  ⟨original_d_value, regraded_d_value⟩

example :
    ((signedRegradingShortComplexIso K 1 0).hom.τ₃).hom (1 : ZMod 6) = (5 : ZMod 6) := by
  change -(1 : ZMod 6) = (5 : ZMod 6)
  decide

example : (signedRegrading K 1).homologyπ 0 ≫ (signedRegradingHomologyIso K 1 0).hom =
    (signedRegradingCyclesIso K 1 0).hom ≫ K.homologyπ 1 :=
  signedRegradingHomologyIso_hom_quotient K 1 0

private lemma fixed_source_nonzero : ¬ IsZero K := by
  intro hz
  have h := congrArg (fun f : K ⟶ K => (f.f 0).hom (1 : ZMod 6))
    (hz.eq_of_src (𝟙 K) (0 : K ⟶ K))
  change (1 : ZMod 6) = 0 at h
  exact (by decide : (1 : ZMod 6) ≠ 0) h

private abbrev identityUnder := supportedUnderIdentity K
private abbrev D := pair identityUnder identityUnder
private abbrev inclusion := (underCokernelNonnegativeProperty K).ι
private def underCocone : Cocone (D ⋙ inclusion) :=
  inclusion.mapCocone (BinaryCofan.mk (𝟙 identityUnder) (𝟙 identityUnder))
private def underColimit : IsColimit underCocone := by
  letI : CreatesColimit D inclusion := createsColimitFullSubcategoryInclusion D
    (underCokernelNonnegativeProperty_colimit K (D ⋙ inclusion)
      (fun j => (D.obj j).property))
  letI : PreservesColimit D inclusion :=
    preservesColimit_of_createsColimit_and_hasColimit D inclusion
  exact isColimitOfPreserves inclusion (isColimitSupportedUnderIdentityBinaryCofan K)
private def rootCocone : Cocone (rootAdjoinedUnderCokernelDiagram K D) :=
  WithInitial.coconeEquiv.functor.obj underCocone
private def rootColimit : IsColimit rootCocone :=
  (WithInitial.isColimitEquiv (t := underCocone)).symm underColimit

example : IsColimit (rootAdjoinedUnderCokernelCocone K rootColimit) :=
  isColimitRootAdjoinedUnderCokernelCocone K rootColimit

example : IsColimit ((underCokernel K).mapCocone
    (inclusion.mapCocone (rootAdjoinedUnderCokernelCocone K rootColimit))) :=
  isColimitRootAdjoinedUnderCokernelReduction K rootColimit

example : (rootAdjoinedUnderCokernelCocone K rootColimit).pt.obj.hom = 𝟙 K := by
  rw [rootAdjoinedUnderCokernelCocone_hom]
  change (WithInitial.coconeEquiv.functor.obj underCocone).ι.app WithInitial.star = _
  rw [WithInitial.coconeEquiv_functor_obj_ι_app_star]
  rfl

example : ¬ PreservesColimit D (inclusion ⋙ Under.forget K) :=
  bareUnderCokernelCarrier_not_preserves_identityPair K fixed_source_nonzero

section BiproductCorner

private abbrev cornerZ : C := ModuleCat.of ℤ ℤ
private abbrev b : cornerZ ⟶ cornerZ := (2 : ℤ) • 𝟙 cornerZ
private def cornerPushout := IsPushout.biprodInr b cornerZ
private def corner : cornerZ ⊞ cornerZ ⟶ (cornerZ ⊞ cornerZ) ⊞ cornerZ :=
  cornerPushout.biprodInrCorner (biprod.inl : cornerZ ⟶ cornerZ ⊞ cornerZ)
private def cornerRetraction : (cornerZ ⊞ cornerZ) ⊞ cornerZ ⟶ cornerZ ⊞ cornerZ :=
  cornerPushout.biprodInrCornerRetraction (biprod.fst : cornerZ ⊞ cornerZ ⟶ cornerZ)

example : corner ≫ cornerRetraction = 𝟙 (cornerZ ⊞ cornerZ) :=
  cornerPushout.biprodInrCorner_retraction _ _ (by simp)

example : (biprod.inr : cornerZ ⟶ cornerZ ⊞ cornerZ) ≫ corner ≫
    (biprod.snd : (cornerZ ⊞ cornerZ) ⊞ cornerZ ⟶ cornerZ) = 𝟙 cornerZ := by
  rw [cornerPushout.inNew_biprodInrCorner]
  simp

example : biprod.map (𝟙 cornerZ) b ≫ (cornerPushout.biprodInrIso).hom =
    biprod.map (𝟙 cornerZ) b :=
  cornerPushout.inOld_biprodInrIso_hom

end BiproductCorner

section SingleGrade

private abbrev gradeZ : C := ModuleCat.of ℤ ℤ
private def concentratedFiltration (n : ℤ) (p : ℤ) : Subobject gradeZ :=
  if p ≤ n then ⊤ else ⊥

private lemma concentrated_antitone (n : ℤ) : Antitone (concentratedFiltration n) := by
  intro p q hpq
  by_cases hq : q ≤ n
  · have hp : p ≤ n := le_trans hpq hq
    simp [concentratedFiltration, hp, hq]
  · simp [concentratedFiltration, hq]

private lemma other_grades_zero (n p : ℤ) (hp : p ≠ n) :
    IsZero (cokernel (Subobject.ofLE (concentratedFiltration n (p + 1))
      (concentratedFiltration n p) (concentrated_antitone n (by omega)))) := by
  by_cases h : p ≤ n
  · have h' : p + 1 ≤ n := by omega
    simpa [concentratedFiltration, h, h', Subobject.ofLE_refl] using
      (isZero_cokernel_of_epi (𝟙 (⊤ : Subobject gradeZ)))
  · have h' : ¬ p + 1 ≤ n := by omega
    simpa [concentratedFiltration, h, h', Subobject.ofLE_refl] using
      (isZero_cokernel_of_epi (𝟙 (⊥ : Subobject gradeZ)))

private def singleGradeIso (n : ℕ) :
    cokernel (Subobject.ofLE (concentratedFiltration (n : ℤ) ((n : ℤ) + 1))
      (concentratedFiltration (n : ℤ) n) (concentrated_antitone n (by omega))) ≅ gradeZ :=
  Subobject.finiteFiltrationSingleGradeIso (concentratedFiltration n)
    (concentrated_antitone n) n (by simp [concentratedFiltration])
    (by simp [concentratedFiltration]) n (other_grades_zero n)

example :
    cokernel.π (Subobject.ofLE (concentratedFiltration 0 1) (concentratedFiltration 0 0)
      (concentrated_antitone 0 (by omega))) ≫ (singleGradeIso 0).hom =
    (concentratedFiltration 0 0).arrow :=
  Subobject.finiteFiltrationSingleGradeIso_π (concentratedFiltration 0)
    (concentrated_antitone 0) 0 (by simp [concentratedFiltration])
    (by simp [concentratedFiltration]) 0 (other_grades_zero 0)

example :
    cokernel.π (Subobject.ofLE (concentratedFiltration 1 2) (concentratedFiltration 1 1)
      (concentrated_antitone 1 (by omega))) ≫ (singleGradeIso 1).hom =
    (concentratedFiltration 1 1).arrow :=
  Subobject.finiteFiltrationSingleGradeIso_π (concentratedFiltration 1)
    (concentrated_antitone 1) 1 (by simp [concentratedFiltration])
    (by simp [concentratedFiltration]) 1 (other_grades_zero 1)

end SingleGrade

section KernelLift

private abbrev kernelZ : C := ModuleCat.of ℤ ℤ
private abbrev idFunctor : C ⥤ C := 𝟭 C
private def idKernelClosure {U V : C} (f : U ⟶ V) [Epi f] :
    idFunctor.essImage U → idFunctor.essImage V → idFunctor.essImage (kernel f) :=
  fun _ _ => ⟨kernel f, ⟨Iso.refl _⟩⟩
private def liftedKernel :=
  idFunctor.kernelLiftOfEpi idKernelClosure (biprod.fst : kernelZ ⊞ kernelZ ⟶ kernelZ)
private def secondKernelLift : kernelZ ⟶ liftedKernel.K :=
  liftedKernel.mappedIsLimit.lift
    (KernelFork.ofι (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) (by simp))

private lemma secondKernelLift_inclusion :
    secondKernelLift ≫ liftedKernel.ι = (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) := by
  exact liftedKernel.mappedIsLimit.fac
    (KernelFork.ofι (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) (by simp)) WalkingParallelPair.zero

example : secondKernelLift ≫ liftedKernel.ι ≫ biprod.snd = 𝟙 kernelZ := by
  rw [secondKernelLift_inclusion]
  simp

example : (liftedKernel.shortComplex.map idFunctor).ShortExact :=
  idFunctor.kernelLiftOfEpi_mappedShortExact idKernelClosure _

end KernelLift

section RationalConeAndExactness

private abbrev QCat := ModuleCat.{0} ℚ
private abbrev Q : QCat := ModuleCat.of ℚ ℚ
local instance : ∀ X : QCat, Projective X := fun X =>
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ X)
private abbrev forgetQ : QCat ⥤ AddCommGrp := forget₂ QCat AddCommGrp

example : PreservesFiniteLimits forgetQ ∧ PreservesFiniteColimits forgetQ :=
  additive_preservesFiniteLimits_and_finiteColimits_of_allProjective forgetQ

private abbrev singleQ : CochainComplex QCat ℤ := (CochainComplex.single QCat 0).obj Q
private abbrev zeroMap : singleQ ⟶ singleQ := 0
private abbrev identityQ : QCat ⥤ QCat := 𝟭 QCat
private abbrev mappedQ := (identityQ.mapHomologicalComplex (.up ℤ)).obj singleQ
private abbrev beta : mappedQ ⟶ mappedQ := 𝟙 mappedQ
private def zeroHomotopy :
    Homotopy ((identityQ.mapHomologicalComplex (.up ℤ)).map zeroMap ≫ beta) 0 := by
  simpa only [Functor.map_zero, zero_comp] using
    Homotopy.refl (0 : mappedQ ⟶ mappedQ)
private def coneAugmentation :=
  CochainComplex.mappingCone.mappedAugmentation zeroMap identityQ beta zeroHomotopy

example : coneAugmentation.f 0 =
    identityQ.map ((CochainComplex.mappingCone.snd zeroMap).v 0 0 (add_zero 0)) := by
  rw [CochainComplex.mappingCone.mappedAugmentation_f]
  simp [zeroHomotopy, beta, Homotopy.refl]

example : (identityQ.mapHomologicalComplex (.up ℤ)).map
    (CochainComplex.mappingCone.inr zeroMap) ≫ coneAugmentation = 𝟙 mappedQ :=
  CochainComplex.mappingCone.mapped_inr_comp_mappedAugmentation
    zeroMap identityQ beta zeroHomotopy

private lemma singleQ_above (j : ℤ) (hj : 0 < j) : IsZero (singleQ.X j) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Q j (by omega)

example : CochainComplex.IsKProjective
    ((identityQ.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.mappingCone zeroMap)) :=
  CochainComplex.mappingCone.mappedCone_isKProjective_of_boundedAbove zeroMap identityQ
    0 0 singleQ_above singleQ_above (fun _ => inferInstance) (fun _ => inferInstance)

end RationalConeAndExactness

end MathlibExtTest.AugmentedRegradingColimit
