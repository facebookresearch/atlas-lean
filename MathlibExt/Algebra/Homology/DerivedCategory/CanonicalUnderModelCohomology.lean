/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedCoefficientModel
public import MathlibExt.Algebra.Homology.AugmentationHomotopyComparison
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Native augmentation comparisons and canonical model cohomology

Actual strict augmentation comparisons are native under-category maps.
Their composition is the native under-category composition after source
precomposition. An actual quasi-isomorphism and K-injective target identify
two such comparisons in the homotopy quotient. Canonical cohomology readers
retain the actual comparison map, identity, and composite in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC uD vD wG wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C]

local notation "qC" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "LC" => (DerivedCategory.Qh :
  HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C)

/-- The actual source quasi-isomorphism and K-injective target earn a
cochain comparison retaining the augmentation up to its actual homotopy.
The source image complex need not itself be K-injective. -/
theorem canonicalModelComparison_exists
    {K K' I J : CochainComplex C ℤ} (f : K ⟶ K')
    (u : K ⟶ I) (v : K' ⟶ J) [QuasiIso u] [J.IsKInjective] :
    ∃ t : I ⟶ J, Nonempty (Homotopy (u ≫ t) (f ≫ v)) := by
  let e := Localization.isoOfHom LC
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (qC.map u)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  obtain ⟨s, hs⟩ :=
    (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I) J).surjective
      (e.inv ≫ LC.map (qC.map (f ≫ v)))
  obtain ⟨t, rfl⟩ := qC.map_surjective s
  have hL : LC.map (qC.map (u ≫ t)) = LC.map (qC.map (f ≫ v)) := by
    calc
      LC.map (qC.map (u ≫ t)) = e.hom ≫ LC.map (qC.map t) := by
        rw [qC.map_comp, LC.map_comp]
        rfl
      _ = e.hom ≫ (e.inv ≫ LC.map (qC.map (f ≫ v))) :=
        congrArg (fun a ↦ e.hom ≫ a) hs
      _ = LC.map (qC.map (f ≫ v)) := by
        rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  have hq :=
    (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj K) J).injective hL
  exact ⟨t, ⟨HomotopyCategory.homotopyOfEq _ _ hq⟩⟩

/-- Comparisons preserving the same actual augmentation up to homotopy
are homotopic, using only its quasi-isomorphism and the target K-injectivity. -/
theorem canonicalModelComparisons_homotopic_of_augmentation_homotopies
    {K I J : CochainComplex C ℤ} (u : K ⟶ I) (v : K ⟶ J)
    [QuasiIso u] [J.IsKInjective] (t s : I ⟶ J)
    (ht : Homotopy (u ≫ t) v) (hs : Homotopy (u ≫ s) v) :
    Nonempty (Homotopy t s) := by
  let e := Localization.isoOfHom LC
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (qC.map u)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  haveI : IsIso (LC.map (qC.map u)) := by
    change IsIso e.hom
    infer_instance
  have hpre : qC.map u ≫ qC.map t = qC.map u ≫ qC.map s :=
    (qC.map_comp u t).symm.trans
      ((HomotopyCategory.eq_of_homotopy _ _ (ht.trans hs.symm)).trans (qC.map_comp u s))
  have hloc : LC.map (qC.map t) = LC.map (qC.map s) := by
    apply (cancel_epi (LC.map (qC.map u))).1
    simpa only [Functor.map_comp] using congrArg LC.map hpre
  have hq := (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I) J).injective hloc
  exact ⟨HomotopyCategory.homotopyOfEq _ _ hq⟩

/-- Two actual strict model comparisons over the same source map are
homotopic, using the actual source quasi-isomorphism and K-injective target. -/
theorem canonicalModelComparisons_homotopic
    {K I J : CochainComplex C ℤ}
    (u : K ⟶ I) (v : K ⟶ J) [QuasiIso u] [J.IsKInjective]
    (φ ψ : Under.mk u ⟶ Under.mk v) :
    Nonempty (Homotopy φ.right ψ.right) := by
  let e := Localization.isoOfHom LC
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (qC.map u)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  haveI : IsIso (LC.map (qC.map u)) := by
    change IsIso e.hom
    infer_instance
  have hpre : qC.map u ≫ qC.map φ.right = qC.map u ≫ qC.map ψ.right :=
    (qC.map_comp u φ.right).symm.trans
      ((congrArg qC.map (φ.w.trans ψ.w.symm)).trans (qC.map_comp u ψ.right))
  have hloc : LC.map (qC.map φ.right) = LC.map (qC.map ψ.right) := by
    apply (cancel_epi (LC.map (qC.map u))).1
    simpa only [Functor.map_comp] using congrArg LC.map hpre
  have hq : qC.map φ.right = qC.map ψ.right :=
    (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I) J).injective hloc
  apply (HomologicalComplex.under_quotient_comparison_eq_iff_homotopy φ ψ).1
  apply (Under.forget (qC.obj K)).map_injective
  exact hq

variable [IsGrothendieckAbelian.{wG} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "HD" => DerivedCategory.homologyFunctor D
local notation "LD" => (DerivedCategory.Qh :
  HomotopyCategory D (ComplexShape.up ℤ) ⥤ DerivedCategory D)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ LD)
local notation "Fh" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ LD
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh

/-- An actual augmentation homotopy gives naturality of the same supplied
model comparisons; only source localization inverts the augmentations. -/
theorem canonicalRightDerivedCoefficientModelCohomologyIso_naturality_of_homotopy
    {K K' I J : CochainComplex C ℤ} (f : K ⟶ K') (t : I ⟶ J)
    (u : K ⟶ I) (v : K' ⟶ J) [QuasiIso u] [QuasiIso v]
    [I.IsKInjective] [J.IsKInjective] (h : Homotopy (u ≫ t) (f ≫ v)) (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map t) n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom =
      (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom ≫
        (HD n).map (RF.map (LC.map (qC.map f))) := by
  let eu := rightDerivedKInjectiveModelIso Fh LC RF ηF u
  let ev := rightDerivedKInjectiveModelIso Fh LC RF ηF v
  let vIso := Localization.isoOfHom LC
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (qC.map v)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  let eV := RF.mapIso vIso
  have hq : qC.map u ≫ qC.map t = qC.map f ≫ qC.map v :=
    (qC.map_comp u t).symm.trans
      ((HomotopyCategory.eq_of_homotopy _ _ h).trans (qC.map_comp f v))
  have hL : LC.map (qC.map u) ≫ LC.map (qC.map t) =
      LC.map (qC.map f) ≫ LC.map (qC.map v) := by
    simpa only [Functor.map_comp] using congrArg LC.map hq
  have hm : Fh.map (qC.map t) ≫ ev.hom = eu.hom ≫ RF.map (LC.map (qC.map f)) := by
    apply (cancel_mono eV.hom).1
    change (Fh.map (qC.map t) ≫ ev.hom) ≫ RF.map (LC.map (qC.map v)) =
      (eu.hom ≫ RF.map (LC.map (qC.map f))) ≫ RF.map (LC.map (qC.map v))
    calc
      _ = Fh.map (qC.map t) ≫ ηF.app (qC.obj J) := by
        rw [Category.assoc, rightDerivedKInjectiveModelIso_localized_unit]
      _ = ηF.app (qC.obj I) ≫ RF.map (LC.map (qC.map t)) := ηF.naturality (qC.map t)
      _ = (eu.hom ≫ RF.map (LC.map (qC.map f))) ≫ RF.map (LC.map (qC.map v)) := by
        rw [Category.assoc, ← RF.map_comp, ← hL, RF.map_comp,
          ← Category.assoc, rightDerivedKInjectiveModelIso_localized_unit]
  let Hn := HD n
  let aI := (canonicalDerivedCoefficientCohomologyFactors F n).inv.app I
  let aJ := (canonicalDerivedCoefficientCohomologyFactors F n).inv.app J
  have hn : HomologicalComplex.homologyMap (Fc.map t) n ≫ aJ =
      aI ≫ Hn.map (Fh.map (qC.map t)) :=
    (canonicalDerivedCoefficientCohomologyFactors F n).inv.naturality t
  have hu : (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom =
      aI ≫ Hn.map eu.hom := rfl
  have hv : (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom =
      aJ ≫ Hn.map ev.hom := rfl
  rw [hu, hv]
  calc
    HomologicalComplex.homologyMap (Fc.map t) n ≫ (aJ ≫ Hn.map ev.hom) =
        (HomologicalComplex.homologyMap (Fc.map t) n ≫ aJ) ≫ Hn.map ev.hom :=
      (Category.assoc _ _ _).symm
    _ = (aI ≫ Hn.map (Fh.map (qC.map t))) ≫ Hn.map ev.hom :=
      congrArg (fun a ↦ a ≫ Hn.map ev.hom) hn
    _ = aI ≫ Hn.map (Fh.map (qC.map t) ≫ ev.hom) := by
      rw [Category.assoc, ← Hn.map_comp]
    _ = aI ≫ Hn.map (eu.hom ≫ RF.map (LC.map (qC.map f))) :=
      congrArg (fun a ↦ aI ≫ Hn.map a) hm
    _ = (aI ≫ Hn.map eu.hom) ≫ Hn.map (RF.map (LC.map (qC.map f))) := by
      rw [Hn.map_comp]
      exact (Category.assoc _ _ _).symm

/-- The literal native cocycle projection followed by the existing
canonical comparison is the supplied-model cohomology reader. -/
def canonicalModelCocycleReader
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] (n : ℤ) :
    (Fc.obj I).cycles n ⟶ (HD n).obj (RF.obj (LC.obj (qC.obj K))) :=
  (Fc.obj I).homologyπ n ≫ (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom

/-- The actual mapped augmentation carries native cocycles to the
canonical universal unit on the original complex. -/
theorem canonicalModelCocycleReader_unit
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] (n : ℤ) :
    HomologicalComplex.cyclesMap (Fc.map u) n ≫ canonicalModelCocycleReader F u n =
      (Fc.obj K).homologyπ n ≫ canonicalDerivedCoefficientCohomologyUnit F K n := by
  dsimp only [canonicalModelCocycleReader]
  calc
    _ = (HomologicalComplex.cyclesMap (Fc.map u) n ≫ (Fc.obj I).homologyπ n) ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom :=
      (Category.assoc _ _ _).symm
    _ = ((Fc.obj K).homologyπ n ≫ HomologicalComplex.homologyMap (Fc.map u) n) ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom :=
      congrArg (fun a ↦ a ≫ (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom)
        (HomologicalComplex.homologyπ_naturality (Fc.map u) n).symm
    _ = (Fc.obj K).homologyπ n ≫ canonicalDerivedCoefficientCohomologyUnit F K n :=
      (Category.assoc _ _ _).trans
        (congrArg (fun a ↦ (Fc.obj K).homologyπ n ≫ a)
          (canonicalRightDerivedCoefficientModelCohomologyIso_unit F u n))

/-- The actual native cycle map reads the derived source map on the
same supplied models, using its actual augmentation homotopy. -/
theorem canonicalModelCocycleReader_naturality
    {K K' I J : CochainComplex C ℤ} (f : K ⟶ K') (t : I ⟶ J)
    (u : K ⟶ I) (v : K' ⟶ J) [QuasiIso u] [QuasiIso v]
    [I.IsKInjective] [J.IsKInjective] (h : Homotopy (u ≫ t) (f ≫ v)) (n : ℤ) :
    HomologicalComplex.cyclesMap (Fc.map t) n ≫ canonicalModelCocycleReader F v n =
      canonicalModelCocycleReader F u n ≫ (HD n).map (RF.map (LC.map (qC.map f))) := by
  dsimp only [canonicalModelCocycleReader]
  calc
    _ = (HomologicalComplex.cyclesMap (Fc.map t) n ≫ (Fc.obj J).homologyπ n) ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom :=
      (Category.assoc _ _ _).symm
    _ = ((Fc.obj I).homologyπ n ≫ HomologicalComplex.homologyMap (Fc.map t) n) ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom :=
      congrArg (fun a ↦ a ≫ (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom)
        (HomologicalComplex.homologyπ_naturality (Fc.map t) n).symm
    _ = ((Fc.obj I).homologyπ n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom) ≫
        (HD n).map (RF.map (LC.map (qC.map f))) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun a ↦ (Fc.obj I).homologyπ n ≫ a)
          (canonicalRightDerivedCoefficientModelCohomologyIso_naturality_of_homotopy
            F f t u v h n)).trans (Category.assoc _ _ _).symm

/-- The native augmentation comparison reads the actual canonical source
map on cohomology of the same supplied models. -/
theorem canonicalUnderModelCohomology_naturality
    {K K' I J : CochainComplex C ℤ} (f : K ⟶ K')
    (u : K ⟶ I) (v : K' ⟶ J) [QuasiIso u] [QuasiIso v]
    [I.IsKInjective] [J.IsKInjective]
    (φ : Under.mk u ⟶ Under.mk (f ≫ v)) (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map φ.right) n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F v n).hom =
      (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom ≫
        (HD n).map (RF.map (LC.map (qC.map f))) :=
  canonicalRightDerivedCoefficientModelCohomologyIso_naturality F f φ.right u v φ.w n

/-- Identity on the actual augmented model is the identity cohomology
reader before its existing canonical comparison. -/
theorem canonicalUnderModelCohomology_identity
    {K I : CochainComplex C ℤ} (u : K ⟶ I) [QuasiIso u] [I.IsKInjective] (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (𝟙 (Under.mk u)).right) n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom =
      (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom := by
  simp only [Under.id_right, Functor.map_id, HomologicalComplex.homologyMap_id, Category.id_comp]

/-- Native under precomposition and composition retain the actual
cochain composite and the canonical derived composite in every degree. -/
theorem canonicalUnderModelCohomology_composition
    {K K' K'' I J L : CochainComplex C ℤ} (f : K ⟶ K') (g : K' ⟶ K'')
    (u : K ⟶ I) (v : K' ⟶ J) (w : K'' ⟶ L)
    [QuasiIso u] [QuasiIso v] [QuasiIso w]
    [I.IsKInjective] [J.IsKInjective] [L.IsKInjective]
    (φ : Under.mk u ⟶ Under.mk (f ≫ v))
    (ψ : Under.mk v ⟶ Under.mk (g ≫ w)) (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map φ.right) n ≫
        HomologicalComplex.homologyMap (Fc.map ψ.right) n ≫
        (canonicalRightDerivedCoefficientModelCohomologyIso F w n).hom =
      (canonicalRightDerivedCoefficientModelCohomologyIso F u n).hom ≫
        (HD n).map (RF.map (LC.map (qC.map (f ≫ g)))) := by
  let σ := φ ≫ (Under.map f).map ψ
  have hσ : u ≫ σ.right = (f ≫ g) ≫ w :=
    σ.w.trans (Category.assoc f g w).symm
  have hright : σ.right = φ.right ≫ ψ.right := rfl
  have h := canonicalRightDerivedCoefficientModelCohomologyIso_naturality F
    (f ≫ g) σ.right u w hσ n
  simpa only [hright, Functor.map_comp, HomologicalComplex.homologyMap_comp, Category.assoc] using h

/-- Two actual native augmentation comparisons give the same cohomology
reader; this does not assert equality of their ordinary cycle maps. -/
theorem canonicalUnderModelCohomology_choice_independence
    {K K' I J : CochainComplex C ℤ} (f : K ⟶ K')
    (u : K ⟶ I) (v : K' ⟶ J) [QuasiIso u] [J.IsKInjective]
    (φ ψ : Under.mk u ⟶ Under.mk (f ≫ v)) (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map φ.right) n =
      HomologicalComplex.homologyMap (Fc.map ψ.right) n := by
  obtain ⟨h⟩ := canonicalModelComparisons_homotopic u (f ≫ v) φ ψ
  exact (F.mapHomotopy h).homologyMap_eq n

end CategoryTheory.Functor
