/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalFirstPage
public import MathlibExt.Algebra.Homology.PartialTotalHasSpectralSequence
public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoordinates
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeZeroSource
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The actual stage quotient in the first-page coordinate

A spectral interval map from a bottom-to-stage interval to the last
filtration step is induced by the original mapping-cone square. Its
upper component is the actual finite-stage coordinate. The native
mapping-cone quotient then gives the original signed-row quotient.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native map from a zero-source cone to an actual filtration-step cone, followed
by its actual row quotient, is the original stage-to-row map. -/
@[reassoc]
lemma mappingConeZeroSource_to_step_quotient
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (hA : IsZero A)
    (S : ShortComplex (CochainComplex C ℤ)) (a : A ⟶ S.X₁) (b : B ⟶ S.X₂)
    (h : f ≫ b = a ≫ S.f) :
    mappingCone.map f S.f a b h ≫ mappingCone.descShortComplex S =
      mappingConeZeroSourceDesc f hA ≫ b ≫ S.g := by
  apply (cancel_epi (mappingConeZeroSourceIso f hA).inv).1
  change mappingCone.inr f ≫
      (mappingCone.map f S.f a b h ≫ mappingCone.descShortComplex S) =
    mappingCone.inr f ≫ (mappingConeZeroSourceDesc f hA ≫ b ≫ S.g)
  rw [← Category.assoc, mappingCone.map, mappingCone.inr_desc, Category.assoc,
    mappingCone.inr_descShortComplex]
  rw [← Category.assoc, mappingCone_inr_comp_zeroSourceDesc, Category.id_comp]

/-- The same original stage/row square is preserved by native cone homology. -/
@[reassoc]
lemma mappingConeZeroSource_to_step_homology
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (hA : IsZero A)
    (S : ShortComplex (CochainComplex C ℤ)) (a : A ⟶ S.X₁) (b : B ⟶ S.X₂)
    (h : f ≫ b = a ≫ S.f) (n : ℤ) :
    HomologicalComplex.homologyMap (mappingCone.map f S.f a b h) n ≫
        HomologicalComplex.homologyMap (mappingCone.descShortComplex S) n =
      (mappingConeZeroSourceHomologyIso f hA n).hom ≫
        HomologicalComplex.homologyMap b n ≫ HomologicalComplex.homologyMap S.g n := by
  simpa only [HomologicalComplex.homologyMap_comp, mappingConeZeroSourceHomologyIso,
    asIso_hom, Category.assoc] using
    congrArg (fun c => HomologicalComplex.homologyMap c n)
      (mappingConeZeroSource_to_step_quotient f hA S a b h)

end CochainComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The actual interval morphism from the bottom stage to the core's last row interval. -/
def partialTotalStageFirstPageArrow (p q : ℕ) :
    mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (p, q))) ⟶
      mk₁ (homOfLE (core.le₁₂ (p, q))) :=
  homMk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₁ (p, q))) (𝟙 _) (by subsingleton)

/-- The original stage class maps into the actual native first page through its core interval. -/
def partialTotalStageToFirstPage (p q : ℕ) :
    ((B.partialTotalSpectralObject.H (core.deg (p, q))).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (p, q))))) ⟶
        ((B.partialTotalSpectralObject.spectralSequence core).page 1).X (p, q) :=
  (B.partialTotalSpectralObject.H (core.deg (p, q))).map (B.partialTotalStageFirstPageArrow p q) ≫
    (B.partialTotalSpectralObject.spectralSequenceFirstPageXIso core (p, q)
      (core.i₁ (p, q)) (core.i₂ (p, q)) rfl rfl (core.deg (p, q)) rfl).inv

private lemma partialTotalE₁CochainStepIso_app_one_map (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 1 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 1) := by
  apply Iso.ext
  change (𝟙 _ ≫ (ComplexShape.embeddingDownNat.extendFunctor C).map
      ((B.partialTotalE₁StepIso p q).app 1).hom ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- The upper component of the actual successor-page-one coordinate is the original finite-stage coordinate. -/
lemma partialTotalE₁CochainStepIso_upper (m q : ℕ) :
    ((B.partialTotalE₁CochainStepIso (m + 1) q).app 1).hom =
      (B.partialTotalCochainFiltrationStageIso (m + 1)).hom := by
  rw [partialTotalE₁CochainStepIso_app_one_map]
  have h := B.partialTotalE₁StepIso_app_one_heq (m + 1) q
  have h' : (B.partialTotalE₁StepIso (m + 1) q).app 1 = B.partialTotalEIntFiltrationObjIso (m + 1) :=
    eq_of_heq h
  rw [h']
  rfl

private lemma cone_map_mk₁_coordinate_hom (a b : EInt) (h : a ≤ b) :
    (HomotopyCategory.composableArrowsFunctor C).map
        (B.partialTotalCochainFiltration.mapComposableArrowsObjMk₁Iso (homOfLE h)).hom =
      𝟙 (CochainComplex.mappingCone (B.partialTotalCochainFiltration.map (homOfLE h))) := by
  change CochainComplex.mappingCone.map
    (B.partialTotalCochainFiltration.map (homOfLE h))
    (B.partialTotalCochainFiltration.map (homOfLE h)) (𝟙 _) (𝟙 _) _ = _
  exact CochainComplex.mappingCone.map_id _

private lemma cone_map_mk₁_coordinate_inv (a b : EInt) (h : a ≤ b) :
    (HomotopyCategory.composableArrowsFunctor C).map
        (B.partialTotalCochainFiltration.mapComposableArrowsObjMk₁Iso (homOfLE h)).inv =
      𝟙 (CochainComplex.mappingCone (B.partialTotalCochainFiltration.map (homOfLE h))) := by
  change CochainComplex.mappingCone.map
    (B.partialTotalCochainFiltration.map (homOfLE h))
    (B.partialTotalCochainFiltration.map (homOfLE h)) (𝟙 _) (𝟙 _) _ = _
  exact CochainComplex.mappingCone.map_id _

/-- The actual bottom-to-stage core coordinate, retaining both the finite-stage and native extension comparisons. -/
def partialTotalStageCoreHomologyIso (p q : ℕ) :
    ((B.partialTotalSpectralObject.H (core.deg (p, q))).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (p, q))))) ≅
        (B.partialTotal p).homology (p + q) :=
  B.partialTotalSpectralObjectHObjIso (core.deg (p, q)) bot_le ≪≫
    CochainComplex.mappingConeZeroSourceHomologyIso
      (B.partialTotalCochainFiltration.map (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (p, q))))
      B.isZero_partialTotalCochainFiltration_obj_bot (core.deg (p, q)) ≪≫
    HomologicalComplex.homologyMapIso (B.partialTotalCochainFiltrationStageIso p) (core.deg (p, q)) ≪≫
    (B.partialTotal p).extendHomologyIso ComplexShape.embeddingDownNat
      (by change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ); omega)

/-- The actual native first-page coordinate sends the original stage class through the
original signed-row quotient, including its original total degree. -/
@[reassoc]
lemma partialTotalStageToFirstPage_comp_rowIso (m q : ℕ) :
    B.partialTotalStageToFirstPage (m + 1) q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).hom =
      (B.partialTotalStageCoreHomologyIso (m + 1) q).hom ≫
        HomologicalComplex.homologyMap (B.partialTotalRowQuotient (m + 1)) (m + 1 + q) := by
  let p := m + 1
  let d := core.deg (p, q)
  let F := B.partialTotalCochainFiltration
  let Ω := HomotopyCategory.composableArrowsFunctor C
  let S := B.partialTotalStepCochainShortComplex p
  let f := F.map (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (p, q)))
  let α := (F.mapComposableArrows 1).map (B.partialTotalStageFirstPageArrow p q)
  let e₀ := F.mapComposableArrowsObjMk₁Iso (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (p, q)))
  let e₁ := F.mapComposableArrowsObjMk₁Iso (homOfLE (core.le₁₂ (p, q)))
  let β := (B.partialTotalE₁CochainStepIso p q).hom
  let θ := e₀.inv ≫ α ≫ e₁.hom ≫ β
  let a := θ.app 0
  let b := θ.app 1
  have hb : b = (B.partialTotalCochainFiltrationStageIso p).hom := by
    change (𝟙 _ ≫ F.map (𝟙 _) ≫ 𝟙 _ ≫
      ((B.partialTotalE₁CochainStepIso p q).app 1).hom) = _
    simp only [Functor.map_id, Category.id_comp]
    exact B.partialTotalE₁CochainStepIso_upper m q
  have hθ : Ω.map α ≫ Ω.map β = CochainComplex.mappingCone.map f S.f a b
      (naturality' θ 0 1) := by
    have he₀ : Ω.map e₀.inv = 𝟙 (CochainComplex.mappingCone f) :=
      B.cone_map_mk₁_coordinate_inv _ _ bot_le
    have he₁ : Ω.map e₁.hom = 𝟙 (CochainComplex.mappingCone (F.map (homOfLE (core.le₁₂ (p, q))))) :=
      B.cone_map_mk₁_coordinate_hom _ _ (core.le₁₂ (p, q))
    calc
      _ = Ω.map θ := by
        simp only [θ, Functor.map_comp, he₀, he₁, Category.id_comp, Category.assoc]
      _ = _ := rfl
  have hH := B.partialTotalSpectralObjectHObjIso_hom_naturality d bot_le (core.le₁₂ (p, q))
    (B.partialTotalStageFirstPageArrow p q)
  have hCone := CochainComplex.mappingConeZeroSource_to_step_homology f
    B.isZero_partialTotalCochainFiltration_obj_bot S a b (naturality' θ 0 1) d
  have hg : S.g ≫ (B.partialTotalStepCochainX₃Iso p).hom =
      HomologicalComplex.extendMap (B.partialTotalRowQuotient p) ComplexShape.embeddingDownNat :=
    eq_of_heq (B.partialTotalStepCochain_g_comp_X₃Iso_hom_heq p)
  let e := (B.totalRow p).extendHomologyIso ComplexShape.embeddingDownNat
    (by change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ); omega)
  have hExt : HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap (B.partialTotalRowQuotient p) ComplexShape.embeddingDownNat) d ≫
        e.hom =
      ((B.partialTotal p).extendHomologyIso ComplexShape.embeddingDownNat
        (by change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ); omega)).hom ≫
          HomologicalComplex.homologyMap (B.partialTotalRowQuotient p) (p + q) :=
    HomologicalComplex.extendHomologyIso_hom_naturality (B.partialTotalRowQuotient p)
      ComplexShape.embeddingDownNat _
  simp only [partialTotalStageToFirstPage, partialTotalSpectralSequenceFirstPageRowIso,
    partialTotalSpectralObjectHStepIso, partialTotalStepE₁HomologyIso,
    partialTotalStageCoreHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% hH]
  have hθH := congrArg (fun c => HomologicalComplex.homologyMap c d) hθ
  simp only [HomologicalComplex.homologyMap_comp] at hθH
  rw [reassoc_of% hθH, reassoc_of% hCone]
  rw [hb, ← HomologicalComplex.homologyMap_comp_assoc, hg, hExt]
  simp only [Category.assoc]

end HomologicalComplex₂
