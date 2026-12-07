/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalStageRowNaturality
public import MathlibExt.Algebra.Homology.PartialTotalE2Projection

/-!
# The original zero-column stage in native page coordinates

The zero-stage quotient is an isomorphism to the original zero signed
row. Its actual cone comparison identifies the original stage class
with the native first-page class. Native cycles and homology
projections give the same zero-column class on the second page.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

instance partialTotalRowQuotient_zero_isIso : IsIso (B.partialTotalRowQuotient 0) := by
  let S := B.partialTotalZeroShortComplex
  have hS : S.ShortExact := B.partialTotalZeroShortExact
  letI : Mono S.g := hS.exact.mono_g rfl
  letI : Epi S.g := hS.epi_g
  exact isIso_of_mono_of_epi S.g

private lemma zero_step_upper (q : ℕ) :
    ((B.partialTotalE₁CochainStepIso 0 q).app 1).hom =
      (B.partialTotalCochainFiltrationStageIso 0).hom := by
  have hm :
      (B.partialTotalE₁CochainStepIso 0 q).app 1 =
        (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
          ((B.partialTotalE₁StepIso 0 q).app 1) := by
    apply Iso.ext
    change (𝟙 _ ≫ (ComplexShape.embeddingDownNat.extendFunctor C).map
      ((B.partialTotalE₁StepIso 0 q).app 1).hom ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  rw [hm, eq_of_heq (B.partialTotalE₁StepIso_app_one_heq 0 q)]
  rfl

private lemma cone_mk₁_hom (a b : EInt) (h : a ≤ b) :
    (HomotopyCategory.composableArrowsFunctor C).map
        (B.partialTotalCochainFiltration.mapComposableArrowsObjMk₁Iso (homOfLE h)).hom =
      𝟙 (CochainComplex.mappingCone (B.partialTotalCochainFiltration.map (homOfLE h))) := by
  change CochainComplex.mappingCone.map _ _ (𝟙 _) (𝟙 _) _ = _
  exact CochainComplex.mappingCone.map_id _

private lemma cone_mk₁_inv (a b : EInt) (h : a ≤ b) :
    (HomotopyCategory.composableArrowsFunctor C).map
        (B.partialTotalCochainFiltration.mapComposableArrowsObjMk₁Iso (homOfLE h)).inv =
      𝟙 (CochainComplex.mappingCone (B.partialTotalCochainFiltration.map (homOfLE h))) := by
  change CochainComplex.mappingCone.map _ _ (𝟙 _) (𝟙 _) _ = _
  exact CochainComplex.mappingCone.map_id _

/-- The actual zero-stage cone comparison retains the original zero signed-row quotient. -/
@[reassoc]
lemma partialTotalStageToFirstPage_comp_rowIso_zero (q : ℕ) :
    B.partialTotalStageToFirstPage 0 q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso 0 q).hom =
      (B.partialTotalStageCoreHomologyIso 0 q).hom ≫
        HomologicalComplex.homologyMap (B.partialTotalRowQuotient 0) q := by
  let d := core.deg (0, q)
  let F := B.partialTotalCochainFiltration
  let Ω := HomotopyCategory.composableArrowsFunctor C
  let S := B.partialTotalStepCochainShortComplex 0
  let f := F.map (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (0, q)))
  let α := (F.mapComposableArrows 1).map (B.partialTotalStageFirstPageArrow 0 q)
  let e₀ := F.mapComposableArrowsObjMk₁Iso (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (0, q)))
  let e₁ := F.mapComposableArrowsObjMk₁Iso (homOfLE (core.le₁₂ (0, q)))
  let β := (B.partialTotalE₁CochainStepIso 0 q).hom
  let θ := e₀.inv ≫ α ≫ e₁.hom ≫ β
  let a := θ.app 0
  let b := θ.app 1
  have hb : b = (B.partialTotalCochainFiltrationStageIso 0).hom := by
    change (𝟙 _ ≫ F.map (𝟙 _) ≫ 𝟙 _ ≫
      ((B.partialTotalE₁CochainStepIso 0 q).app 1).hom) = _
    simp only [Functor.map_id, Category.id_comp]
    exact B.zero_step_upper q
  have hθ : Ω.map α ≫ Ω.map β =
      CochainComplex.mappingCone.map f S.f a b (naturality' θ 0 1) := by
    have h₀ : Ω.map e₀.inv = 𝟙 (CochainComplex.mappingCone f) :=
      B.cone_mk₁_inv _ _ bot_le
    have h₁ : Ω.map e₁.hom =
        𝟙 (CochainComplex.mappingCone (F.map (homOfLE (core.le₁₂ (0, q))))) :=
      B.cone_mk₁_hom _ _ (core.le₁₂ (0, q))
    calc
      _ = Ω.map θ := by
        simp only [θ, Functor.map_comp, h₀, h₁, Category.id_comp, Category.assoc]
      _ = _ := rfl
  have hH := B.partialTotalSpectralObjectHObjIso_hom_naturality d bot_le (core.le₁₂ (0, q))
    (B.partialTotalStageFirstPageArrow 0 q)
  have hCone := CochainComplex.mappingConeZeroSource_to_step_homology f
    B.isZero_partialTotalCochainFiltration_obj_bot S a b (naturality' θ 0 1) d
  have hg : S.g ≫ (B.partialTotalStepCochainX₃Iso 0).hom =
      HomologicalComplex.extendMap (B.partialTotalRowQuotient 0) ComplexShape.embeddingDownNat :=
    eq_of_heq (B.partialTotalStepCochain_g_comp_X₃Iso_hom_heq 0)
  let e := (B.totalRow 0).extendHomologyIso ComplexShape.embeddingDownNat
    (by change -((q : ℕ) : ℤ) = -(0 : ℤ) - (q : ℤ); omega)
  have hExt : HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap (B.partialTotalRowQuotient 0) ComplexShape.embeddingDownNat) d ≫
        e.hom =
      ((B.partialTotal 0).extendHomologyIso ComplexShape.embeddingDownNat
        (by change -((q : ℕ) : ℤ) = -(0 : ℤ) - (q : ℤ); omega)).hom ≫
          HomologicalComplex.homologyMap (B.partialTotalRowQuotient 0) q :=
    HomologicalComplex.extendHomologyIso_hom_naturality (B.partialTotalRowQuotient 0)
      ComplexShape.embeddingDownNat _
  simp only [partialTotalStageToFirstPage, partialTotalSpectralSequenceFirstPageRowIso,
    partialTotalSpectralObjectHStepIso, partialTotalStepE₁HomologyIso,
    partialTotalStageCoreHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Nat.zero_add]
  rw [reassoc_of% hH]
  have hθH := congrArg (fun c => HomologicalComplex.homologyMap c d) hθ
  simp only [HomologicalComplex.homologyMap_comp] at hθH
  rw [reassoc_of% hθH, reassoc_of% hCone]
  rw [hb, ← HomologicalComplex.homologyMap_comp_assoc, hg, hExt]
  simp only [Category.assoc]

/-- The actual zero-stage cohomology coordinate in the original zero column. -/
def zeroStageRowHomologyIso (q : ℕ) :
    ((B.partialTotalSpectralObject.H (core.deg (0, q))).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ core.i₂ (0, q))))) ≅ (B.X 0).homology q :=
  B.partialTotalStageCoreHomologyIso 0 q ≪≫
    HomologicalComplex.homologyMapIso (asIso (B.partialTotalRowQuotient 0)) q ≪≫
      B.totalRowHomologyIso 0 q

/-- Homology of the actual zero signed-row chain isomorphism is the native row-homology coordinate. -/
lemma homologyMap_totalRowZeroIso (q : ℕ) :
    HomologicalComplex.homologyMap B.totalRowZeroIso.hom q =
      (B.totalRowHomologyIso 0 q).hom := by
  let K := B.signedRow 0
  let e := ComplexShape.embeddingDown'Add 1 0
  let f := B.totalRowZeroIso.hom
  have hX :
      (K.extendXIso e (show e.f q = q by simp [e])).hom ≫
          (B.signedRowIso 0).hom.f q = f.f q := by
    simp only [f, totalRowZeroIso_hom_f, totalRowXIso, signedRowIso_hom_f,
      ComplexShape.ε_zero, one_pow, one_smul, Category.comp_id]
  have hC : HomologicalComplex.cyclesMap f q =
      (K.extendCyclesIso e (show e.f q = q by simp [e])).hom ≫
        HomologicalComplex.cyclesMap (B.signedRowIso 0).hom q := by
    apply (cancel_mono ((B.X 0).iCycles q)).1
    rw [HomologicalComplex.cyclesMap_i, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.extendCyclesIso_hom_iCycles_assoc, hX]
  apply (cancel_epi ((B.totalRow 0).homologyπ q)).1
  rw [HomologicalComplex.homologyπ_naturality, hC]
  simp only [totalRowHomologyIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom,
    Category.assoc]
  rw [HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc,
    HomologicalComplex.homologyπ_naturality]

lemma totalRowZeroIso_homologyMapIso (q : ℕ) :
    HomologicalComplex.homologyMapIso B.totalRowZeroIso q = B.totalRowHomologyIso 0 q := by
  apply Iso.ext
  exact B.homologyMap_totalRowZeroIso q

/-- The original zero-column inclusion, built from the actual zero-stage quotient and actual finite-stage inclusion. -/
def zeroColumnInclusion : B.X 0 ⟶ B.total (.down ℕ) :=
  B.totalRowZeroIso.inv ≫ (asIso (B.partialTotalRowQuotient 0)).inv ≫ B.partialTotalι 0

/-- Every original zero-column vector is included by its actual native total summand. -/
@[simp]
lemma zeroColumnInclusion_f (j : ℕ) :
    B.zeroColumnInclusion.f j = B.ιTotal (.down ℕ) 0 j j (Nat.zero_add j) := by
  have h :
      B.totalRowZeroIso.inv.f j ≫ (asIso (B.partialTotalRowQuotient 0)).inv.f j =
        B.partialTotalComponent 0 ⟨0, by decide⟩ j j (Nat.zero_add j) := by
    apply (cancel_mono ((B.partialTotalRowQuotient 0).f j)).1
    simp only [Category.assoc]
    have hq := HomologicalComplex.congr_hom
      (asIso (B.partialTotalRowQuotient 0)).inv_hom_id j
    simp only [HomologicalComplex.comp_f, asIso_hom, HomologicalComplex.id_f] at hq
    rw [hq, Category.comp_id, B.partialTotalComponent_comp_partialTotalRowQuotient,
      totalRowZeroIso_inv_f]
  simp only [zeroColumnInclusion, HomologicalComplex.comp_f, Category.assoc]
  rw [← Category.assoc, h, B.partialTotalComponent_comp_partialTotalι]

/-- The zero-stage endpoint map is the homology of the original zero-column inclusion. -/
@[reassoc]
lemma zeroStageRowHomologyIso_comp_zeroColumnInclusion :
    (B.zeroStageRowHomologyIso 1).hom ≫
        HomologicalComplex.homologyMap B.zeroColumnInclusion 1 =
      B.partialTotalSpectralObject.stableIntervalStepToAbutment (-1) (0 : EInt) ≫
        (B.partialTotalSpectralAbutmentHomologyIso 1).hom := by
  have hCore : B.partialTotalStageCoreHomologyIso 0 1 =
      B.partialTotalSpectralStepHomologyIso 1 0 := by rfl
  rw [B.partialTotalSpectralStepToAbutment_comp_iso_hom]
  rw [← B.totalRowZeroIso_homologyMapIso 1]
  simp only [zeroStageRowHomologyIso, zeroColumnInclusion, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMapIso_inv, hCore, Category.assoc,
    Iso.hom_inv_id_assoc]

namespace PartialTotalFirstPageChoice

variable (χ : PartialTotalFirstPageChoice B)

private lemma firstPage_horizontal_zero_coefficient (q : ℕ) :
    (χ.restrictionXIso (χ.restrictionIndex 0 q)).inv ≫
        (B.partialTotalFirstPageVerticalHomologyIso q).hom.f 0 =
      (B.partialTotalSpectralSequenceFirstPageRowIso 0 q).hom ≫
        (B.totalRowHomologyIso 0 q).hom := by
  simp only [restrictionXIso, HomologicalComplex.restrictionXIso,
    partialTotalFirstPageVerticalHomologyIso, Iso.trans_hom, HomologicalComplex.comp_f,
    partialTotalFirstPageSignedVerticalHomologyIso_hom_f,
    partialTotalSignedVerticalHomologyIso_hom_f]
  simp only [pow_zero, one_smul, Nat.add_zero, Nat.zero_add,
    eqToIso_refl, Iso.refl_inv, Category.id_comp, Category.comp_id]

private lemma zeroStage_cycles_agree (q : ℕ) :
    χ.stageToFirstPageCycles 0 q =
      (B.zeroStageRowHomologyIso q).hom ≫
        (asIso ((B.verticalHomologyComplex q).iCycles 0)).inv ≫
          (χ.originalCyclesToNativeData 0 q).hom := by
  let D := χ.pageOneHomologyData 0 q
  let r := χ.restrictionXIso (χ.restrictionIndex 0 q)
  let f := (B.partialTotalFirstPageVerticalHomologyIso q).hom.f 0
  letI : Mono D.left.i := mono_of_isLimit_fork D.left.hi
  apply (cancel_mono (D.left.i ≫ r.inv ≫ f)).1
  simp only [Category.assoc]
  rw [χ.stageToFirstPageCycles_comp_i_assoc, χ.originalCyclesToNativeData_i_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [χ.firstPage_horizontal_zero_coefficient,
    B.partialTotalStageToFirstPage_comp_rowIso_zero]
  simp only [zeroStageRowHomologyIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom, Category.assoc]

/-- The original zero-column stage class has exactly its native public second-page homology-quotient coordinate. -/
@[reassoc]
lemma stageToSecondPage_comp_zeroColumn (q : ℕ) :
    χ.stageToSecondPage 0 q ≫
        (B.partialTotalSecondPageVerticalHomologyIso 0 q).hom =
      (B.zeroStageRowHomologyIso q).hom ≫ zeroHomologyProjection (B.verticalHomologyComplex q) := by
  rw [stageToSecondPage, χ.zeroStage_cycles_agree, χ.originalCyclesToNativeData_π]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← iCycles_comp_zeroHomologyProjection]
  simp only [Category.assoc, asIso_inv, IsIso.inv_hom_id_assoc]

end PartialTotalFirstPageChoice

end HomologicalComplex₂
