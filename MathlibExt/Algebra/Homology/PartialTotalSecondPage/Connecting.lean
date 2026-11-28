/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.Internal

/-!
# The first-page differential as a connecting morphism

The differential between adjacent first-page columns agrees with the connecting map of
the successor partial-total short exact sequence. Cone maps and signed-row coordinates
identify it with horizontal row homology in arbitrary abelian categories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

open PartialTotalSecondPageInternal

/-- Fixed vertical degree as a first-page chain shape.

For a natural vertical degree `q`, the map `p ↦ (p, q)` embeds the natural homological chain
shape in the first-page shape `(-1, 0)`. It identifies the horizontal arrows at fixed `q` with
the first-page differential arrows. -/
def partialTotalFirstPageRowEmbedding (q : ℕ) :
    (ComplexShape.down ℕ).Embedding
      (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩) :=
  ComplexShape.Embedding.mk'
    (ComplexShape.down ℕ)
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩)
    (fun p => (p, q))
    (fun _ _ h => by simpa using congrArg Prod.fst h)
    (fun p p' => by
      simp only [ComplexShape.spectralSequenceNat_rel_iff]
      constructor
      · intro h
        change p' + 1 = p at h
        constructor <;> omega
      · rintro ⟨h, _⟩
        change p' + 1 = p
        omega)

/-- Index formula for the first-page row embedding.

The row embedding at vertical degree `q` sends horizontal degree `p` to the bidegree `(p, q)`. -/
@[simp]
theorem partialTotalFirstPageRowEmbedding_f (p q : ℕ) :
    (partialTotalFirstPageRowEmbedding q).f p = (p, q) :=
  rfl

instance (q : ℕ) : (partialTotalFirstPageRowEmbedding q).IsRelIff where
  rel' p p' h := by
    change (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).Rel
      (p, q) (p', q) at h
    change p' + 1 = p
    have hfst : (p : ℤ) + (-1 : ℤ) = p' :=
      ((ComplexShape.spectralSequenceNat_rel_iff
        ⟨(-1 : ℤ), 0⟩ (p, q) (p', q)).mp h).1
    omega

private noncomputable def partialTotalE₁MiddleTransportIso (m q : ℕ) :
    B.partialTotalCochainFiltration.obj ((core).i₂ (m, q)) ≅
      B.partialTotalCochainFiltration.obj ((core).i₁ (m + 1, q)) := by
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  exact eqToIso (congrArg B.partialTotalCochainFiltration.obj hmid)

private noncomputable def partialTotalE₁MiddleTransportRawIso (m q : ℕ) :
    B.partialTotalEIntFiltration.obj ((core).i₂ (m, q)) ≅
      B.partialTotalEIntFiltration.obj ((core).i₁ (m + 1, q)) := by
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  exact eqToIso (congrArg B.partialTotalEIntFiltration.obj hmid)

private theorem partialTotalE₁_middle_iso_raw (m q : ℕ) :
    let e₀ := B.partialTotalE₁StepIso m q
    let e₁ := B.partialTotalE₁StepIso (m + 1) q
    let t := B.partialTotalE₁MiddleTransportRawIso m q
    let eA :
        (B.partialTotalStepShortComplex (m + 1)).X₁ ≅
          (B.partialTotalStepShortComplex m).X₂ :=
      eqToIso (by
        rw [B.partialTotalStepShortComplex_X₁_succ,
          B.partialTotalStepShortComplex_X₂])
    (e₀.app 1).symm ≪≫ t ≪≫ e₁.app 0 = eA.symm := by
  dsimp only
  cases m with
  | zero =>
    let hU : B.partialTotalEIntFiltration.obj ((core).i₂ (0, q)) =
        B.partialTotalEIntFiltration.obj (((0 : ℕ) : ℤ) : EInt) :=
      congrArg B.partialTotalEIntFiltration.obj (by simp)
    let hL : B.partialTotalEIntFiltration.obj ((core).i₁ (0 + 1, q)) =
        B.partialTotalEIntFiltration.obj (((0 : ℕ) : ℤ) : EInt) :=
      congrArg B.partialTotalEIntFiltration.obj (by simp)
    let hM := hU.trans hL.symm
    change
      (eqToIso hU ≪≫ B.partialTotalEIntFiltrationObjIso 0).symm ≪≫
          eqToIso hM ≪≫ (eqToIso hL ≪≫ B.partialTotalEIntFiltrationObjIso 0) =
        Iso.refl (B.partialTotal 0)
    exact partialTotalEqTransportConjugation hU hL hM
      (B.partialTotalEIntFiltrationObjIso 0)
  | succ m =>
    let hU : B.partialTotalEIntFiltration.obj ((core).i₂ (m + 1, q)) =
        B.partialTotalEIntFiltration.obj (((m + 1 : ℕ) : ℤ) : EInt) :=
      congrArg B.partialTotalEIntFiltration.obj (by simp)
    let hL : B.partialTotalEIntFiltration.obj ((core).i₁ (m + 1 + 1, q)) =
        B.partialTotalEIntFiltration.obj (((m + 1 : ℕ) : ℤ) : EInt) :=
      congrArg B.partialTotalEIntFiltration.obj (by simp)
    let hM := hU.trans hL.symm
    change
      (eqToIso hU ≪≫ B.partialTotalEIntFiltrationObjIso (m + 1)).symm ≪≫
          eqToIso hM ≪≫ (eqToIso hL ≪≫ B.partialTotalEIntFiltrationObjIso (m + 1)) =
        Iso.refl (B.partialTotal (m + 1))
    exact partialTotalEqTransportConjugation hU hL hM
      (B.partialTotalEIntFiltrationObjIso (m + 1))

private theorem partialTotalE₁CochainStepIso_app_one (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 1 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 1) := by
  let F : ChainComplex C ℕ ⥤ CochainComplex C ℤ :=
    ComplexShape.embeddingDownNat.extendFunctor C
  apply Iso.ext
  dsimp only [partialTotalE₁CochainStepIso,
    CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso]
  change (𝟙 _ ≫ F.map ((B.partialTotalE₁StepIso p q).app 1).hom ≫ 𝟙 _) =
    F.map ((B.partialTotalE₁StepIso p q).app 1).hom
  simp only [Category.id_comp, Category.comp_id]

private theorem partialTotalE₁CochainStepIso_app_zero (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 0 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 0) := by
  let F : ChainComplex C ℕ ⥤ CochainComplex C ℤ :=
    ComplexShape.embeddingDownNat.extendFunctor C
  apply Iso.ext
  dsimp only [partialTotalE₁CochainStepIso,
    CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso]
  change (𝟙 _ ≫ F.map ((B.partialTotalE₁StepIso p q).app 0).hom ≫ 𝟙 _) =
    F.map ((B.partialTotalE₁StepIso p q).app 0).hom
  simp only [Category.id_comp, Category.comp_id]

private theorem partialTotalE₁MiddleTransportIso_eq_mapIso (m q : ℕ) :
    B.partialTotalE₁MiddleTransportIso m q =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
      (B.partialTotalE₁MiddleTransportRawIso m q) := by
  let F : ChainComplex C ℕ ⥤ CochainComplex C ℤ :=
    ComplexShape.embeddingDownNat.extendFunctor C
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  let hraw : B.partialTotalEIntFiltration.obj ((core).i₂ (m, q)) =
      B.partialTotalEIntFiltration.obj ((core).i₁ (m + 1, q)) :=
    congrArg B.partialTotalEIntFiltration.obj hmid
  dsimp only [partialTotalE₁MiddleTransportIso,
    partialTotalE₁MiddleTransportRawIso]
  change eqToIso (congrArg F.obj hraw) = F.mapIso (eqToIso hraw)
  exact (partialTotalMapEqToIso F hraw).symm

private theorem partialTotalE₁_middle_iso (m q : ℕ) :
    let e₀ := B.partialTotalE₁CochainStepIso m q
    let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
    let t := B.partialTotalE₁MiddleTransportIso m q
    let eA := B.partialTotalAdjacentStepCochainIso m
    (e₀.app 1).symm ≪≫ t ≪≫ e₁.app 0 = eA.symm := by
  let F : ChainComplex C ℕ ⥤ CochainComplex C ℤ :=
    ComplexShape.embeddingDownNat.extendFunctor C
  dsimp only
  rw [B.partialTotalE₁CochainStepIso_app_one m q,
    B.partialTotalE₁MiddleTransportIso_eq_mapIso m q,
    B.partialTotalE₁CochainStepIso_app_zero (m + 1) q]
  dsimp only [partialTotalAdjacentStepCochainIso]
  have hStep :
      (B.partialTotalStepShortComplex (m + 1)).X₁ =
        (B.partialTotalStepShortComplex m).X₂ :=
    (B.partialTotalStepShortComplex_X₁_succ m).trans
      (B.partialTotalStepShortComplex_X₂ m).symm
  change
    (F.mapIso ((B.partialTotalE₁StepIso m q).app 1)).symm ≪≫
        F.mapIso (B.partialTotalE₁MiddleTransportRawIso m q) ≪≫
        F.mapIso ((B.partialTotalE₁StepIso (m + 1) q).app 0) =
      (F.mapIso (eqToIso hStep)).symm
  simpa only [Functor.mapIso_symm, Functor.mapIso_trans] using
    congrArg F.mapIso (B.partialTotalE₁_middle_iso_raw m q)

private theorem partialTotalE₁CoreSuccessorMap_eq (m q : ℕ) :
    B.partialTotalE₁CoreSuccessorMap m q =
      (B.partialTotalE₁MiddleTransportIso m q).hom ≫
        B.partialTotalCochainFiltration.map
          (homOfLE ((core).le₁₂ (m + 1, q))) := by
  let F := B.partialTotalCochainFiltration
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  dsimp only [partialTotalE₁CoreSuccessorMap,
    partialTotalE₁MiddleTransportIso]
  change F.map _ = eqToHom (congrArg F.obj hmid) ≫ F.map _
  rw [← eqToHom_map F hmid, ← F.map_comp]
  apply F.congr_map
  subsingleton

/-- Adjacent first-page map through the partial-total short complex.

For natural `m` and `q`, the adjacent cochain map used for the first-page differential is the
inverse adjacent-step cochain isomorphism followed by the first map of the step short complex
at stage `m + 1`. -/
theorem partialTotalE₁AdjacentCochainMap_eq (m q : ℕ) :
    B.partialTotalE₁AdjacentCochainMap m q =
      (B.partialTotalAdjacentStepCochainIso m).inv ≫
        (B.partialTotalStepCochainShortComplex (m + 1)).f := by
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
  let t : B.partialTotalCochainFiltration.obj ((core).i₂ (m, q)) ≅
      B.partialTotalCochainFiltration.obj ((core).i₁ (m + 1, q)) :=
    B.partialTotalE₁MiddleTransportIso m q
  let eA : (B.partialTotalStepCochainShortComplex (m + 1)).X₁ ≅
      (B.partialTotalStepCochainShortComplex m).X₂ := B.partialTotalAdjacentStepCochainIso m
  have hmidIso := B.partialTotalE₁_middle_iso m q
  have hmid : (e₀.app 1).inv ≫ t.hom ≫ (e₁.app 0).hom = eA.inv := by
    change ((e₀.app 1).symm ≪≫ t ≪≫ e₁.app 0).hom = eA.symm.hom
    exact congrArg Iso.hom hmidIso
  have hcore := B.partialTotalE₁CoreSuccessorMap_eq m q
  dsimp only [partialTotalE₁AdjacentCochainMap]
  rw [hcore]
  calc
    (e₀.app 1).inv ≫
          (t.hom ≫ B.partialTotalCochainFiltration.map
            (homOfLE ((core).le₁₂ (m + 1, q)))) ≫
          (e₁.app 1).hom =
        ((e₀.app 1).inv ≫ t.hom ≫ (e₁.app 0).hom) ≫
          (B.partialTotalStepCochainShortComplex (m + 1)).f := by
            have hnat :
                B.partialTotalCochainFiltration.map
                (homOfLE ((core).le₁₂ (m + 1, q))) ≫
                  (e₁.app 1).hom =
              (e₁.app 0).hom ≫
                (B.partialTotalStepCochainShortComplex (m + 1)).f := by
              exact ComposableArrows.naturality' e₁.hom 0 1
            have hnat' := congrArg
              (fun f => (e₀.app 1).inv ≫ t.hom ≫ f) hnat
            simpa only [Category.assoc] using hnat'
    _ = eA.inv ≫
          (B.partialTotalStepCochainShortComplex (m + 1)).f := by
            rw [hmid]

private theorem mappingCone_shiftMap_eq_shortExact
    (R : ShortComplex (CochainComplex C ℤ))
    (hR : R.ShortExact) (n n' : ℤ) (h : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingCone.triangle R.f).mor₃ n n' (by omega) =
      HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex R) n ≫
        hR.δ n n' h := by
  let e₀ : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
        (CochainComplex.mappingCone R.f) ≅ (CochainComplex.mappingCone R.f).homology n :=
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app
      (CochainComplex.mappingCone R.f)
  let e₁ : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').obj R.X₁ ≅
        R.X₁.homology n' :=
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').app R.X₁
  let δ : (CochainComplex.mappingCone R.f).homology n ⟶ R.X₁.homology n' :=
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (CochainComplex.mappingCone.triangle R.f).mor₃ n n' (by omega)
  let δh : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
        (CochainComplex.mappingCone R.f) ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').obj R.X₁ :=
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh R.f) n n' h
  let desc : (CochainComplex.mappingCone R.f).homology n ⟶ R.X₃.homology n :=
    HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex R) n
  let δR : R.X₃.homology n ⟶ R.X₁.homology n' := hR.δ n n' h
  have hq : δh = e₀.hom ≫ δ ≫ e₁.inv :=
    CochainComplex.homologySequenceδ_quotient_mapTriangle_obj
      (CochainComplex.mappingCone.triangle R.f) n n' h
  have hs : δh = e₀.hom ≫ desc ≫ δR ≫ e₁.inv :=
    CochainComplex.mappingCone.homologySequenceδ_triangleh hR n n' h
  change δ = desc ≫ δR
  apply (cancel_epi e₀.hom).1
  apply (cancel_mono e₁.inv).1
  simpa only [Category.assoc] using hq.symm.trans hs

private theorem mappingCone_homologySequenceδ_normalized
    (S : ShortComplex (CochainComplex C ℤ))
    {X : CochainComplex C ℤ} (g : S.X₂ ⟶ X)
    (n n' : ℤ) (h : n + 1 = n') :
    (HomotopyCategory.homologyFunctorFactors
        C (ComplexShape.up ℤ) n).inv.app
          (CochainComplex.mappingCone g) ≫
      (HomotopyCategory.homologyFunctor C
        (ComplexShape.up ℤ) 0).homologySequenceδ
          (CochainComplex.mappingConeCompTriangleh S.f g) n n' h ≫
      (HomotopyCategory.homologyFunctorFactors
        C (ComplexShape.up ℤ) n').hom.app
          (CochainComplex.mappingCone S.f) ≫
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex S) n' =
    (HomologicalComplex.homologyFunctor C
        (ComplexShape.up ℤ) 0).shiftMap
          (CochainComplex.mappingCone.triangle g).mor₃
            n n' (by omega) ≫
      HomologicalComplex.homologyMap S.g n' := by
  let eG : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
        (CochainComplex.mappingCone g) ≅ (CochainComplex.mappingCone g).homology n :=
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app
      (CochainComplex.mappingCone g)
  let eS : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').obj
        (CochainComplex.mappingCone S.f) ≅ (CochainComplex.mappingCone S.f).homology n' :=
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').app
      (CochainComplex.mappingCone S.f)
  let δh : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
        (CochainComplex.mappingCone g) ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').obj
          (CochainComplex.mappingCone S.f) :=
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingConeCompTriangleh S.f g) n n' h
  let δ : (CochainComplex.mappingCone g).homology n ⟶ S.X₂.homology n' :=
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (CochainComplex.mappingCone.triangle g).mor₃ n n' (by omega)
  let desc : (CochainComplex.mappingCone S.f).homology n' ⟶ S.X₃.homology n' :=
    HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) n'
  let hg : S.X₂.homology n' ⟶ S.X₃.homology n' :=
    HomologicalComplex.homologyMap S.g n'
  have h₀ : δh ≫ eS.hom ≫ desc = eG.hom ≫ δ ≫ hg :=
    CochainComplex.mappingCone.homologySequenceδ_mappingConeCompTriangleh_comp_descShortComplex
      S g n n' h
  change eG.inv ≫ δh ≫ eS.hom ≫ desc = δ ≫ hg
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun k => eG.inv ≫ k) h₀

private theorem partialTotalConeSpectralConjugation
    {S₀ S₁ K₀ K₁ K₂ L₀ L₁ L₂ : CochainComplex C ℤ}
    (s : S₀ ⟶ S₁) (f₀ : K₀ ⟶ K₁) (g₀ : K₁ ⟶ K₂)
    (f₁ : L₀ ⟶ L₁) (g₁ : L₁ ⟶ L₂)
    (u : ComposableArrows.mk₁ s ⟶ ComposableArrows.mk₁ g₀)
    (v : ComposableArrows.mk₁ f₀ ⟶ ComposableArrows.mk₁ f₁)
    (w : ComposableArrows.mk₁ s ⟶ ComposableArrows.mk₁ g₁)
    (n n' : ℤ) (hnn' : n + 1 = n')
    (h : let Y :=
          (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
            (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0);
        (Y.H n).map u ≫ Y.δ f₀ g₀ n n' hnn' ≫ (Y.H n').map v =
          (Y.H n).map w ≫ Y.δ f₁ g₁ n n' hnn') :
    HomologicalComplex.homologyMap
        ((HomotopyCategory.composableArrowsFunctor C).map u) n ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
        (CochainComplex.mappingCone g₀) ≫
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        (CochainComplex.mappingConeCompTriangleh f₀ g₀) n n' hnn' ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
        (CochainComplex.mappingCone f₀) ≫
      HomologicalComplex.homologyMap
        ((HomotopyCategory.composableArrowsFunctor C).map v) n' =
    HomologicalComplex.homologyMap
        ((HomotopyCategory.composableArrowsFunctor C).map w) n ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
        (CochainComplex.mappingCone g₁) ≫
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        (CochainComplex.mappingConeCompTriangleh f₁ g₁) n n' hnn' ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
        (CochainComplex.mappingCone f₁) := by
  let Y :=
    (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)
  let G := HomotopyCategory.composableArrowsFunctor C
  let invS := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
    (CochainComplex.mappingCone s)
  let facT := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
    (CochainComplex.mappingCone f₁)
  have hSource : invS ≫ (Y.H n).map u =
      HomologicalComplex.homologyMap (G.map u) n ≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
          (CochainComplex.mappingCone g₀) := by
    rw [partialTotalConeSpectralHMap]
    exact partialTotalHomologyFactors_inv_naturality (G.map u) n
  have hTarget : (Y.H n').map v ≫ facT =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
          (CochainComplex.mappingCone f₀) ≫
        HomologicalComplex.homologyMap (G.map v) n' := by
    rw [partialTotalConeSpectralHMap]
    exact partialTotalHomologyFactors_hom_naturality (G.map v) n'
  have hCone : invS ≫ (Y.H n).map w =
      HomologicalComplex.homologyMap (G.map w) n ≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
          (CochainComplex.mappingCone g₁) := by
    rw [partialTotalConeSpectralHMap]
    exact partialTotalHomologyFactors_inv_naturality (G.map w) n
  have h' := partialTotalPrePostNaturality invS facT hSource hTarget hCone h
  dsimp only [Y] at h'
  change
    HomologicalComplex.homologyMap (G.map u) n ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
        (CochainComplex.mappingCone g₀) ≫
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        (CochainComplex.mappingConeCompTriangleh f₀ g₀) n n' hnn' ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
        (CochainComplex.mappingCone f₀) ≫
      HomologicalComplex.homologyMap (G.map v) n' =
    HomologicalComplex.homologyMap (G.map w) n ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
        (CochainComplex.mappingCone g₁) ≫
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        (CochainComplex.mappingConeCompTriangleh f₁ g₁) n n' hnn' ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
        (CochainComplex.mappingCone f₁) at h'
  exact h'

private theorem partialTotalConePrecompHMap
    {I : Type*} [Category I] (F : I ⥤ CochainComplex C ℤ)
    {i j : I} (f : i ⟶ j) {D : ComposableArrows I 1}
    (φ : ComposableArrows.mk₁ f ⟶ D) (n : ℤ) :
    let Y := (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)
    ((((HomotopyCategory.spectralObjectMappingCone C).precomp F).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)).H n).map φ =
      (Y.H n).map (F.mapComposableArrowsObjMk₁Iso f).inv ≫
        (Y.H n).map ((F.mapComposableArrows 1).map φ) := by
  let Y := (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)
  have hInv : (Y.H n).map (F.mapComposableArrowsObjMk₁Iso f).inv = 𝟙 _ := by
    have hCone :
        (HomotopyCategory.composableArrowsFunctor C).map
            (F.mapComposableArrowsObjMk₁Iso f).inv =
          𝟙 (CochainComplex.mappingCone (F.map f)) := by
      dsimp only [CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
        HomotopyCategory.composableArrowsFunctor]
      convert CochainComplex.mappingCone.map_id (F.map f) using 1 <;> rfl
    rw [partialTotalConeSpectralHMap, hCone]
    exact (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map_id _
  calc
    _ = (Y.H n).map ((F.mapComposableArrows 1).map φ) := rfl
    _ = _ := partialTotalLeftIdentityEq _ _ hInv

namespace PartialTotalSecondPageInternal

/-- The first-page connecting morphism is conjugate to the successor-step cone connecting map. -/
theorem partialTotalE₁_delta_conjugation (m q : ℕ) :
    let T := B.partialTotalStepCochainShortComplex m
    let S := B.partialTotalStepCochainShortComplex (m + 1)
    let g := B.partialTotalE₁AdjacentCochainMap m q
    let n : ℤ := (core).deg (m + 1, q)
    let n' : ℤ := (core).deg (m, q)
    let hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
      change ((m : ℤ) : EInt) =
        ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
      congr 1
      omega
    let γIdx :
        ComposableArrows.mk₁
            (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
              change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
              simp)) ≅
          ComposableArrows.mk₁
            (homOfLE ((core).le₁₂ (m + 1, q))) :=
      ComposableArrows.isoMk₁ (eqToIso hmid) (Iso.refl _)
    let eArrow : ComposableArrows.mk₁ S.f ≅ ComposableArrows.mk₁ g :=
      ComposableArrows.isoMk₁
        (B.partialTotalAdjacentStepCochainIso m) (Iso.refl _) (by
          have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
          change g =
            (B.partialTotalAdjacentStepCochainIso m).inv ≫ S.f at hg
          change S.f ≫ 𝟙 _ =
            (B.partialTotalAdjacentStepCochainIso m).hom ≫ g
          rw [Category.comp_id, hg, Iso.hom_inv_id_assoc])
    let coneMap :=
      (HomotopyCategory.composableArrowsFunctor C).map eArrow.hom
    (B.partialTotalSpectralObjectHStepIso (m + 1) q).inv ≫
        (B.partialTotalSpectralObject.H n).map γIdx.inv ≫
        B.partialTotalSpectralObject.δ
          (homOfLE ((core).le₁₂ (m, q)))
          (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
            change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
            simp)) n n' (by
              dsimp only [n, n',
                CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
              omega) ≫
        (B.partialTotalSpectralObjectHStepIso m q).hom =
      HomologicalComplex.homologyMap coneMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone g) ≫
        (HomotopyCategory.homologyFunctor C
          (ComplexShape.up ℤ) 0).homologySequenceδ
            (CochainComplex.mappingConeCompTriangleh T.f g)
              n n' (by
                dsimp only [n, n',
                  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
                omega) ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone T.f) := by
  dsimp only
  let T : ShortComplex (CochainComplex C ℤ) := B.partialTotalStepCochainShortComplex m
  let S : ShortComplex (CochainComplex C ℤ) :=
    B.partialTotalStepCochainShortComplex (m + 1)
  let g : T.X₂ ⟶ S.X₂ := B.partialTotalE₁AdjacentCochainMap m q
  let n : ℤ := (core).deg (m + 1, q)
  let n' : ℤ := (core).deg (m, q)
  have hnn' : n + 1 = n' := by
    dsimp only [n, n',
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
    omega
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  let γIdx :
      ComposableArrows.mk₁
          (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
            change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
            simp)) ≅
        ComposableArrows.mk₁ (homOfLE ((core).le₁₂ (m + 1, q))) :=
    ComposableArrows.isoMk₁ (eqToIso hmid) (Iso.refl _)
  let D₀ : ComposableArrows (CochainComplex C ℤ) 2 :=
    B.partialTotalE₁AdjacentCoreDiagram m q
  let D₁ : ComposableArrows (CochainComplex C ℤ) 2 :=
    B.partialTotalE₁AdjacentStepDiagram m q
  let d₀₀₁ : B.partialTotalCochainFiltration.obj ((core).i₁ (m, q)) ⟶
      B.partialTotalCochainFiltration.obj ((core).i₂ (m, q)) :=
    D₀.map' 0 1 (by omega) (by omega)
  let d₀₁₂ : B.partialTotalCochainFiltration.obj ((core).i₂ (m, q)) ⟶
      B.partialTotalCochainFiltration.obj ((core).i₂ (m + 1, q)) :=
    D₀.map' 1 2 (by omega) (by omega)
  let d₁₀₁ : T.X₁ ⟶ T.X₂ := D₁.map' 0 1 (by omega) (by omega)
  let d₁₁₂ : T.X₂ ⟶ S.X₂ := D₁.map' 1 2 (by omega) (by omega)
  let E : D₀ ≅ D₁ := B.partialTotalE₁AdjacentDiagramIso m q
  let α : ComposableArrows.mk₁ d₀₀₁ ⟶ ComposableArrows.mk₁ d₁₀₁ :=
    (ComposableArrows.functorArrows (CochainComplex C ℤ) 0 1 2).map E.hom
  let β : ComposableArrows.mk₁ d₀₁₂ ⟶ ComposableArrows.mk₁ d₁₁₂ :=
    (ComposableArrows.functorArrows (CochainComplex C ℤ) 1 2 2).map E.hom
  let Y : CategoryTheory.Abelian.SpectralObject C (CochainComplex C ℤ) :=
    (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
  let t : B.partialTotalCochainFiltration.obj ((core).i₂ (m, q)) ≅
      B.partialTotalCochainFiltration.obj ((core).i₁ (m + 1, q)) :=
    B.partialTotalE₁MiddleTransportIso m q
  let eA : S.X₁ ≅ T.X₂ := B.partialTotalAdjacentStepCochainIso m
  let eArrow : ComposableArrows.mk₁ S.f ≅ ComposableArrows.mk₁ g :=
    ComposableArrows.isoMk₁ eA (Iso.refl _) (by
      have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
      change g = eA.inv ≫ S.f at hg
      change S.f ≫ 𝟙 _ = eA.hom ≫ g
      rw [Category.comp_id, hg, Iso.hom_inv_id_assoc])
  let coneMap : CochainComplex.mappingCone S.f ⟶
      CochainComplex.mappingCone g :=
    (HomotopyCategory.composableArrowsFunctor C).map eArrow.hom
  have hα : α = e₀.hom := by
    apply ComposableArrows.hom_ext₁
    · rfl
    · rfl
  let γ :
      (ComposableArrows.functorArrows
          (CochainComplex C ℤ) 1 2 2).obj D₀ ≅
        ComposableArrows.mk₁
          (B.partialTotalCochainFiltration.map
            (homOfLE ((core).le₁₂ (m + 1, q)))) :=
    ComposableArrows.isoMk₁ t (Iso.refl _) (by
      have hcore := B.partialTotalE₁CoreSuccessorMap_eq m q
      change d₀₁₂ ≫ 𝟙 _ =
        t.hom ≫ B.partialTotalCochainFiltration.map
          (homOfLE ((core).le₁₂ (m + 1, q)))
      rw [Category.comp_id]
      exact hcore)
  let eSource : ComposableArrows.mk₁ d₀₁₂ ≅ ComposableArrows.mk₁ S.f := γ ≪≫ e₁
  let eRight : ComposableArrows.mk₁ d₀₁₂ ≅ ComposableArrows.mk₁ d₁₁₂ :=
    (ComposableArrows.functorArrows (CochainComplex C ℤ) 1 2 2).mapIso E
  have hSourceβ : eSource.symm ≪≫ eRight = eArrow := by
    apply Iso.ext
    apply ComposableArrows.hom_ext₁
    · change ComposableArrows.app' eSource.inv 0 ≫
        ComposableArrows.app' eRight.hom 0 =
          ComposableArrows.app' eArrow.hom 0
      have hs : ComposableArrows.app' eSource.inv 0 =
          (e₁.app 0).inv ≫ t.inv := rfl
      have hr : ComposableArrows.app' eRight.hom 0 =
          (e₀.app 1).hom := by
        dsimp only [eRight, E]
        rfl
      have ha : ComposableArrows.app' eArrow.hom 0 = eA.hom := rfl
      rw [hs, hr, ha]
      have hm := congrArg Iso.inv (B.partialTotalE₁_middle_iso m q)
      dsimp only [e₀, e₁, t, eA] at hm ⊢
      simpa only [Iso.trans_inv, Iso.symm_inv,
        Category.assoc] using hm
    · change ComposableArrows.app' eSource.inv 1 ≫
        ComposableArrows.app' eRight.hom 1 =
          ComposableArrows.app' eArrow.hom 1
      have hs : ComposableArrows.app' eSource.inv 1 =
          (e₁.app 1).inv := by
        dsimp only [eSource, γ, Iso.trans_inv]
        change (e₁.app 1).inv ≫ 𝟙 _ = (e₁.app 1).inv
        simp only [Category.comp_id]
      have hr : ComposableArrows.app' eRight.hom 1 =
          (e₁.app 1).hom := by
        dsimp only [eRight, E]
        rfl
      have ha : ComposableArrows.app' eArrow.hom 1 = 𝟙 _ := rfl
      rw [hs, hr, ha, Iso.inv_hom_id]
  let sourceMap : CochainComplex.mappingCone S.f ⟶
      CochainComplex.mappingCone d₀₁₂ :=
    (HomotopyCategory.composableArrowsFunctor C).map eSource.inv
  let targetMap : CochainComplex.mappingCone d₀₀₁ ⟶
      CochainComplex.mappingCone T.f :=
    (HomotopyCategory.composableArrowsFunctor C).map α
  have hHomotopy :
      (Y.H n).map eSource.inv ≫
          Y.δ d₀₀₁ d₀₁₂ n n' hnn' ≫
          (Y.H n').map α =
        (Y.H n).map eArrow.hom ≫
          Y.δ d₁₀₁ d₁₁₂ n n' hnn' := by
    have hSource : eArrow.hom = eSource.inv ≫ β := by
      have h := congrArg Iso.hom hSourceβ
      change eSource.inv ≫ β = eArrow.hom at h
      exact h.symm
    exact partialTotalSpectralδ_precompose Y d₀₀₁ d₀₁₂ d₁₀₁ d₁₁₂
      α β eSource.inv eArrow.hom hSource n n' (by rfl) hnn'
  let F₀ : HomotopyCategory C (ComplexShape.up ℤ) ⥤ C :=
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  have hSourceMap :
      (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone S.f) ≫
        (Y.H n).map eSource.inv =
      HomologicalComplex.homologyMap sourceMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone d₀₁₂) := by
    rw [partialTotalConeSpectralHMap]
    exact partialTotalHomologyFactors_inv_naturality sourceMap n
  have hHomotopy' := partialTotalConeSpectralConjugation
    S.f d₀₀₁ d₀₁₂ T.f g eSource.inv α eArrow.hom n n' hnn' hHomotopy
  let F : EInt ⥤ CochainComplex C ℤ := B.partialTotalCochainFiltration
  let fIdx : (core).i₁ (m, q) ⟶ (core).i₂ (m, q) :=
    homOfLE ((core).le₁₂ (m, q))
  let gIdx : (core).i₂ (m, q) ⟶ (core).i₂ (m + 1, q) :=
    homOfLE (show (core).i₂ (m, q) ≤
      (core).i₂ (m + 1, q) by
    change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
    simp)
  let eF := F.mapComposableArrowsObjMk₁Iso fIdx
  let eG := F.mapComposableArrowsObjMk₁Iso gIdx
  have hdF : F.map fIdx = d₀₀₁ := by
    dsimp only [F, fIdx, d₀₀₁, D₀,
      partialTotalE₁AdjacentCoreDiagram]
    convert rfl using 1
    subsingleton
  have hdG : F.map gIdx = d₀₁₂ := by
    dsimp only [F, gIdx, d₀₁₂, D₀,
      partialTotalE₁AdjacentCoreDiagram]
    convert rfl using 1
    subsingleton
  let iF : ComposableArrows.mk₁ (F.map fIdx) ≅
      ComposableArrows.mk₁ d₀₀₁ :=
    ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _) (by
      change F.map fIdx ≫ 𝟙 _ = 𝟙 _ ≫ d₀₀₁
      simpa only [Category.comp_id, Category.id_comp] using hdF)
  let iG : ComposableArrows.mk₁ (F.map gIdx) ≅
      ComposableArrows.mk₁ d₀₁₂ :=
    ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _) (by
      change F.map gIdx ≫ 𝟙 _ = 𝟙 _ ≫ d₀₁₂
      simpa only [Category.comp_id, Category.id_comp] using hdG)
  have hiFInv : iF.inv = 𝟙 _ := by
    apply ComposableArrows.hom_ext₁ <;> rfl
  have hiGHom : iG.hom = 𝟙 _ := by
    apply ComposableArrows.hom_ext₁ <;> rfl
  let eFCore := eF ≪≫ iF
  let eGCore := eG ≪≫ iG
  let canonicalMap : F.obj ((core).i₁ (m + 1, q)) ⟶
      F.obj ((core).i₂ (m + 1, q)) := F.map (homOfLE ((core).le₁₂ (m + 1, q)))
  let eC := F.mapComposableArrowsObjMk₁Iso
    (homOfLE ((core).le₁₂ (m + 1, q)))
  have hSourceArrowF :
      e₁.inv ≫ eC.inv ≫
          (F.mapComposableArrows 1).map γIdx.inv ≫ eG.hom =
        eSource.inv := by
    have ht : F.map (eqToHom hmid.symm) = t.inv := by
      dsimp only [t, partialTotalE₁MiddleTransportIso]
      convert CategoryTheory.eqToHom_map F hmid.symm using 1
      subsingleton
    have he10 : ComposableArrows.app' e₁.inv 0 = (e₁.app 0).inv := rfl
    have he11 : ComposableArrows.app' e₁.inv 1 = (e₁.app 1).inv := rfl
    have heC0 : ComposableArrows.app' eC.inv 0 = 𝟙 _ := rfl
    have heC1 : ComposableArrows.app' eC.inv 1 = 𝟙 _ := rfl
    have hγ0 : ComposableArrows.app'
        ((F.mapComposableArrows 1).map γIdx.inv) 0 =
        F.map (eqToHom hmid.symm) := by
      convert rfl using 1
      subsingleton
    have hγ1 : ComposableArrows.app'
        ((F.mapComposableArrows 1).map γIdx.inv) 1 = 𝟙 _ := by
      change F.map (𝟙 _) = 𝟙 _
      exact F.map_id _
    have heG0 : ComposableArrows.app' eG.hom 0 = 𝟙 _ := rfl
    have heG1 : ComposableArrows.app' eG.hom 1 = 𝟙 _ := rfl
    have hsrc0 : ComposableArrows.app' eSource.inv 0 =
        (e₁.app 0).inv ≫ t.inv := rfl
    have hsrc1 : ComposableArrows.app' eSource.inv 1 =
        (e₁.app 1).inv ≫ 𝟙 _ := rfl
    apply ComposableArrows.hom_ext₁
    · simp only [NatTrans.comp_app, he10, heC0, hγ0, heG0, hsrc0]
      rw [ht]
      cat_disch
    · simp only [NatTrans.comp_app, he11, heC1, hγ1,
        heG1, hsrc1]
      cat_disch
  have hPrecompGamma :
      (B.partialTotalSpectralObject.H n).map γIdx.inv =
        (Y.H n).map eC.inv ≫
          (Y.H n).map ((F.mapComposableArrows 1).map γIdx.inv) :=
    partialTotalConePrecompHMap F (homOfLE ((core).le₁₂ (m + 1, q))) γIdx.inv n
  have hSourceFunctor := congrArg (Y.H n).map hSourceArrowF
  simp only [Functor.map_comp] at hSourceFunctor
  have hTargetArrowF : eF.inv ≫ eF.hom ≫ e₀.hom = α := by
    rw [Iso.inv_hom_id_assoc]
    rw [hα]
  have hTargetArrow :
      iF.inv ≫ eF.inv ≫ eF.hom ≫ e₀.hom = α := by
    rw [hiFInv]
    exact (Category.id_comp (eF.inv ≫ eF.hom ≫ e₀.hom)).trans hTargetArrowF
  let stepInvMap : CochainComplex.mappingCone S.f ⟶
      CochainComplex.mappingCone canonicalMap :=
    (HomotopyCategory.composableArrowsFunctor C).map e₁.inv
  have hStepNatural :
      HomologicalComplex.homologyMap stepInvMap n ≫
          (HomotopyCategory.homologyFunctorFactors C
            (ComplexShape.up ℤ) n).inv.app
              (CochainComplex.mappingCone canonicalMap) =
        (HomotopyCategory.homologyFunctorFactors C
            (ComplexShape.up ℤ) n).inv.app
              (CochainComplex.mappingCone S.f) ≫
          (Y.H n).map e₁.inv := by
    rw [partialTotalConeSpectralHMap]
    exact (partialTotalHomologyFactors_inv_naturality stepInvMap n).symm
  have hSourceCoordinate :
      (B.partialTotalSpectralObjectHStepIso (m + 1) q).inv ≫
          (B.partialTotalSpectralObject.H n).map γIdx.inv ≫
          (Y.H n).map eGCore.hom =
        HomologicalComplex.homologyMap sourceMap n ≫
          (HomotopyCategory.homologyFunctorFactors
            C (ComplexShape.up ℤ) n).inv.app
              (CochainComplex.mappingCone d₀₁₂) := by
    have hStepInvCoordinate :
        (B.partialTotalSpectralObjectHStepIso (m + 1) q).inv =
          HomologicalComplex.homologyMap stepInvMap n ≫
            (HomotopyCategory.homologyFunctorFactors C
              (ComplexShape.up ℤ) n).inv.app
                (CochainComplex.mappingCone canonicalMap) := rfl
    have hCoreG : (Y.H n).map eGCore.hom = (Y.H n).map eG.hom := by
      have hArrow : eGCore.hom = eG.hom := by
        dsimp only [eGCore, Iso.trans_hom]
        erw [hiGHom]
        exact Category.comp_id _
      exact (Y.H n).congr_map hArrow
    exact partialTotalSourceCoordinateEq hStepInvCoordinate hPrecompGamma hCoreG
      hStepNatural hSourceFunctor hSourceMap
  have hConeFHom :
      (HomotopyCategory.composableArrowsFunctor C).map eF.hom =
        𝟙 (CochainComplex.mappingCone (F.map fIdx)) := by
    dsimp only [eF,
      CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
      HomotopyCategory.composableArrowsFunctor]
    convert CochainComplex.mappingCone.map_id (F.map fIdx) using 1 <;> rfl
  let targetBridgeMap : CochainComplex.mappingCone d₀₀₁ ⟶
      CochainComplex.mappingCone (F.map fIdx) :=
    (HomotopyCategory.composableArrowsFunctor C).map
      (eFCore.inv ≫ eF.hom)
  have hTargetBridgeMap_eq :
      targetBridgeMap =
        (HomotopyCategory.composableArrowsFunctor C).map eFCore.inv := by
    dsimp only [targetBridgeMap]
    rw [(HomotopyCategory.composableArrowsFunctor C).map_comp,
      hConeFHom]
    exact Category.comp_id _
  have hTargetBridgeMap :
      (Y.H n').map eFCore.inv =
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) n').map targetBridgeMap := by
    change (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').map
          ((HomotopyCategory.composableArrowsFunctor C).map eFCore.inv) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').map targetBridgeMap
    exact (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').congr_map
        hTargetBridgeMap_eq.symm
  have hTargetNatural :
      (Y.H n').map eFCore.inv ≫
          (HomotopyCategory.homologyFunctorFactors C
            (ComplexShape.up ℤ) n').hom.app
              (CochainComplex.mappingCone (F.map fIdx)) =
        (HomotopyCategory.homologyFunctorFactors C
            (ComplexShape.up ℤ) n').hom.app
              (CochainComplex.mappingCone d₀₀₁) ≫
          HomologicalComplex.homologyMap targetBridgeMap n' := by
    rw [hTargetBridgeMap]
    exact partialTotalHomologyFactors_hom_naturality targetBridgeMap n'
  let stepHomMap : CochainComplex.mappingCone (F.map fIdx) ⟶
      CochainComplex.mappingCone T.f :=
    (HomotopyCategory.composableArrowsFunctor C).map e₀.hom
  have hTargetBridgeComposite :
      targetBridgeMap ≫ stepHomMap = targetMap := by
    dsimp only [targetBridgeMap, targetMap, stepHomMap]
    calc
      _ = (HomotopyCategory.composableArrowsFunctor C).map
          ((eFCore.inv ≫ eF.hom) ≫ e₀.hom) :=
        ((HomotopyCategory.composableArrowsFunctor C).map_comp
          (eFCore.inv ≫ eF.hom) e₀.hom).symm
      _ = _ := (HomotopyCategory.composableArrowsFunctor C).congr_map (by
        simpa only [eFCore, Iso.trans_inv, Category.assoc] using hTargetArrow)
  have hTargetCoordinate :
      (Y.H n').map eFCore.inv ≫
          (B.partialTotalSpectralObjectHStepIso m q).hom =
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone d₀₀₁) ≫
          HomologicalComplex.homologyMap targetMap n' := by
    have hStepHomCoordinate :
        (B.partialTotalSpectralObjectHStepIso m q).hom =
          (HomotopyCategory.homologyFunctorFactors C
            (ComplexShape.up ℤ) n').hom.app
              (CochainComplex.mappingCone (F.map fIdx)) ≫
            HomologicalComplex.homologyMap stepHomMap n' := rfl
    have hComp := HomologicalComplex.homologyMap_comp targetBridgeMap stepHomMap n'
    have hTarget := congrArg
      (fun t : CochainComplex.mappingCone d₀₀₁ ⟶ CochainComplex.mappingCone T.f =>
        HomologicalComplex.homologyMap t n') hTargetBridgeComposite
    exact partialTotalTargetCoordinateEq hStepHomCoordinate hTargetNatural
      (hComp.symm.trans hTarget)
  have hDeltaF :
      B.partialTotalSpectralObject.δ fIdx gIdx n n' hnn' =
        (Y.H n).map eG.hom ≫
          Y.δ (F.map fIdx) (F.map gIdx) n n' hnn' ≫
        (Y.H n').map eF.inv := by
    dsimp only [partialTotalSpectralObject]
    rw [CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor_δ
      (X := B.partialTotalHomotopySpectralObject) F₀ fIdx gIdx n n' hnn']
    dsimp only [partialTotalHomotopySpectralObject,
      CategoryTheory.Triangulated.SpectralObject.triangle,
      CategoryTheory.Triangulated.SpectralObject.precomp,
      CategoryTheory.Triangulated.SpectralObject.δ,
      CategoryTheory.Functor.homologySequenceδ]
    simp only [Pretriangulated.Triangle.mk_mor₃]
    rw [F₀.shiftMap_comp', F₀.shiftMap_comp]
    rfl
  have hδCoreNat := Y.δ_naturality
    (F.map fIdx) (F.map gIdx) d₀₀₁ d₀₁₂
    iF.hom iG.hom n n' (by rfl) hnn'
  have hδCore :
      Y.δ (F.map fIdx) (F.map gIdx) n n' hnn' =
        (Y.H n).map iG.hom ≫
          Y.δ d₀₀₁ d₀₁₂ n n' hnn' ≫
        (Y.H n').map iF.inv := by
    symm
    rw [← Category.assoc, hδCoreNat, Category.assoc,
      ← (Y.H n').map_comp, Iso.hom_inv_id, (Y.H n').map_id,
      Category.comp_id]
  have hDelta :
      B.partialTotalSpectralObject.δ fIdx gIdx n n' hnn' =
        (Y.H n).map eGCore.hom ≫
          Y.δ d₀₀₁ d₀₁₂ n n' hnn' ≫
        (Y.H n').map eFCore.inv := by
    rw [hDeltaF, hδCore]
    dsimp only [eGCore, eFCore, Iso.trans_hom, Iso.trans_inv]
    rw [(Y.H n).map_comp, (Y.H n').map_comp]
    simp only [Category.assoc]
    rfl
  have hRawDelta :
      Y.δ d₀₀₁ d₀₁₂ n n' hnn' =
        F₀.homologySequenceδ
          (CochainComplex.mappingConeCompTriangleh
            d₀₀₁ d₀₁₂)
            n n' hnn' := by
    rfl
  exact partialTotalConjugateCoordinatesEq hDelta hSourceCoordinate hTargetCoordinate
    hRawDelta hHomotopy'


end PartialTotalSecondPageInternal

private theorem partialTotalE₁_mappingConeDifferential_eq_connecting
    (m q : ℕ)
    (hnn' : (core).deg (m + 1, q) + 1 = (core).deg (m, q)) :
    let T := B.partialTotalStepCochainShortComplex m
    let S := B.partialTotalStepCochainShortComplex (m + 1)
    let g := B.partialTotalE₁AdjacentCochainMap m q
    let n : ℤ := (core).deg (m + 1, q)
    let n' : ℤ := (core).deg (m, q)
    let eArrow : ComposableArrows.mk₁ S.f ≅ ComposableArrows.mk₁ g :=
      ComposableArrows.isoMk₁
        (B.partialTotalAdjacentStepCochainIso m) (Iso.refl _) (by
          have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
          change g =
            (B.partialTotalAdjacentStepCochainIso m).inv ≫ S.f at hg
          change S.f ≫ 𝟙 _ =
            (B.partialTotalAdjacentStepCochainIso m).hom ≫ g
          rw [Category.comp_id, hg, Iso.hom_inv_id_assoc])
    let coneMap :=
      (HomotopyCategory.composableArrowsFunctor C).map eArrow.hom
    (B.partialTotalStepE₁HomologyIso (m + 1) q).inv ≫
        HomologicalComplex.homologyMap coneMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone g) ≫
        (HomotopyCategory.homologyFunctor C
          (ComplexShape.up ℤ) 0).homologySequenceδ
            (CochainComplex.mappingConeCompTriangleh T.f g) n n' hnn' ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone T.f) ≫
        (B.partialTotalStepE₁HomologyIso m q).hom =
      B.partialTotalE₁ConnectingDifferential m q := by
  dsimp only
  let T : ShortComplex (CochainComplex C ℤ) := B.partialTotalStepCochainShortComplex m
  let S : ShortComplex (CochainComplex C ℤ) :=
    B.partialTotalStepCochainShortComplex (m + 1)
  let eA : S.X₁ ≅ T.X₂ := B.partialTotalAdjacentStepCochainIso m
  let g : T.X₂ ⟶ S.X₂ := B.partialTotalE₁AdjacentCochainMap m q
  let hS : S.ShortExact :=
    B.partialTotalStepCochainShortExact (m + 1)
  let hT : T.ShortExact := B.partialTotalStepCochainShortExact m
  let R : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk g S.g (by
      dsimp only [g]
      rw [B.partialTotalE₁AdjacentCochainMap_eq m q,
        Category.assoc, S.zero, comp_zero])
  let eS : S ≅ R :=
    ShortComplex.isoMk eA (Iso.refl _) (Iso.refl _)
      (by
        dsimp only [R]
        have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
        change g = eA.inv ≫ S.f at hg
        change eA.hom ≫ g = S.f ≫ 𝟙 _
        rw [hg, Iso.hom_inv_id_assoc, Category.comp_id])
      (by
        dsimp only [R]
        change (𝟙 S.X₂) ≫ S.g = S.g ≫ 𝟙 S.X₃
        simp only [Category.id_comp, Category.comp_id])
  let hR : R.ShortExact := ShortComplex.shortExact_of_iso eS hS
  let eArrow : ComposableArrows.mk₁ S.f ≅ ComposableArrows.mk₁ g :=
    ComposableArrows.isoMk₁
      (B.partialTotalAdjacentStepCochainIso m) (Iso.refl _) (by
        have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
        change g =
          (B.partialTotalAdjacentStepCochainIso m).inv ≫ S.f at hg
        change S.f ≫ 𝟙 _ =
          (B.partialTotalAdjacentStepCochainIso m).hom ≫ g
        rw [Category.comp_id, hg, Iso.hom_inv_id_assoc])
  let coneMap : CochainComplex.mappingCone S.f ⟶
      CochainComplex.mappingCone g :=
    (HomotopyCategory.composableArrowsFunctor C).map eArrow.hom
  let descS : CochainComplex.mappingCone S.f ⟶ S.X₃ :=
    CochainComplex.mappingCone.descShortComplex S
  let descR : CochainComplex.mappingCone R.f ⟶ R.X₃ :=
    CochainComplex.mappingCone.descShortComplex R
  let descT : CochainComplex.mappingCone T.f ⟶ T.X₃ :=
    CochainComplex.mappingCone.descShortComplex T
  let _ : QuasiIso descS :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  let _ : QuasiIso descR :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hR
  let _ : QuasiIso descT :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hT
  let n : ℤ := (core).deg (m + 1, q)
  let n' : ℤ := (core).deg (m, q)
  have hDescChain : coneMap ≫ descR = descS := by
    have h := CochainComplex.mappingCone.descShortComplex_naturality eS.hom
    change coneMap ≫ descR = descS ≫ eS.hom.τ₃ at h
    have hτ₃ : eS.hom.τ₃ = 𝟙 _ := rfl
    rw [hτ₃, Category.comp_id] at h
    exact h
  have hDesc :
      HomologicalComplex.homologyMap coneMap n ≫
          HomologicalComplex.homologyMap descR n =
        HomologicalComplex.homologyMap descS n := by
    rw [← HomologicalComplex.homologyMap_comp, hDescChain]
  have hδShort :
      hS.δ n n' hnn' ≫ HomologicalComplex.homologyMap eA.hom n' =
        hR.δ n n' hnn' := by
    have h := HomologicalComplex.HomologySequence.δ_naturality
      eS.hom hS hR n n' hnn'
    have hτ₁ : eS.hom.τ₁ = eA.hom := rfl
    have hτ₃ : eS.hom.τ₃ = 𝟙 _ := rfl
    rw [hτ₁, hτ₃, HomologicalComplex.homologyMap_id,
      Category.id_comp] at h
    exact h
  let ePlus : (CochainComplex.mappingCone S.f).homology n ≅
      (B.totalRow (m + 1)).homology (m + 1 + q) :=
    B.partialTotalStepE₁HomologyIso (m + 1) q
  let eZero : (CochainComplex.mappingCone T.f).homology n' ≅
      (B.totalRow m).homology (m + q) := B.partialTotalStepE₁HomologyIso m q
  let rPlus : S.X₃.homology n ≅ (B.totalRow (m + 1)).homology (m + 1 + q) :=
    HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso (m + 1)) n ≪≫
      (B.totalRow (m + 1)).extendHomologyIso ComplexShape.embeddingDownNat (by
        change -((m + 1 + q : ℕ) : ℤ) = n
        dsimp only [n, CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
        omega)
  let rZero : T.X₃.homology n' ≅ (B.totalRow m).homology (m + q) :=
    HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso m) n' ≪≫
      (B.totalRow m).extendHomologyIso ComplexShape.embeddingDownNat (by
        change -((m + q : ℕ) : ℤ) = n'
        dsimp only [n', CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
        omega)
  let hm : (CochainComplex.mappingCone S.f).homology n ⟶
      (CochainComplex.mappingCone g).homology n := HomologicalComplex.homologyMap coneMap n
  let dS : (CochainComplex.mappingCone S.f).homology n ⟶ S.X₃.homology n :=
    HomologicalComplex.homologyMap descS n
  let dR : (CochainComplex.mappingCone g).homology n ⟶ S.X₃.homology n :=
    HomologicalComplex.homologyMap descR n
  let dT : (CochainComplex.mappingCone T.f).homology n' ⟶ T.X₃.homology n' :=
    HomologicalComplex.homologyMap descT n'
  let hg : T.X₂.homology n' ⟶ T.X₃.homology n' := HomologicalComplex.homologyMap T.g n'
  let δR : S.X₃.homology n ⟶ T.X₂.homology n' := hR.δ n n' hnn'
  let shiftδ : (CochainComplex.mappingCone g).homology n ⟶ T.X₂.homology n' :=
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (CochainComplex.mappingCone.triangle g).mor₃ n n' (by omega)
  let z : (CochainComplex.mappingCone g).homology n ⟶
      (CochainComplex.mappingCone T.f).homology n' :=
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app
        (CochainComplex.mappingCone g) ≫
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        (CochainComplex.mappingConeCompTriangleh T.f g) n n' hnn' ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
        (CochainComplex.mappingCone T.f)
  have heZero : eZero.hom = dT ≫ rZero.hom := rfl
  have hz : z ≫ dT = shiftδ ≫ hg := by
    dsimp only [z, dT, descT, shiftδ, hg]
    exact partialTotalThreePostEq
      (mappingCone_homologySequenceδ_normalized T g n n' hnn')
  have hshift : shiftδ = dR ≫ δR :=
    mappingCone_shiftMap_eq_shortExact R hR n n' hnn'
  have hdesc : hm ≫ dR = dS := hDesc
  have hePlus : ePlus = asIso dS ≪≫ rPlus := rfl
  have hcancel : ePlus.inv ≫ dS = rPlus.inv := by
    rw [hePlus]
    change (rPlus.inv ≫ (asIso dS).inv) ≫ (asIso dS).hom = rPlus.inv
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hCollapse : ePlus.inv ≫ hm ≫ z ≫ eZero.hom =
      rPlus.inv ≫ δR ≫ hg ≫ rZero.hom :=
    partialTotalConeCoordinateCollapse ePlus.inv hm z eZero.hom dT rZero.hom
      shiftδ hg dR δR dS rPlus.inv heZero hz hshift hdesc hcancel
  have hFinal : rPlus.inv ≫ δR ≫ hg ≫ rZero.hom =
      B.partialTotalE₁ConnectingDifferential m q := by
    have hδR : δR = hS.δ n n' hnn' ≫ HomologicalComplex.homologyMap eA.hom n' :=
      hδShort.symm
    rw [hδR]
    have hδS : hS.δ n n' hnn' =
        (B.partialTotalStepCochainShortExact (m + 1)).δ n n' hnn' := rfl
    rw [hδS]
    have hn : ComplexShape.embeddingDownNat.f (m + 1 + q) = n := by
      dsimp only [n,
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      change -((m + 1 + q : ℕ) : ℤ) =
        -((m + 1 : ℕ) : ℤ) - (q : ℤ)
      omega
    have hn' : ComplexShape.embeddingDownNat.f (m + q) = n' := by
      dsimp only [n',
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      change -((m + q : ℕ) : ℤ) = -(m : ℤ) - (q : ℤ)
      omega
    have hn₀ : n = -((m + 1 + q : ℕ) : ℤ) := by
      dsimp only [n,
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      omega
    have hn₀' : n' = -((m + q : ℕ) : ℤ) := by
      dsimp only [n',
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      omega
    let D := { d : ℤ × ℤ //
      ComplexShape.embeddingDownNat.f (m + 1 + q) = d.1 ∧
        ComplexShape.embeddingDownNat.f (m + q) = d.2 }
    let dCore : D := ⟨(n, n'), hn, hn'⟩
    let dNat : D := ⟨
      (-((m + 1 + q : ℕ) : ℤ), -((m + q : ℕ) : ℤ)), rfl, rfl⟩
    have hRel (d : D) : d.1.1 + 1 = d.1.2 := by
      rw [← d.2.1, ← d.2.2]
      change -((m + 1 + q : ℕ) : ℤ) + 1 =
        -((m + q : ℕ) : ℤ)
      omega
    let wholeAt (d : D) :
        (B.totalRow (m + 1)).homology (m + 1 + q) ⟶
          (B.totalRow m).homology (m + q) :=
      ((B.totalRow (m + 1)).extendHomologyIso
          ComplexShape.embeddingDownNat d.2.1).inv ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalStepCochainX₃Iso (m + 1)) d.1.1).inv ≫
        (B.partialTotalStepCochainShortExact (m + 1)).δ d.1.1 d.1.2 (hRel d) ≫
        (HomologicalComplex.homologyMapIso eA d.1.2).hom ≫
        HomologicalComplex.homologyMap T.g d.1.2 ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalStepCochainX₃Iso m) d.1.2).hom ≫
        ((B.totalRow m).extendHomologyIso
          ComplexShape.embeddingDownNat d.2.2).hom
    have hd : dCore = dNat := by
      apply Subtype.ext
      apply Prod.ext
      · exact hn₀
      · exact hn₀'
    have hleft :
        rPlus.inv ≫
            ((B.partialTotalStepCochainShortExact (m + 1)).δ n n' hnn' ≫
              HomologicalComplex.homologyMap eA.hom n') ≫
            hg ≫ rZero.hom = wholeAt dCore := by
      dsimp only [rPlus, rZero, hg, wholeAt, dCore, D, Iso.trans_inv, Iso.trans_hom,
        HomologicalComplex.homologyMapIso_hom]
      exact partialTotalSevenReassoc _ _ _ _ _ _ _
    have hright : wholeAt dNat = B.partialTotalE₁ConnectingDifferential m q := rfl
    exact hleft.trans ((congrArg wholeAt hd).trans hright)
  exact partialTotalUnfoldMiddleThreeEq (hCollapse.trans hFinal)

namespace PartialTotalSecondPageInternal

/-- The normalized cone differential gives the connecting map at the specified total degrees. -/
theorem partialTotalE₁_mappingConeDifferential_eq_connectingAt
    (m q nPlus nZero : ℕ)
    (hPlus : (m + 1) + q = nPlus)
    (hZero : m + q = nZero)
    (hSProof :
      (B.partialTotalStepCochainShortComplex (m + 1)).ShortExact)
    (hν : -((nPlus : ℕ) : ℤ) + 1 = -((nZero : ℕ) : ℤ))
    (hnn' : (core).deg (m + 1, q) + 1 = (core).deg (m, q)) :
    let T := B.partialTotalStepCochainShortComplex m
    let S := B.partialTotalStepCochainShortComplex (m + 1)
    let g := B.partialTotalE₁AdjacentCochainMap m q
    let n : ℤ := (core).deg (m + 1, q)
    let n' : ℤ := (core).deg (m, q)
    let eArrow : ComposableArrows.mk₁ S.f ≅ ComposableArrows.mk₁ g :=
      ComposableArrows.isoMk₁
        (B.partialTotalAdjacentStepCochainIso m) (Iso.refl _) (by
          have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
          change g =
            (B.partialTotalAdjacentStepCochainIso m).inv ≫ S.f at hg
          change S.f ≫ 𝟙 _ =
            (B.partialTotalAdjacentStepCochainIso m).hom ≫ g
          rw [Category.comp_id, hg, Iso.hom_inv_id_assoc])
    let coneMap :=
      (HomotopyCategory.composableArrowsFunctor C).map eArrow.hom
    let eNat := ComplexShape.embeddingDownNat
    let νPlus : ℤ := -((nPlus : ℕ) : ℤ)
    let νZero : ℤ := -((nZero : ℕ) : ℤ)
    let hS : S.ShortExact := hSProof
    let cAt :
        (B.totalRow (m + 1)).homology nPlus ⟶
          (B.totalRow m).homology nZero :=
      ((B.totalRow (m + 1)).extendHomologyIso eNat rfl).inv ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalStepCochainX₃Iso (m + 1)) νPlus).inv ≫
        hS.δ νPlus νZero hν ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalAdjacentStepCochainIso m) νZero).hom ≫
        HomologicalComplex.homologyMap T.g νZero ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalStepCochainX₃Iso m) νZero).hom ≫
        ((B.totalRow m).extendHomologyIso eNat rfl).hom
    (B.partialTotalStepE₁HomologyIsoAt (m + 1) q nPlus hPlus).inv ≫
        (HomologicalComplex.homologyMap coneMap n ≫
          (HomotopyCategory.homologyFunctorFactors
            C (ComplexShape.up ℤ) n).inv.app
              (CochainComplex.mappingCone g) ≫
          (HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) 0).homologySequenceδ
              (CochainComplex.mappingConeCompTriangleh T.f g) n n' hnn' ≫
          (HomotopyCategory.homologyFunctorFactors
            C (ComplexShape.up ℤ) n').hom.app
              (CochainComplex.mappingCone T.f)) ≫
        (B.partialTotalStepE₁HomologyIsoAt m q nZero hZero).hom =
      cAt := by
  subst nPlus
  subst nZero
  have hIsoPlus :
      B.partialTotalStepE₁HomologyIsoAt
          (m + 1) q ((m + 1) + q) rfl =
        B.partialTotalStepE₁HomologyIso (m + 1) q := by
    rfl
  have hIsoZero :
      B.partialTotalStepE₁HomologyIsoAt m q (m + q) rfl =
        B.partialTotalStepE₁HomologyIso m q := by
    rfl
  rw [hIsoPlus, hIsoZero]
  change _ = B.partialTotalE₁ConnectingDifferential m q
  let T := B.partialTotalStepCochainShortComplex m
  let S := B.partialTotalStepCochainShortComplex (m + 1)
  let g := B.partialTotalE₁AdjacentCochainMap m q
  let n : ℤ := (core).deg (m + 1, q)
  let n' : ℤ := (core).deg (m, q)
  let eArrow : ComposableArrows.mk₁ S.f ≅ ComposableArrows.mk₁ g :=
    ComposableArrows.isoMk₁
      (B.partialTotalAdjacentStepCochainIso m) (Iso.refl _) (by
        have hg := B.partialTotalE₁AdjacentCochainMap_eq m q
        change g =
          (B.partialTotalAdjacentStepCochainIso m).inv ≫ S.f at hg
        change S.f ≫ 𝟙 _ =
          (B.partialTotalAdjacentStepCochainIso m).hom ≫ g
        rw [Category.comp_id, hg, Iso.hom_inv_id_assoc])
  let coneMap :=
    (HomotopyCategory.composableArrowsFunctor C).map eArrow.hom
  let HPlus := B.partialTotalStepE₁Homology (m + 1) q
  let HG := HomologicalComplex.homology
    (CochainComplex.mappingCone g) n
  let QG := ((HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
      (CochainComplex.mappingCone g))
  let QT := ((HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').obj
      (CochainComplex.mappingCone T.f))
  let HZero := B.partialTotalStepE₁Homology m q
  let a := (B.partialTotalStepE₁HomologyIso (m + 1) q).inv
  let b : HPlus ⟶ HG := HomologicalComplex.homologyMap coneMap n
  let c : HG ⟶ QG := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n).inv.app (CochainComplex.mappingCone g)
  let d : QG ⟶ QT := (HomotopyCategory.homologyFunctor C
    (ComplexShape.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingConeCompTriangleh T.f g) n n' hnn'
  let e : QT ⟶ HZero := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n').hom.app (CochainComplex.mappingCone T.f)
  let f := (B.partialTotalStepE₁HomologyIso m q).hom
  have hAssoc : (b ≫ c ≫ d ≫ e) ≫ f =
      b ≫ c ≫ d ≫ e ≫ f := by
    simp only [Category.assoc]
  have h :=
    B.partialTotalE₁_mappingConeDifferential_eq_connecting m q hnn'
  dsimp only at h
  change a ≫ ((b ≫ c ≫ d ≫ e) ≫ f) =
    B.partialTotalE₁ConnectingDifferential m q
  rw [hAssoc]
  change a ≫ (b ≫ c ≫ d ≫ e ≫ f) =
    B.partialTotalE₁ConnectingDifferential m q at h
  exact h


end PartialTotalSecondPageInternal

/-- First-page row differential equals the step connecting morphism.

For natural `m` and `q`, the first-page differential transported from `(m + 1, q)` to `(m, q)`
in total-row homology equals `B.partialTotalE₁ConnectingDifferential m q`. -/
@[reassoc]
theorem partialTotalE₁RowDifferential_eq_connecting (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q =
      B.partialTotalE₁ConnectingDifferential m q := by
  let P₁ : HomologicalComplex C
      (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩) :=
    (B.partialTotalSpectralObject.spectralSequence core).page 1
  let n : ℤ := (core).deg (m + 1, q)
  let n' : ℤ := (core).deg (m, q)
  have hnn' : n + 1 = n' := by
    dsimp only [n, n',
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
    omega
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  let γIdx :
      ComposableArrows.mk₁
          (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
            change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
            simp)) ≅
        ComposableArrows.mk₁
          (homOfLE ((core).le₁₂ (m + 1, q))) :=
    ComposableArrows.isoMk₁ (eqToIso hmid) (Iso.refl _)
  have hpage :=
    B.partialTotalSpectralObject.spectralSequence_first_page_d_eq core
      (m + 1, q) (m, q)
      (coreE₁IncreasingHomologicalNat_rel_succ m q)
      ((core).i₁ (m, q)) ((core).i₂ (m, q))
      ((core).i₂ (m + 1, q)) rfl hmid rfl n n' rfl hnn'
  let ePageSource : P₁.X (m + 1, q) ≅
      (B.partialTotalSpectralObject.H n).obj
        (ComposableArrows.mk₁ (homOfLE ((core).le₁₂ (m + 1, q)))) :=
    B.partialTotalSpectralObject.spectralSequenceFirstPageXIso core
      (m + 1, q) ((core).i₁ (m + 1, q))
      ((core).i₂ (m + 1, q)) rfl rfl n rfl
  let ePageSourceCore :=
    B.partialTotalSpectralObject.spectralSequenceFirstPageXIso core
      (m + 1, q) ((core).i₂ (m, q))
      ((core).i₂ (m + 1, q)) hmid rfl n rfl
  have hPageSource :
      ePageSource.inv ≫ ePageSourceCore.hom =
        (B.partialTotalSpectralObject.H n).map γIdx.inv := by
    have hAux (j : EInt) (hj : j = (core).i₁ (m + 1, q)) :
        let γj :
            ComposableArrows.mk₁
                (homOfLE ((core).le₁₂' (m + 1, q) hj rfl)) ≅
              ComposableArrows.mk₁
                (homOfLE ((core).le₁₂ (m + 1, q))) :=
          ComposableArrows.isoMk₁ (eqToIso hj) (Iso.refl _)
        ePageSource.inv ≫
            (B.partialTotalSpectralObject.spectralSequenceFirstPageXIso core
              (m + 1, q) j ((core).i₂ (m + 1, q)) hj rfl n rfl).hom =
          (B.partialTotalSpectralObject.H n).map γj.inv := by
      dsimp only
      subst j
      dsimp only [ePageSource]
      rw [Iso.inv_hom_id]
      rw [← (B.partialTotalSpectralObject.H n).map_id]
      apply (B.partialTotalSpectralObject.H n).congr_map
      subsingleton
    let γMid :
        ComposableArrows.mk₁
            (homOfLE ((core).le₁₂' (m + 1, q) hmid rfl)) ≅
      ComposableArrows.mk₁
            (homOfLE ((core).le₁₂ (m + 1, q))) :=
      ComposableArrows.isoMk₁ (eqToIso hmid) (Iso.refl _)
        (by subsingleton)
    calc
      _ = (B.partialTotalSpectralObject.H n).map γMid.inv := by
        exact hAux ((core).i₂ (m, q)) hmid
      _ = (B.partialTotalSpectralObject.H n).map γIdx.inv := by
        apply (B.partialTotalSpectralObject.H n).congr_map
        apply ComposableArrows.hom_ext₁ <;> subsingleton
  rw [partialTotalE₁RowDifferential, hpage]
  dsimp only [partialTotalSpectralSequenceFirstPageRowIso,
    Iso.trans_inv, Iso.trans_hom]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [hPageSource]
  slice_lhs 5 6 => rw [Iso.inv_hom_id]
  simp only [Category.id_comp]
  slice_lhs 2 5 => erw [B.partialTotalE₁_delta_conjugation m q]
  exact partialTotalFourMiddleEq
    (B.partialTotalE₁_mappingConeDifferential_eq_connecting m q hnn')

/-- First-page differential equals horizontal row homology.

For natural `m` and `q`, `B.partialTotalE₁RowDifferential m q` equals the homology map induced
by the horizontal degree-one cocycle between the extended signed rows `m + 1` and `m`. -/
@[reassoc]
theorem partialTotalE₁RowDifferential_eq_horizontalRowHomology
    (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q =
      B.partialTotalHorizontalRowHomology m q :=
  (B.partialTotalE₁RowDifferential_eq_connecting m q).trans
    (B.partialTotalE₁ConnectingDifferential_eq_horizontalRowHomology m q)


end HomologicalComplex₂

end
