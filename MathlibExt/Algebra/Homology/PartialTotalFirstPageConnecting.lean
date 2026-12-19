/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalAdjacentCore
public import MathlibExt.Algebra.Homology.PartialTotalConnectingHorizontal
public import MathlibExt.Algebra.Homology.PartialTotalFirstPageDifferential
public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeCompHomology
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomology

/-!
# The actual native first-page differential of a partial total

The native first-page row maps are identified with the original
mapping-cone connecting maps. The two general comparison equations
retain the original cochain maps, shifts and horizontal row homology.
These are the native differential prerequisites for the E2 coordinate.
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

/-- The embedding of the fixed vertical-degree row into the increasing
homological first-page shape. -/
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

set_option backward.isDefEq.respectTransparency false in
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
  dsimp
  cases m with
  | zero =>
      apply Iso.ext
      dsimp only [partialTotalE₁StepIso,
        partialTotalE₁StepIsoZero, partialTotalE₁StepIsoSucc,
        partialTotalE₁UpperIso, partialTotalE₁LowerSuccIso,
        partialTotalE₁MiddleTransportRawIso]
      cat_disch
  | succ m =>
      apply Iso.ext
      dsimp only [partialTotalE₁StepIso,
        partialTotalE₁StepIso, partialTotalE₁StepIsoSucc,
        partialTotalE₁UpperIso, partialTotalE₁LowerSuccIso,
        partialTotalE₁MiddleTransportRawIso]
      cat_disch

set_option backward.isDefEq.respectTransparency false in
private theorem partialTotalE₁CochainStepIso_app_one (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 1 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 1) := by
  let F := ComplexShape.embeddingDownNat.extendFunctor C
  apply Iso.ext
  change (𝟙 _ ≫ F.map ((B.partialTotalE₁StepIso p q).app 1).hom ≫ 𝟙 _) =
    F.map ((B.partialTotalE₁StepIso p q).app 1).hom
  simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem partialTotalE₁CochainStepIso_app_zero (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).app 0 =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
        ((B.partialTotalE₁StepIso p q).app 0) := by
  let F := ComplexShape.embeddingDownNat.extendFunctor C
  apply Iso.ext
  change (𝟙 _ ≫ F.map ((B.partialTotalE₁StepIso p q).app 0).hom ≫ 𝟙 _) =
    F.map ((B.partialTotalE₁StepIso p q).app 0).hom
  simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem partialTotalE₁MiddleTransportIso_eq_mapIso (m q : ℕ) :
    B.partialTotalE₁MiddleTransportIso m q =
      (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
      (B.partialTotalE₁MiddleTransportRawIso m q) := by
  let F := ComplexShape.embeddingDownNat.extendFunctor C
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  let hraw := congrArg B.partialTotalEIntFiltration.obj hmid
  apply Iso.ext
  dsimp only [partialTotalE₁MiddleTransportIso,
    partialTotalE₁MiddleTransportRawIso]
  convert (CategoryTheory.eqToHom_map F hraw).symm using 1 <;>
    subsingleton

set_option backward.isDefEq.respectTransparency false in
private theorem partialTotalE₁_middle_iso (m q : ℕ) :
    let e₀ := B.partialTotalE₁CochainStepIso m q
    let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
    let t := B.partialTotalE₁MiddleTransportIso m q
    let eA := B.partialTotalAdjacentStepCochainIso m
    (e₀.app 1).symm ≪≫ t ≪≫ e₁.app 0 = eA.symm := by
  let F := ComplexShape.embeddingDownNat.extendFunctor C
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

set_option backward.isDefEq.respectTransparency false in
/-- In adjacent step coordinates, the actual filtration map is the source
coordinate isomorphism followed by the successor-step inclusion. -/
theorem partialTotalE₁AdjacentCochainMap_eq (m q : ℕ) :
    B.partialTotalE₁AdjacentCochainMap m q =
      (B.partialTotalAdjacentStepCochainIso m).inv ≫
        (B.partialTotalStepCochainShortComplex (m + 1)).f := by
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
  let t := B.partialTotalE₁MiddleTransportIso m q
  let eA := B.partialTotalAdjacentStepCochainIso m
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

set_option backward.isDefEq.respectTransparency false in
private theorem mappingCone_shiftMap_eq_shortExact
    (R : ShortComplex (CochainComplex C ℤ))
    (hR : R.ShortExact) (n n' : ℤ) (h : n + 1 = n') :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingCone.triangle R.f).mor₃ n n' (by omega) =
      HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex R) n ≫
        hR.δ n n' h := by
  let fac₀ := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n).hom.app
      (CochainComplex.mappingCone R.f)
  let fac₁ := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n').inv.app R.X₁
  apply (cancel_epi fac₀).1
  apply (cancel_mono fac₁).1
  have hq := CochainComplex.homologySequenceδ_quotient_mapTriangle_obj
    (CochainComplex.mappingCone.triangle R.f) n n' h
  have hs :=
    CochainComplex.mappingCone.homologySequenceδ_triangleh hR n n' h
  change
    (HomotopyCategory.homologyFunctor C
      (ComplexShape.up ℤ) 0).homologySequenceδ
        (CochainComplex.mappingCone.triangleh R.f) n n' h =
      fac₀ ≫
        (HomologicalComplex.homologyFunctor C
          (ComplexShape.up ℤ) 0).shiftMap
            (CochainComplex.mappingCone.triangle R.f).mor₃
              n n' (by omega) ≫ fac₁ at hq
  simp only [Category.assoc]
  rw [← hq, hs]

set_option backward.isDefEq.respectTransparency false in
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
  have h₀ :=
    CochainComplex.mappingCone.homologySequenceδ_mappingConeCompTriangleh_comp_descShortComplex
      S g n n' h
  let facG := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n).hom.app (CochainComplex.mappingCone g)
  apply (cancel_epi facG).1
  simpa only [facG, Category.assoc, Iso.hom_inv_id_app_assoc] using h₀

set_option maxHeartbeats 800000 in
-- The proof composes the precomposition, mapping-cone, and homology-factor
-- coordinate transports; elaborating that typed composite exceeds the default budget.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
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
  let T := B.partialTotalStepCochainShortComplex m
  let S := B.partialTotalStepCochainShortComplex (m + 1)
  let g := B.partialTotalE₁AdjacentCochainMap m q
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
  let D₀ := B.partialTotalE₁AdjacentCoreDiagram m q
  let D₁ := B.partialTotalE₁AdjacentStepDiagram m q
  let d₀₀₁ := D₀.map' 0 1 (by omega) (by omega)
  let d₀₁₂ := D₀.map' 1 2 (by omega) (by omega)
  let d₁₀₁ := D₁.map' 0 1 (by omega) (by omega)
  let d₁₁₂ := D₁.map' 1 2 (by omega) (by omega)
  let E := B.partialTotalE₁AdjacentDiagramIso m q
  let α := (ComposableArrows.functorArrows
    (CochainComplex C ℤ) 0 1 2).map E.hom
  let β := (ComposableArrows.functorArrows
    (CochainComplex C ℤ) 1 2 2).map E.hom
  let Y :=
    (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
  let t := B.partialTotalE₁MiddleTransportIso m q
  let eA := B.partialTotalAdjacentStepCochainIso m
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
  let eSource := γ ≪≫ e₁
  let eRight := (ComposableArrows.functorArrows
    (CochainComplex C ℤ) 1 2 2).mapIso E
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
  have hδ := Y.δ_naturality
    d₀₀₁ d₀₁₂ d₁₀₁ d₁₁₂
    α β n n' (by rfl) hnn'
  have hHomotopy :
      (Y.H n).map eSource.inv ≫
          Y.δ d₀₀₁ d₀₁₂ n n' hnn' ≫
          (Y.H n').map α =
        (Y.H n).map eArrow.hom ≫
          Y.δ d₁₀₁ d₁₁₂ n n' hnn' := by
    calc
      _ = (Y.H n).map eSource.inv ≫
          ((Y.H n).map β ≫
            Y.δ d₁₀₁ d₁₁₂ n n' hnn') := by
              rw [← hδ]
      _ = ((Y.H n).map eSource.inv ≫ (Y.H n).map β) ≫
          Y.δ d₁₀₁ d₁₁₂ n n' hnn' := by
              simp only [Category.assoc]
      _ = (Y.H n).map (eSource.inv ≫ β) ≫
          Y.δ d₁₀₁ d₁₁₂ n n' hnn' := by
              rw [← (Y.H n).map_comp]
      _ = _ := by
              have hw := congrArg Iso.hom hSourceβ
              change eSource.inv ≫ β = eArrow.hom at hw
              rw [hw]
  let F₀ := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let facS := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n).hom.app (CochainComplex.mappingCone S.f)
  let facG := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n).hom.app (CochainComplex.mappingCone g)
  let facT := (HomotopyCategory.homologyFunctorFactors
    C (ComplexShape.up ℤ) n').hom.app (CochainComplex.mappingCone T.f)
  have hConeMap :
      (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone S.f) ≫
        (Y.H n).map eArrow.hom =
      HomologicalComplex.homologyMap coneMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone g) := by
    change
      (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone S.f) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) n).map coneMap =
      HomologicalComplex.homologyMap coneMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone g)
    simpa [HomotopyCategory.composableArrowsFunctor] using
      ((HomotopyCategory.homologyFunctorFactors
        C (ComplexShape.up ℤ) n).inv.naturality coneMap).symm
  have hTargetMap :
      (Y.H n').map α ≫ facT =
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone d₀₀₁) ≫
          HomologicalComplex.homologyMap targetMap n' := by
    dsimp only [Y]
    change
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) n').map targetMap ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone T.f) =
      (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone d₀₀₁) ≫
        HomologicalComplex.homologyMap targetMap n'
    simpa only [HomologicalComplex.homologyFunctor_map] using
      (HomotopyCategory.homologyFunctorFactors
        C (ComplexShape.up ℤ) n').hom.naturality targetMap
  have hSourceMap :
      (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone S.f) ≫
        (Y.H n).map eSource.inv =
      HomologicalComplex.homologyMap sourceMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone d₀₁₂) := by
    change
      (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone S.f) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) n).map sourceMap =
      HomologicalComplex.homologyMap sourceMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone d₀₁₂)
    simpa [HomotopyCategory.composableArrowsFunctor] using
      ((HomotopyCategory.homologyFunctorFactors
        C (ComplexShape.up ℤ) n).inv.naturality sourceMap).symm
  have hHomotopy' := congrArg (fun k =>
    (HomotopyCategory.homologyFunctorFactors
      C (ComplexShape.up ℤ) n).inv.app
        (CochainComplex.mappingCone S.f) ≫ k ≫ facT) hHomotopy
  simp only [Category.assoc] at hHomotopy'
  erw [reassoc_of% hSourceMap, hTargetMap,
    reassoc_of% hConeMap] at hHomotopy'
  dsimp only [Y] at hHomotopy'
  change
    HomologicalComplex.homologyMap sourceMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone d₀₁₂) ≫
        F₀.homologySequenceδ
          (CochainComplex.mappingConeCompTriangleh
            d₀₀₁ d₀₁₂) n n' hnn' ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone d₀₀₁) ≫
        HomologicalComplex.homologyMap targetMap n' =
      HomologicalComplex.homologyMap coneMap n ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone g) ≫
        F₀.homologySequenceδ
          (CochainComplex.mappingConeCompTriangleh
            T.f g) n n' hnn' ≫
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone T.f)
      at hHomotopy'
  let F := B.partialTotalCochainFiltration
  let fIdx := homOfLE ((core).le₁₂ (m, q))
  let gIdx := homOfLE (show (core).i₂ (m, q) ≤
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
  let canonicalMap := F.map (homOfLE ((core).le₁₂ (m + 1, q)))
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
          (Y.H n).map ((F.mapComposableArrows 1).map γIdx.inv) := by
    have hYCInv : (Y.H n).map eC.inv = 𝟙 _ := by
      have hConeC :
          (HomotopyCategory.composableArrowsFunctor C).map eC.inv =
            𝟙 (CochainComplex.mappingCone canonicalMap) := by
        dsimp only [eC, canonicalMap,
          CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
          HomotopyCategory.composableArrowsFunctor]
        convert CochainComplex.mappingCone.map_id canonicalMap using 1 <;> rfl
      change
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) n).map
              ((HomotopyCategory.composableArrowsFunctor C).map eC.inv) = 𝟙 _
      let G := HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
      calc
        _ = G.map (𝟙 (CochainComplex.mappingCone canonicalMap)) :=
          congrArg G.map hConeC
        _ = _ := G.map_id _
    dsimp only [partialTotalSpectralObject,
      partialTotalHomotopySpectralObject,
      CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor,
      CategoryTheory.Triangulated.SpectralObject.precomp]
    rw [hYCInv, Category.id_comp]
    rfl
  have hSourceFunctor := congrArg (Y.H n).map hSourceArrowF
  simp only [Functor.map_comp] at hSourceFunctor
  have hTargetArrowF : eF.inv ≫ eF.hom ≫ e₀.hom = α := by
    rw [Iso.inv_hom_id_assoc]
    rw [hα]
  have hTargetArrow :
      iF.inv ≫ eF.inv ≫ eF.hom ≫ e₀.hom = α := by
    rw [hiFInv, Category.id_comp]
    exact hTargetArrowF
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
    change HomologicalComplex.homologyMap stepInvMap n ≫ _ =
      _ ≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C
          (ComplexShape.up ℤ) n).map stepInvMap
    simpa [HomotopyCategory.composableArrowsFunctor] using
      (HomotopyCategory.homologyFunctorFactors C
        (ComplexShape.up ℤ) n).inv.naturality stepInvMap
  have hSourceCoordinate :
      (B.partialTotalSpectralObjectHStepIso (m + 1) q).inv ≫
          (B.partialTotalSpectralObject.H n).map γIdx.inv ≫
          (Y.H n).map eGCore.hom =
        HomologicalComplex.homologyMap sourceMap n ≫
          (HomotopyCategory.homologyFunctorFactors
            C (ComplexShape.up ℤ) n).inv.app
              (CochainComplex.mappingCone d₀₁₂) := by
    dsimp only [eGCore, Iso.trans_hom]
    rw [hiGHom, Category.comp_id]
    dsimp only [partialTotalSpectralObjectHStepIso,
      partialTotalSpectralObjectHObjIso, Iso.trans_inv]
    simp only [HomologicalComplex.homologyMapIso_inv, Category.assoc]
    change
      HomologicalComplex.homologyMap stepInvMap n ≫
        (HomotopyCategory.homologyFunctorFactors C
          (ComplexShape.up ℤ) n).inv.app
            (CochainComplex.mappingCone canonicalMap) ≫ _ ≫ _ = _
    rw [← Category.assoc, hStepNatural, Category.assoc]
    rw [hPrecompGamma]
    simp only [Category.assoc]
    rw [hSourceFunctor]
    exact hSourceMap
  have hConeFHom :
      (HomotopyCategory.composableArrowsFunctor C).map eF.hom =
        𝟙 (CochainComplex.mappingCone (F.map fIdx)) := by
    dsimp only [eF,
      CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
      HomotopyCategory.composableArrowsFunctor]
    convert CochainComplex.mappingCone.map_id (F.map fIdx) using 1 <;> rfl
  let targetBridgeMap :=
    (HomotopyCategory.composableArrowsFunctor C).map
      (eFCore.inv ≫ eF.hom)
  have hTargetBridgeMap_eq :
      targetBridgeMap =
        (HomotopyCategory.composableArrowsFunctor C).map eFCore.inv := by
    dsimp only [targetBridgeMap]
    rw [(HomotopyCategory.composableArrowsFunctor C).map_comp,
      hConeFHom]
    cat_disch
  have hTargetBridgeMap :
      (Y.H n').map eFCore.inv =
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C
            (ComplexShape.up ℤ) n').map targetBridgeMap := by
    change
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C
          (ComplexShape.up ℤ) n').map
            ((HomotopyCategory.composableArrowsFunctor C).map eFCore.inv) = _
    rw [hTargetBridgeMap_eq]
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
    have hNat := (HomotopyCategory.homologyFunctorFactors C
      (ComplexShape.up ℤ) n').hom.naturality targetBridgeMap
    rw [HomologicalComplex.homologyFunctor_map] at hNat
    convert hNat using 1 <;> subsingleton
  have hTargetBridgeComposite :
      targetBridgeMap ≫
          ((HomotopyCategory.composableArrowsFunctor C).mapIso e₀).hom =
        targetMap := by
    dsimp only [targetBridgeMap, targetMap, Functor.mapIso_hom]
    rw [← (HomotopyCategory.composableArrowsFunctor C).map_comp]
    dsimp only [eFCore, Iso.trans_inv]
    simp only [Category.assoc]
    rw [hTargetArrow]
  have hTargetCoordinate :
      (Y.H n').map eFCore.inv ≫
          (B.partialTotalSpectralObjectHStepIso m q).hom =
        (HomotopyCategory.homologyFunctorFactors
          C (ComplexShape.up ℤ) n').hom.app
            (CochainComplex.mappingCone d₀₀₁) ≫
          HomologicalComplex.homologyMap targetMap n' := by
    dsimp only [partialTotalSpectralObjectHStepIso,
      partialTotalSpectralObjectHObjIso, Iso.trans_hom]
    simp only [HomologicalComplex.homologyMapIso_hom]
    erw [reassoc_of% hTargetNatural]
    rw [← HomologicalComplex.homologyMap_comp]
    rw [hTargetBridgeComposite]
  have hDeltaF :
      B.partialTotalSpectralObject.δ fIdx gIdx n n' hnn' =
        (Y.H n).map eG.hom ≫
          Y.δ (F.map fIdx) (F.map gIdx) n n' hnn' ≫
        (Y.H n').map eF.inv := by
    dsimp only [partialTotalSpectralObject,
      partialTotalHomotopySpectralObject]
    change F₀.homologySequenceδ
      (B.partialTotalHomotopySpectralObject.triangle fIdx gIdx)
        n n' hnn' = _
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
  have hRawDelta :
      Y.δ d₀₀₁ d₀₁₂ n n' hnn' =
        F₀.homologySequenceδ
          (CochainComplex.mappingConeCompTriangleh
            d₀₀₁ d₀₁₂)
            n n' hnn' := by
    rfl
  rw [hDelta]
  simp only [Category.assoc]
  erw [reassoc_of% hSourceCoordinate, hTargetCoordinate]
  rw [hRawDelta]
  exact hHomotopy'

set_option backward.isDefEq.respectTransparency false in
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
  let T := B.partialTotalStepCochainShortComplex m
  let S := B.partialTotalStepCochainShortComplex (m + 1)
  let eA := B.partialTotalAdjacentStepCochainIso m
  let g := B.partialTotalE₁AdjacentCochainMap m q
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
  let descS := CochainComplex.mappingCone.descShortComplex S
  let descR := CochainComplex.mappingCone.descShortComplex R
  let descT := CochainComplex.mappingCone.descShortComplex T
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
  dsimp only [partialTotalStepE₁HomologyIso, Iso.trans_inv,
    Iso.trans_hom]
  simp only [Category.assoc]
  slice_lhs 5 8 =>
    erw [mappingCone_homologySequenceδ_normalized T g n n' hnn']
  erw [mappingCone_shiftMap_eq_shortExact R hR n n' hnn']
  slice_lhs 4 5 => rw [hDesc]
  slice_lhs 3 4 =>
    change (asIso (HomologicalComplex.homologyMap descS n)).inv ≫
      HomologicalComplex.homologyMap descS n
    rw [asIso_inv, IsIso.inv_hom_id]
  simp only [Category.id_comp]
  rw [← hδShort]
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
      hS.δ d.1.1 d.1.2 (hRel d) ≫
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
  dsimp only [partialTotalE₁ConnectingDifferential]
  have hwhole := congrArg wholeAt hd
  dsimp only [wholeAt, dCore, dNat, D] at hwhole
  simpa only [HomologicalComplex.homologyMapIso_hom,
    Category.assoc] using hwhole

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

set_option backward.isDefEq.respectTransparency false in
/-- The actual first-page row differential is the connecting-map model of the
adjacent filtration steps. -/
@[reassoc]
theorem partialTotalE₁RowDifferential_eq_connecting (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q =
      B.partialTotalE₁ConnectingDifferential m q := by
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
  let ePageSource :=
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
  simpa only [Category.assoc] using
    B.partialTotalE₁_mappingConeDifferential_eq_connecting m q hnn'

-- Reuse the imported row equation and retain its reassociated form.
attribute [reassoc] partialTotalE₁RowDifferential_eq_horizontalRowHomology

end HomologicalComplex₂
