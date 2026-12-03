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

public import MathlibExt.Algebra.Homology.PartialTotalFirstPage
public import MathlibExt.Algebra.Homology.PartialTotalConnectingHorizontal
public import MathlibExt.Algebra.Homology.PartialTotalAdjacentCore

/-!
# First-page differentials in signed-row homology

For a first-quadrant bicomplex `B` in an abelian category, the first page of the partial-total
spectral sequence has differential of bidegree `(-1, 0)`. Conjugating this differential by the
signed-row homology coordinates gives a map from `H_(m+1+q)(B.totalRow (m+1))` to
`H_(m+q)(B.totalRow m)`.

The transported map is the successor-step connecting morphism followed by the preceding-row
quotient, and is also the homology map of the actual horizontal row cocycle. Thus the first-page
differential is computed by the original horizontal bicomplex differential in signed-row
coordinates (Weibel, *An Introduction to Homological Algebra*, §5.6). Every outgoing differential
from column zero vanishes because its target would have negative column index.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- Successor columns are related by the first-page shape.

The increasing homological core has first-page differential shape `(-1, 0)`. Thus `(m + 1, q)`
and `(m, q)` are related for every pair of natural indices `m` and `q`. -/
theorem coreE₁IncreasingHomologicalNat_rel_succ (m q : ℕ) :
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).Rel
      (m + 1, q) (m, q) := by
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  constructor <;> omega

/-- First-page differential transported between adjacent row homologies.

For a first-quadrant bicomplex, conjugate the first-page differential from `(m + 1, q)` to
`(m, q)` by the first-page row isomorphisms. This gives `H_(m+1+q)(B.totalRow (m+1)) ⟶
H_(m+q)(B.totalRow m)`. -/
noncomputable def partialTotalE₁RowDifferential (m q : ℕ) :
    (B.totalRow (m + 1)).homology (m + 1 + q) ⟶
      (B.totalRow m).homology (m + q) :=
  (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).inv ≫
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
      (m + 1, q) (m, q) ≫
    (B.partialTotalSpectralSequenceFirstPageRowIso m q).hom

/-- First-page differential recovered from its row coordinates.

The differential from `(m + 1, q)` to `(m, q)` is the source row-coordinate isomorphism
followed by `B.partialTotalE₁RowDifferential m q` and the inverse target row-coordinate
isomorphism. -/
theorem partialTotalSpectralSequenceFirstPage_d_eq (m q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
        (m + 1, q) (m, q) =
      (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).hom ≫
        B.partialTotalE₁RowDifferential m q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso m q).inv := by
  simp only [partialTotalE₁RowDifferential, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The actual first-page row differential is the ordinary connecting map
of the successor short exact sequence followed by the preceding-row quotient.
The signed rows and all natural bidegrees are retained. -/
theorem partialTotalE₁RowDifferential_eq_connectingDifferential (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q = B.partialTotalE₁ConnectingDifferential m q := by
  -- The two constructors make the shared filtered stage literal. The native
  -- interval/cone/short-exact comparison below is the same in both cases.
  cases m
  case' zero =>
    let m : ℕ := 0
  case' succ k =>
    let m : ℕ := k + 1
  all_goals
    let X := B.partialTotalSpectralObject
    let S := B.partialTotalStepCochainShortComplex (m + 1)
    let T := B.partialTotalStepCochainShortComplex m
    let hS : S.ShortExact := B.partialTotalStepCochainShortExact (m + 1)
    let n : ℤ := (core).deg (m + 1, q)
    let n' : ℤ := (core).deg (m, q)
    have hnn' : n + 1 = n' := by
      dsimp only [n, n', CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      simp only [Nat.cast_add, Nat.cast_one]
      omega
    let f := B.partialTotalCochainFiltration.map (homOfLE ((core).le₁₂ (m, q)))
    let g := B.partialTotalCochainFiltration.map (homOfLE ((core).le₁₂ (m + 1, q)))
    let E := HomotopyCategory.spectralObjectMappingCone C
    let F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
    let HF := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
    let A := E.mapHomologicalFunctor F
    let e₀ := B.partialTotalE₁CochainStepIso m q
    let e₁ := B.partialTotalE₁CochainStepIso (m + 1) q
    let ν₁ := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n
    let ν₀ := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n'
    let v₁ : (A.H n).obj (CategoryTheory.ComposableArrows.mk₁ S.f) ≅
        (CochainComplex.mappingCone S.f).homology n := ν₁.app _
    let v₀ : (A.H n').obj (CategoryTheory.ComposableArrows.mk₁ T.f) ≅
        (CochainComplex.mappingCone T.f).homology n' := ν₀.app _
    let b := (CochainComplex.mappingConeCompTriangle T.f S.f).mor₃
    let c := HF.shiftMap b n n' (by omega)
    let h₁ := B.partialTotalSpectralObjectHStepIso (m + 1) q
    let h₀ := B.partialTotalSpectralObjectHStepIso m q
    let r₁ := B.partialTotalStepE₁HomologyIso (m + 1) q
    let r₀ := B.partialTotalStepE₁HomologyIso m q
    let db := X.δ (homOfLE ((core).le₁₂ (m, q)))
      (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
        simpa only [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat,
          Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
            (core).le₁₂ (m + 1, q))) n n' hnn'
    have hmid : e₀.hom.app 1 = e₁.hom.app 0 := by
      change (e₀.app 1).hom = (e₁.app 0).hom
      apply congrArg Iso.hom
      apply Iso.ext
      ext i
      dsimp only [e₀, e₁, partialTotalE₁CochainStepIso,
        partialTotalE₁StepIso, partialTotalE₁StepIsoZero,
        partialTotalE₁StepIsoSucc, partialTotalE₁LowerSuccIso,
        partialTotalE₁UpperIso]
      rfl
    have hδ : (A.H n).map e₁.hom ≫ A.δ T.f S.f n n' hnn' =
        A.δ f g n n' hnn' ≫ (A.H n').map e₀.hom :=
      A.δ_naturality f g T.f S.f e₀.hom e₁.hom n n' hmid hnn'
    have hs : A.δ T.f S.f n n' hnn' = v₁.hom ≫ c ≫ v₀.inv := by
      change F.homologySequenceδ
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
          (CochainComplex.mappingConeCompTriangle T.f S.f)) n n' hnn' = _
      exact CochainComplex.homologySequenceδ_quotient_mapTriangle_obj _ n n' hnn'
    have h₁nat : (A.H n).map e₁.hom ≫ v₁.hom = h₁.hom := by
      let φ := (HomotopyCategory.composableArrowsFunctor C).map e₁.hom
      change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) ≫
          ν₁.hom.app (CochainComplex.mappingCone S.f) =
        ν₁.hom.app (CochainComplex.mappingCone g) ≫ HomologicalComplex.homologyMap φ n
      exact ν₁.hom.naturality φ
    have h₀nat : (A.H n').map e₀.hom ≫ v₀.hom = h₀.hom := by
      let φ := (HomotopyCategory.composableArrowsFunctor C).map e₀.hom
      change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) ≫
          ν₀.hom.app (CochainComplex.mappingCone T.f) =
        ν₀.hom.app (CochainComplex.mappingCone f) ≫ HomologicalComplex.homologyMap φ n'
      exact ν₀.hom.naturality φ
    have hb : db = A.δ f g n n' hnn' := by
      simp [db, A, E, X, f, g, partialTotalSpectralObject,
        partialTotalHomotopySpectralObject,
        CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor_δ,
        CategoryTheory.Functor.homologySequenceδ,
        CategoryTheory.Triangulated.SpectralObject.precomp,
        CategoryTheory.Triangulated.SpectralObject.triangle,
        CategoryTheory.Triangulated.SpectralObject.δ,
        CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
        HomotopyCategory.spectralObjectMappingCone, HomotopyCategory.composableArrowsFunctor,
        CategoryTheory.ComposableArrows.isoMk₁, CochainComplex.mappingCone.map_id,
        CategoryTheory.Functor.map_id,
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rfl
    have hs' : v₁.hom ≫ c = A.δ T.f S.f n n' hnn' ≫ v₀.hom := by
      rw [hs]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hinterval : h₁.hom ≫ c = db ≫ h₀.hom := by
      rw [← h₁nat, Category.assoc, hs', reassoc_of% hδ, h₀nat, ← hb]
    let x₁ := X.spectralSequenceFirstPageXIso core (m + 1, q)
      ((core).i₁ (m + 1, q)) ((core).i₂ (m + 1, q)) rfl rfl n rfl
    let x₀ := X.spectralSequenceFirstPageXIso core (m, q)
      ((core).i₁ (m, q)) ((core).i₂ (m, q)) rfl rfl n' rfl
    have hd : ((X.spectralSequence core).page 1).d (m + 1, q) (m, q) =
        x₁.hom ≫ db ≫ x₀.inv := by
      have h := X.spectralSequence_first_page_d_eq core (m + 1, q) (m, q)
        (coreE₁IncreasingHomologicalNat_rel_succ m q)
        ((core).i₁ (m, q)) ((core).i₁ (m + 1, q)) ((core).i₂ (m + 1, q))
        rfl rfl rfl n n' rfl hnn'
      simpa only [x₁, x₀, db,
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h
    have hdb : db = h₁.hom ≫ c ≫ h₀.inv := by
      apply (cancel_mono h₀.hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hinterval.symm
    have hraw : B.partialTotalE₁RowDifferential m q = r₁.inv ≫ c ≫ r₀.hom := by
      change (x₁ ≪≫ h₁ ≪≫ r₁).inv ≫ ((X.spectralSequence core).page 1).d
          (m + 1, q) (m, q) ≫ (x₀ ≪≫ h₀ ≪≫ r₀).hom = _
      simp only [Iso.trans_inv, Iso.trans_hom, hd, hdb, Category.assoc,
        Iso.inv_hom_id_assoc]
    have hAdj : (B.partialTotalAdjacentStepCochainIso m).hom = 𝟙 T.X₂ := by
      dsimp only [partialTotalAdjacentStepCochainIso]
      simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom]
      rfl
    have hnNat : -((m + 1 + q : ℕ) : ℤ) = n := by
      dsimp only [n, CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      omega
    have hnNat' : -((m + q : ℕ) : ℤ) = n' := by
      dsimp only [n', CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
      omega
    have hcone : c ≫ r₀.hom = r₁.hom ≫ B.partialTotalE₁ConnectingDifferential m q := by
      dsimp only [c, b]
      rw [CochainComplex.mappingConeCompTriangle_mor₃, CategoryTheory.Functor.shiftMap_comp]
      dsimp only [r₀, r₁, partialTotalStepE₁HomologyIso, partialTotalE₁ConnectingDifferential]
      simp only [Iso.trans_hom, asIso_hom, Category.assoc]
      simp only [hnNat, hnNat']
      simp only [Iso.hom_inv_id_assoc]
      rw [CochainComplex.mappingCone.shiftMap_eq_shortExact_delta S hS n n' hnn']
      simp only [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_inv,
        hAdj, HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]
      rw [← HomologicalComplex.homologyMap_comp_assoc,
        CochainComplex.mappingCone.inr_descShortComplex]
      simp only [Category.assoc]
    rw [hraw, hcone]
    simp only [Iso.inv_hom_id_assoc]

/-- The transported first-page map is the homology map of the original
horizontal row cocycle, with the original signed-row convention. -/
theorem partialTotalE₁RowDifferential_eq_horizontalRowHomology (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q = B.partialTotalHorizontalRowHomology m q := by
  rw [B.partialTotalE₁RowDifferential_eq_connectingDifferential m q,
    B.partialTotalE₁ConnectingDifferential_eq_horizontalRowHomology m q]

/-- The actual first-page differential is induced by the horizontal
bicomplex differential under the earned signed-row homology coordinates. -/
theorem partialTotalSpectralSequenceFirstPage_d_eq_horizontalRowHomology (m q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
        (m + 1, q) (m, q) =
      (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).hom ≫
        B.partialTotalHorizontalRowHomology m q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso m q).inv := by
  rw [B.partialTotalSpectralSequenceFirstPage_d_eq m q,
    B.partialTotalE₁RowDifferential_eq_horizontalRowHomology m q]

/-- Every first-page differential out of column zero vanishes.

For any natural `q` and any target bidegree `pq'`, the first-page differential from `(0, q)`
to `pq'` is zero. The differential shape would require a predecessor column of zero. -/
theorem partialTotalSpectralSequenceFirstPage_d_zero
    (q : ℕ) (pq' : ℕ × ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
      (0, q) pq' = 0 := by
  apply HomologicalComplex.shape
  intro h
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
  omega

end HomologicalComplex₂

end
