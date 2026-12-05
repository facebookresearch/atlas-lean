/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowVertexYonedaProduct
public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowDegreeShiftLinear
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# The signed Yoneda coordinate between two vertices

The native mapping-cone shift isomorphism multiplies its first projection
by `n.negOnePow`. Its map to the quotient of a short complex has no additional
factor. These identities fix the sign before localization. The actual
degreewise vertex boundary descends to the derived category, and its signed
shift law compares the native Yoneda product with the positive Ext coordinate.
The resulting coordinate of the product in degree `n` is `n.negOnePow • β`.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex
open CochainComplex.HomComplex

universe u v w w' e e'

namespace CategoryTheory.ArrowVertex

section Cone

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem coneShift_fst {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (Cochain.ofHom (mappingCone.shiftIso φ n).hom).comp
        (mappingCone.fst (φ⟦n⟧')).1 (zero_add 1) =
      (n.negOnePow • (mappingCone.fst φ).shift n).1 := by
  dsimp only [mappingCone.shiftIso]
  apply mappingCone.lift_fst

private theorem coneShift_triangleδ {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (n : ℤ) :
    (mappingCone.shiftIso φ n).hom ≫ (mappingCone.triangle (φ⟦n⟧')).mor₃ =
      n.negOnePow • (mappingCone.triangle φ).mor₃⟦n⟧' ≫
        (shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app K := by
  have h := (mappingCone.shiftTriangleIso φ n).hom.comm₃
  change
    (n.negOnePow • (mappingCone.triangle φ).mor₃⟦n⟧' ≫
      (shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app K) ≫
        (𝟙 (K⟦n⟧))⟦(1 : ℤ)⟧' =
      (mappingCone.shiftIso φ n).hom ≫ (mappingCone.triangle (φ⟦n⟧')).mor₃ at h
  simpa only [Functor.map_id, Category.comp_id] using h.symm

private theorem coneShift_desc (S : ShortComplex (CochainComplex C ℤ)) (n : ℤ) :
    (mappingCone.shiftIso S.f n).hom ≫
        mappingCone.descShortComplex (S.map (shiftFunctor (CochainComplex C ℤ) n)) =
      (mappingCone.descShortComplex S)⟦n⟧' := by
  ext p
  have hq : (mappingCone.descShortComplex S).f (p + n) =
      (mappingCone.snd S.f).v (p + n) (p + n) (add_zero (p + n)) ≫
        S.g.f (p + n) := by
    simpa only [Cochain.zero_v, CategoryTheory.Limits.comp_zero, zero_add] using
      mappingCone.desc_f S.f 0 S.g (by simp) (p + n) (p + n + 1) rfl
  dsimp only [HomologicalComplex.comp_f, mappingCone.shiftIso,
    mappingCone.descShortComplex, ShortComplex.map]
  calc
    _ = ((mappingCone.snd S.f).shift n).v p p (add_zero p) ≫ (S.g⟦n⟧').f p := by
      rw [mappingCone.lift_desc_f _ _ _ _ _ _ _ p (p + 1) rfl]
      simp only [Cochain.zero_v, CategoryTheory.Limits.comp_zero, zero_add]
    _ = (mappingCone.snd S.f).v (p + n) (p + n) (add_zero (p + n)) ≫
        S.g.f (p + n) := by
      rw [Cochain.shift_v', shiftFunctor_map_f']
    _ = (mappingCone.descShortComplex S).f (p + n) := hq.symm
    _ = ((mappingCone.descShortComplex S)⟦n⟧').f p := by
      rw [shiftFunctor_map_f']

variable [HasDerivedCategory.{w} C]

private theorem quotientShift_comm (K : CochainComplex C ℤ) (n : ℤ) :
    DerivedCategory.Q.map ((shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (K⟦n⟧) ≫
          ((DerivedCategory.Q.commShiftIso n).hom.app K)⟦(1 : ℤ)⟧' =
      (DerivedCategory.Q.commShiftIso n).hom.app (K⟦(1 : ℤ)⟧) ≫
        ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory C) 1 n).hom.app (DerivedCategory.Q.obj K) := by
  rw [Functor.map_shiftFunctorComm_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]

private theorem sesBoundary_shift (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) :
    DerivedCategory.triangleOfSESδ
        (hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)) ≫
          ((DerivedCategory.Q.commShiftIso n).hom.app S.X₁)⟦(1 : ℤ)⟧' =
      n.negOnePow • (DerivedCategory.Q.commShiftIso n).hom.app S.X₃ ≫
        (DerivedCategory.triangleOfSESδ hS)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory C) 1 n).hom.app
            (DerivedCategory.Q.obj S.X₁) := by
  let Sn := S.map (shiftFunctor (CochainComplex C ℤ) n)
  have hSn : Sn.ShortExact := hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)
  have := mappingCone.quasiIso_descShortComplex hSn
  haveI : IsIso (DerivedCategory.Q.map ((mappingCone.descShortComplex S)⟦n⟧')) := by
    rw [← coneShift_desc S n, Functor.map_comp]
    infer_instance
  rw [← cancel_epi (DerivedCategory.Q.map ((mappingCone.descShortComplex S)⟦n⟧'))]
  calc
    _ = DerivedCategory.Q.map (mappingCone.shiftIso S.f n).hom ≫
        DerivedCategory.Q.map (mappingCone.descShortComplex Sn) ≫
          DerivedCategory.triangleOfSESδ hSn ≫
            ((DerivedCategory.Q.commShiftIso n).hom.app S.X₁)⟦(1 : ℤ)⟧' := by
      rw [← coneShift_desc S n, Functor.map_comp]
      simp only [Category.assoc]
    _ = DerivedCategory.Q.map (mappingCone.shiftIso S.f n).hom ≫
        DerivedCategory.Q.map (mappingCone.triangle (S.f⟦n⟧')).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (S.X₁⟦n⟧) ≫
            ((DerivedCategory.Q.commShiftIso n).hom.app S.X₁)⟦(1 : ℤ)⟧' := by
      rw [DerivedCategory.descShortComplex_triangleOfSESδ_assoc]
    _ = n.negOnePow •
        (DerivedCategory.Q.map ((mappingCone.triangle S.f).mor₃⟦n⟧') ≫
          DerivedCategory.Q.map
            ((shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app S.X₁) ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (S.X₁⟦n⟧) ≫
          ((DerivedCategory.Q.commShiftIso n).hom.app S.X₁)⟦(1 : ℤ)⟧') := by
      rw [← Functor.map_comp_assoc, coneShift_triangleδ, Functor.map_comp,
        Functor.map_units_smul]
      simp only [Linear.units_smul_comp, Category.assoc]
    _ = n.negOnePow •
        (DerivedCategory.Q.map ((mappingCone.triangle S.f).mor₃⟦n⟧') ≫
          (DerivedCategory.Q.commShiftIso n).hom.app (S.X₁⟦(1 : ℤ)⟧) ≫
          ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory C) 1 n).hom.app
            (DerivedCategory.Q.obj S.X₁)) := by
      rw [quotientShift_comm]
    _ = n.negOnePow •
        ((DerivedCategory.Q.commShiftIso n).hom.app (mappingCone S.f) ≫
          (DerivedCategory.Q.map (mappingCone.triangle S.f).mor₃ ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory C) 1 n).hom.app
            (DerivedCategory.Q.obj S.X₁)) := by
      rw [Functor.commShiftIso_hom_naturality_assoc]
      simp only [Functor.map_comp, Category.assoc]
    _ = n.negOnePow •
        ((DerivedCategory.Q.commShiftIso n).hom.app (mappingCone S.f) ≫
          (DerivedCategory.Q.map (mappingCone.descShortComplex S) ≫
            DerivedCategory.triangleOfSESδ hS)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory C) 1 n).hom.app
            (DerivedCategory.Q.obj S.X₁)) := by
      rw [DerivedCategory.descShortComplex_triangleOfSESδ]
    _ = _ := by
      rw [Functor.map_comp, ← Functor.commShiftIso_hom_naturality_assoc]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]

end Cone

section VertexBoundary

variable (C : Type u) [Category.{v} C] [Abelian C]

private def sequenceComplex (K : CochainComplex C ℤ) :
    ShortComplex (CochainComplex (Diagrams C) ℤ) :=
  ShortComplex.mk ((inclusion C).mapHomologicalComplex (.up ℤ) |>.app K)
    ((projection C).mapHomologicalComplex (.up ℤ) |>.app K) (by
      ext i
      change (sequence C (K.X i)).f ≫ (sequence C (K.X i)).g = 0
      exact (sequence C (K.X i)).zero)

private theorem sequenceComplex_shortExact (K : CochainComplex C ℤ) :
    (sequenceComplex C K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change (sequence C (K.X i)).ShortExact
  exact sequence_shortExact C (K.X i)

private def sequenceComplexMap {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    sequenceComplex C K ⟶ sequenceComplex C L where
  τ₁ := ((target C).mapHomologicalComplex (.up ℤ)).map f
  τ₂ := ((diagonal C).mapHomologicalComplex (.up ℤ)).map f
  τ₃ := ((source C).mapHomologicalComplex (.up ℤ)).map f
  comm₁₂ := ((inclusion C).mapHomologicalComplex (.up ℤ)).naturality f
  comm₂₃ := ((projection C).mapHomologicalComplex (.up ℤ)).naturality f

private def sequenceComplexShiftMap (K : CochainComplex C ℤ) (n : ℤ) :
    sequenceComplex C (K⟦n⟧) ⟶
      (sequenceComplex C K).map (shiftFunctor (CochainComplex (Diagrams C) ℤ) n) where
  τ₁ := (((target C).mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K
  τ₂ := (((diagonal C).mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K
  τ₃ := (((source C).mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K
  comm₁₂ := by
    ext i
    simp only [HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      Category.comp_id, Category.id_comp]
    rfl
  comm₂₃ := by
    ext i
    simp only [HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      Category.comp_id, Category.id_comp]
    rfl

private def sequenceComplexSingleMap (B : C) :
    sequenceComplex C ((CochainComplex.singleFunctor C 0).obj B) ⟶
      (sequence C B).map (CochainComplex.singleFunctor (Diagrams C) 0) where
  τ₁ := ((target C).mapCochainComplexSingleFunctor 0).hom.app B
  τ₂ := ((diagonal C).mapCochainComplexSingleFunctor 0).hom.app B
  τ₃ := ((source C).mapCochainComplexSingleFunctor 0).hom.app B
  comm₁₂ := by
    change ((target C).mapCochainComplexSingleFunctor 0).hom.app B ≫
        (CochainComplex.singleFunctor (Diagrams C) 0).map ((inclusion C).app B) =
      ((inclusion C).mapHomologicalComplex (.up ℤ)).app
          ((CochainComplex.singleFunctor C 0).obj B) ≫
        ((diagonal C).mapCochainComplexSingleFunctor 0).hom.app B
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  comm₂₃ := by
    change ((diagonal C).mapCochainComplexSingleFunctor 0).hom.app B ≫
        (CochainComplex.singleFunctor (Diagrams C) 0).map ((projection C).app B) =
      ((projection C).mapHomologicalComplex (.up ℤ)).app
          ((CochainComplex.singleFunctor C 0).obj B) ≫
        ((source C).mapCochainComplexSingleFunctor 0).hom.app B
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} (Diagrams C)]

private def cochainVertexBoundary :
    (source C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      ((target C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⋙
        shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ) where
  app K := DerivedCategory.triangleOfSESδ (sequenceComplex_shortExact C K)
  naturality {K L} f := by
    change
      DerivedCategory.Q.map (((source C).mapHomologicalComplex (.up ℤ)).map f) ≫
          DerivedCategory.triangleOfSESδ (sequenceComplex_shortExact C L) =
        DerivedCategory.triangleOfSESδ (sequenceComplex_shortExact C K) ≫
          (DerivedCategory.Q.map
            (((target C).mapHomologicalComplex (.up ℤ)).map f))⟦(1 : ℤ)⟧'
    exact (DerivedCategory.triangleOfSESδ_naturality
      (sequenceComplex_shortExact C K) (sequenceComplex_shortExact C L)
      (sequenceComplexMap C f)).symm

private theorem cochainVertexBoundary_shift (K : CochainComplex C ℤ) (n : ℤ) :
    DerivedCategory.triangleOfSESδ (sequenceComplex_shortExact C (K⟦n⟧)) ≫
        (DerivedCategory.Q.map
          ((((target C).mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K))⟦1⟧' ≫
        ((DerivedCategory.Q.commShiftIso n).hom.app
          (((target C).mapHomologicalComplex (.up ℤ)).obj K))⟦1⟧' =
      n.negOnePow • DerivedCategory.Q.map
          ((((source C).mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          (((source C).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (DerivedCategory.triangleOfSESδ (sequenceComplex_shortExact C K))⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app
          (DerivedCategory.Q.obj (((target C).mapHomologicalComplex (.up ℤ)).obj K)) := by
  let S := sequenceComplex C K
  let Sn := S.map (shiftFunctor (CochainComplex (Diagrams C) ℤ) n)
  have hSn : Sn.ShortExact := (sequenceComplex_shortExact C K).map_of_exact
    (shiftFunctor (CochainComplex (Diagrams C) ℤ) n)
  have hnat := DerivedCategory.triangleOfSESδ_naturality
    (sequenceComplex_shortExact C (K⟦n⟧)) hSn (sequenceComplexShiftMap C K n)
  have hshift := sesBoundary_shift S (sequenceComplex_shortExact C K) n
  calc
    _ = DerivedCategory.Q.map (sequenceComplexShiftMap C K n).τ₃ ≫
        DerivedCategory.triangleOfSESδ hSn ≫
        ((DerivedCategory.Q.commShiftIso n).hom.app S.X₁)⟦1⟧' := by
      rw [← Category.assoc, hnat, Category.assoc]
    _ = _ := by
      rw [hshift]
      simp only [sequenceComplexShiftMap, sequenceComplex,
        Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]

private instance vertexBoundaryTargetLifting :
    Localization.Lifting
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
      (HomologicalComplex.quasiIso C (.up ℤ))
      (((target C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⋙
        shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))
      ((target C).mapDerivedCategory ⋙
        shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ)) where
  iso := (Functor.associator DerivedCategory.Q (target C).mapDerivedCategory
      (shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))).symm ≪≫
    isoWhiskerRight (target C).mapDerivedCategoryFactors
      (shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))

private def derivedVertexBoundary :
    (source C).mapDerivedCategory ⟶ (target C).mapDerivedCategory ⋙
      shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ) :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    ((source C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (((target C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⋙
      shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))
    (source C).mapDerivedCategory
    ((target C).mapDerivedCategory ⋙
      shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))
    (cochainVertexBoundary C)

private theorem derivedVertexBoundary_app_Q (K : CochainComplex C ℤ) :
    (derivedVertexBoundary C).app (DerivedCategory.Q.obj K) =
      (source C).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.triangleOfSESδ (sequenceComplex_shortExact C K) ≫
          ((target C).mapDerivedCategoryFactors.inv.app K)⟦(1 : ℤ)⟧' := by
  simp only [derivedVertexBoundary, Localization.liftNatTrans_app,
    Localization.Lifting.iso, vertexBoundaryTargetLifting,
    Functor.associator_inv_app, isoWhiskerRight_inv, NatTrans.comp_app,
    NatTrans.id_app, Functor.map_id, Category.comp_id,
    cochainVertexBoundary, Iso.trans_inv]

private theorem derivedVertexBoundary_shift_Q (K : CochainComplex C ℤ) (n : ℤ) :
    (derivedVertexBoundary C).app ((DerivedCategory.Q.obj K)⟦n⟧) ≫
        (((target C).mapDerivedCategory.commShiftIso n).hom.app
          (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧' =
      n.negOnePow • ((source C).mapDerivedCategory.commShiftIso n).hom.app
          (DerivedCategory.Q.obj K) ≫
        ((derivedVertexBoundary C).app (DerivedCategory.Q.obj K))⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app
          ((target C).mapDerivedCategory.obj (DerivedCategory.Q.obj K)) := by
  let F := (source C).mapDerivedCategory
  let G := (target C).mapDerivedCategory
  let A := (source C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
  let B := (target C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
  let eF := (source C).mapDerivedCategoryFactors
  let eG := (target C).mapDerivedCategoryFactors
  let τ := derivedVertexBoundary C
  let τ₀ := cochainVertexBoundary C
  let q := (DerivedCategory.Q.commShiftIso n).hom.app K
  have hF := NatTrans.shift_app_comm eF.hom n K
  change ((DerivedCategory.Q ⋙ F).commShiftIso n).hom.app K ≫
      (eF.hom.app K)⟦n⟧' = eF.hom.app (K⟦n⟧) ≫
        (A.commShiftIso n).hom.app K at hF
  have hG := NatTrans.shift_app_comm eG.inv n K
  change (B.commShiftIso n).hom.app K ≫ (eG.inv.app K)⟦n⟧' =
      eG.inv.app (K⟦n⟧) ≫ ((DerivedCategory.Q ⋙ G).commShiftIso n).hom.app K at hG
  have hGq : (B.commShiftIso n).hom.app K ≫ (eG.inv.app K)⟦n⟧' =
      eG.inv.app (K⟦n⟧) ≫ G.map q ≫
        (G.commShiftIso n).hom.app (DerivedCategory.Q.obj K) := by
    simpa only [Functor.commShiftIso_comp_hom_app] using hG
  have h₀ : τ₀.app (K⟦n⟧) ≫ ((B.commShiftIso n).hom.app K)⟦(1 : ℤ)⟧' =
      n.negOnePow • (A.commShiftIso n).hom.app K ≫ (τ₀.app K)⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (B.obj K) := by
    simpa only [cochainVertexBoundary, Functor.commShiftIso_comp_hom_app,
      Functor.map_comp, Linear.units_smul_comp, Category.assoc] using
        cochainVertexBoundary_shift C K n
  have hcomm := (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.naturality
    (eG.inv.app K)
  change ((eG.inv.app K)⟦(1 : ℤ)⟧')⟦n⟧' ≫
      (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (G.obj (DerivedCategory.Q.obj K)) =
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (B.obj K) ≫
          ((eG.inv.app K)⟦n⟧')⟦(1 : ℤ)⟧' at hcomm
  change τ.app ((DerivedCategory.Q.obj K)⟦n⟧) ≫
      ((G.commShiftIso n).hom.app (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧' =
    n.negOnePow • (F.commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫
      (τ.app (DerivedCategory.Q.obj K))⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app
          (G.obj (DerivedCategory.Q.obj K))
  rw [← cancel_epi (F.map q)]
  calc
    _ = τ.app (DerivedCategory.Q.obj (K⟦n⟧)) ≫ (G.map q)⟦(1 : ℤ)⟧' ≫
        ((G.commShiftIso n).hom.app (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧' := by
      rw [τ.naturality_assoc]
    _ = eF.hom.app (K⟦n⟧) ≫ τ₀.app (K⟦n⟧) ≫
        ((B.commShiftIso n).hom.app K)⟦(1 : ℤ)⟧' ≫
          ((eG.inv.app K)⟦n⟧')⟦(1 : ℤ)⟧' := by
      rw [derivedVertexBoundary_app_Q]
      simp only [Category.assoc, ← Functor.map_comp_assoc]
      rw [← hGq]
      simp only [Functor.map_comp, Category.assoc]
    _ = n.negOnePow • eF.hom.app (K⟦n⟧) ≫ (A.commShiftIso n).hom.app K ≫
        (τ₀.app K)⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (B.obj K) ≫
          ((eG.inv.app K)⟦n⟧')⟦(1 : ℤ)⟧' := by
      rw [reassoc_of% h₀]
      simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
    _ = n.negOnePow • ((DerivedCategory.Q ⋙ F).commShiftIso n).hom.app K ≫
        (eF.hom.app K)⟦n⟧' ≫ (τ₀.app K)⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (B.obj K) ≫
          ((eG.inv.app K)⟦n⟧')⟦(1 : ℤ)⟧' := by
      simp only [Linear.units_smul_comp, Category.assoc]
      rw [← reassoc_of% hF]
    _ = n.negOnePow • ((DerivedCategory.Q ⋙ F).commShiftIso n).hom.app K ≫
        (eF.hom.app K)⟦n⟧' ≫ (τ₀.app K)⟦n⟧' ≫
          ((eG.inv.app K)⟦(1 : ℤ)⟧')⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app
          (G.obj (DerivedCategory.Q.obj K)) := by
      rw [← hcomm]
    _ = n.negOnePow • ((DerivedCategory.Q ⋙ F).commShiftIso n).hom.app K ≫
        (τ.app (DerivedCategory.Q.obj K))⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app
          (G.obj (DerivedCategory.Q.obj K)) := by
      rw [derivedVertexBoundary_app_Q]
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [Functor.commShiftIso_comp_hom_app]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]

private def derivedVertexBoundary_shiftLeft (n : ℤ) :
    shiftFunctor (DerivedCategory C) n ⋙ (source C).mapDerivedCategory ⟶
      ((target C).mapDerivedCategory ⋙ shiftFunctor (DerivedCategory (Diagrams C)) n) ⋙
        shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ) :=
  Functor.whiskerLeft (shiftFunctor (DerivedCategory C) n) (derivedVertexBoundary C) ≫
    (Functor.associator (shiftFunctor (DerivedCategory C) n) (target C).mapDerivedCategory
      (shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))).inv ≫
    Functor.whiskerRight ((target C).mapDerivedCategory.commShiftIso n).hom
      (shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))

private def derivedVertexBoundary_shiftRight (n : ℤ) :
    shiftFunctor (DerivedCategory C) n ⋙ (source C).mapDerivedCategory ⟶
      ((target C).mapDerivedCategory ⋙ shiftFunctor (DerivedCategory (Diagrams C)) n) ⋙
        shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ) :=
  n.negOnePow •
    (((source C).mapDerivedCategory.commShiftIso n).hom ≫
      Functor.whiskerRight (derivedVertexBoundary C) (shiftFunctor (DerivedCategory (Diagrams C)) n) ≫
      (Functor.associator (target C).mapDerivedCategory
        (shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))
        (shiftFunctor (DerivedCategory (Diagrams C)) n)).hom ≫
      Functor.whiskerLeft (target C).mapDerivedCategory
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom ≫
      (Functor.associator (target C).mapDerivedCategory
        (shiftFunctor (DerivedCategory (Diagrams C)) n)
        (shiftFunctor (DerivedCategory (Diagrams C)) (1 : ℤ))).inv)

private theorem derivedVertexBoundary_shift_transformation (n : ℤ) :
    derivedVertexBoundary_shiftLeft C n = derivedVertexBoundary_shiftRight C n := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
  intro K
  simpa only [derivedVertexBoundary_shiftLeft, derivedVertexBoundary_shiftRight,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id, Units.smul_def, NatTrans.app_zsmul,
    Linear.smul_comp, Linear.comp_smul, Category.assoc] using
      derivedVertexBoundary_shift_Q C K n

private theorem derivedVertexBoundary_shift (X : DerivedCategory C) (n : ℤ) :
    (derivedVertexBoundary C).app (X⟦n⟧) ≫
        (((target C).mapDerivedCategory.commShiftIso n).hom.app X)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((source C).mapDerivedCategory.commShiftIso n).hom.app X ≫
        ((derivedVertexBoundary C).app X)⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app
          ((target C).mapDerivedCategory.obj X) := by
  have h := congr_app (derivedVertexBoundary_shift_transformation C n) X
  simpa only [derivedVertexBoundary_shiftLeft, derivedVertexBoundary_shiftRight,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id, Units.smul_def, NatTrans.app_zsmul,
    Linear.smul_comp, Linear.comp_smul, Category.assoc] using h

private theorem derivedVertexBoundary_app_single [HasExt.{e'} (Diagrams C)]
    (B : C) :
    (derivedVertexBoundary C).app ((DerivedCategory.singleFunctor C 0).obj B) =
      ((source C).mapDerivedCategorySingleFunctor 0).hom.app B ≫
        (sequence_shortExact C B).extClass.hom ≫
          (((target C).mapDerivedCategorySingleFunctor 0).inv.app B)⟦(1 : ℤ)⟧' := by
  rw [← DerivedCategory.Q_obj_single_obj, derivedVertexBoundary_app_Q]
  have hnat := DerivedCategory.triangleOfSESδ_naturality
    (sequenceComplex_shortExact C ((CochainComplex.singleFunctor C 0).obj B))
    ((sequence_shortExact C B).map_of_exact (CochainComplex.singleFunctor (Diagrams C) 0))
    (sequenceComplexSingleMap C B)
  have hclass : DerivedCategory.triangleOfSESδ
      ((sequence_shortExact C B).map_of_exact (CochainComplex.singleFunctor (Diagrams C) 0)) =
        (sequence_shortExact C B).extClass.hom := by
    exact (sequence_shortExact C B).extClass_hom.symm
  rw [← cancel_mono
    ((((target C).mapDerivedCategorySingleFunctor 0).hom.app B)⟦(1 : ℤ)⟧')]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    Functor.map_id, Category.comp_id]
  rw [Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
    ← Category.assoc, hnat, Category.assoc, hclass,
    ← Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem vertexBoundary_shiftedMap {X Y : DerivedCategory C}
    (n : ℤ) (β : ShiftedHom X Y n) :
    (β.map (source C).mapDerivedCategory).comp ((derivedVertexBoundary C).app Y)
        (add_comm 1 n) =
      n.negOnePow • ((derivedVertexBoundary C).app X).comp
        (β.map (target C).mapDerivedCategory) rfl := by
  let F := (source C).mapDerivedCategory
  let G := (target C).mapDerivedCategory
  let τ := derivedVertexBoundary C
  have hs := derivedVertexBoundary_shift C Y n
  have hc : (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (G.obj Y) ≫
      (shiftFunctorAdd' (DerivedCategory (Diagrams C)) n 1 (n + 1) rfl).inv.app (G.obj Y) =
        (shiftFunctorAdd' (DerivedCategory (Diagrams C)) 1 n (n + 1)
          (add_comm 1 n)).inv.app (G.obj Y) := by
    rw [shiftFunctorComm_eq _ 1 n (n + 1) (add_comm 1 n)]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h : (τ.app X).comp (β.map G) rfl =
      n.negOnePow • (β.map F).comp (τ.app Y) (add_comm 1 n) := by
    dsimp only [ShiftedHom.comp, ShiftedHom.map]
    calc
      _ = F.map β ≫ τ.app (Y⟦n⟧) ≫
          ((G.commShiftIso n).hom.app Y)⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' (DerivedCategory (Diagrams C)) n 1 (n + 1) rfl).inv.app
            (G.obj Y) := by
        rw [Functor.map_comp, ← τ.naturality_assoc]
      _ = F.map β ≫ n.negOnePow • (F.commShiftIso n).hom.app Y ≫
          (τ.app Y)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory (Diagrams C)) 1 n).hom.app (G.obj Y) ≫
          (shiftFunctorAdd' (DerivedCategory (Diagrams C)) n 1 (n + 1) rfl).inv.app
            (G.obj Y) := by
        rw [reassoc_of% hs]
      _ = _ := by
        rw [hc]
        simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  calc
    _ = n.negOnePow • (n.negOnePow • (β.map F).comp (τ.app Y) (add_comm 1 n)) := by
      simp only [smul_smul, Int.units_mul_self, one_smul]
    _ = _ := congrArg (fun z => n.negOnePow • z) h.symm

private theorem singletonIso_comp
    {K₁ K₂ K₃ L₁ L₂ L₃ : DerivedCategory (Diagrams C)}
    (e₁ : K₁ ≅ L₁) (e₂ : K₂ ≅ L₂) (e₃ : K₃ ≅ L₃)
    {a b c : ℤ} (f : ShiftedHom K₁ K₂ a) (g : ShiftedHom K₂ K₃ b) (h : b + a = c) :
    (e₁.inv ≫ f ≫ e₂.hom⟦a⟧').comp (e₂.inv ≫ g ≫ e₃.hom⟦b⟧') h =
      e₁.inv ≫ f.comp g h ≫ e₃.hom⟦c⟧' := by
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, e₂.hom_inv_id, Functor.map_id, Category.id_comp]
  rw [(shiftFunctorAdd' (DerivedCategory (Diagrams C)) b a c h).inv.naturality]

private theorem singletonBoundary_normalized [HasExt.{e'} (Diagrams C)] (B : C) :
    ((source C).mapDerivedCategorySingleFunctor 0).inv.app B ≫
        (derivedVertexBoundary C).app ((DerivedCategory.singleFunctor C 0).obj B) ≫
          (((target C).mapDerivedCategorySingleFunctor 0).hom.app B)⟦(1 : ℤ)⟧' =
      (sequence_shortExact C B).extClass.hom := by
  rw [derivedVertexBoundary_app_single]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.map_id, Category.comp_id]

end VertexBoundary

section GradedExt

open Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{e} C] [HasExt.{e'} (Diagrams C)]

private theorem sourceAdjunction_identity (A : C) :
    (evalSourceAdjunction C).extEquiv (Ext.mk₀ (𝟙 A)) =
      Ext.mk₀ (𝟙 ((source C).obj A)) := by
  rw [Adjunction.extEquiv_mk₀]
  simp only [evalSourceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  congr 1
  apply ComposableArrows.hom_ext₁
  · rfl
  · exact (isZero_zero C).eq_of_tgt _ _

private theorem sourceInflation_coordinate (A B : C) (n : ℕ) (β : Ext.{e} A B n) :
    baseSourceExtEquiv A B n β = β.mapExactFunctor (source C) := by
  change (evalSourceAdjunction C).extEquiv β = β.mapExactFunctor (source C)
  have h := (evalSourceAdjunction C).extEquiv_naturality_right
    (X := (source C).obj A) (Ext.mk₀ (𝟙 A)) β (zero_add n)
  simpa only [Ext.mk₀_id_comp, sourceAdjunction_identity, Ext.mk₀_id_comp] using h

/-- For any base Ext class of degree `n`, right composition with the vertex
extension at its target equals `n.negOnePow` times left composition with the
vertex extension at its source. Both products use native Ext composition and
the actual exact vertex functor maps. No injectivity or projectivity premise
is required. -/
theorem vertex_extClass_graded_comm (A B : C) (n : ℕ) (β : Ext.{e} A B n) :
    (β.mapExactFunctor (source C)).comp (sequence_shortExact C B).extClass rfl =
      (n : ℤ).negOnePow • (sequence_shortExact C A).extClass.comp
        (β.mapExactFunctor (target C)) (Nat.add_comm 1 n) := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard (Diagrams C)
  let X := (DerivedCategory.singleFunctor C 0).obj A
  let Y := (DerivedCategory.singleFunctor C 0).obj B
  let sA := ((source C).mapDerivedCategorySingleFunctor 0).app A
  let sB := ((source C).mapDerivedCategorySingleFunctor 0).app B
  let tA := ((target C).mapDerivedCategorySingleFunctor 0).app A
  let tB := ((target C).mapDerivedCategorySingleFunctor 0).app B
  let βF := β.hom.map (source C).mapDerivedCategory
  let βG := β.hom.map (target C).mapDerivedCategory
  let τA := (derivedVertexBoundary C).app X
  let τB := (derivedVertexBoundary C).app Y
  have h := vertexBoundary_shiftedMap C (n : ℤ) β.hom
  have hconj := congrArg
    (fun z => sA.inv ≫ z ≫ tB.hom⟦((n : ℤ) + 1)⟧') h
  have hleft : (sA.inv ≫ βF ≫ sB.hom⟦(n : ℤ)⟧').comp
      (sB.inv ≫ τB ≫ tB.hom⟦(1 : ℤ)⟧') (add_comm 1 (n : ℤ)) =
        sA.inv ≫ βF.comp τB (add_comm 1 (n : ℤ)) ≫ tB.hom⟦((n : ℤ) + 1)⟧' :=
    singletonIso_comp C sA sB tB βF τB _
  have hright : (sA.inv ≫ τA ≫ tA.hom⟦(1 : ℤ)⟧').comp
      (tA.inv ≫ βG ≫ tB.hom⟦(n : ℤ)⟧') rfl =
        sA.inv ≫ τA.comp βG rfl ≫ tB.hom⟦((n : ℤ) + 1)⟧' :=
    singletonIso_comp C sA tA tB τA βG _
  have hsource : (β.mapExactFunctor (source C)).hom =
      sA.inv ≫ βF ≫ sB.hom⟦(n : ℤ)⟧' := Ext.mapExactFunctor_hom _ β
  have htarget : (β.mapExactFunctor (target C)).hom =
      tA.inv ≫ βG ≫ tB.hom⟦(n : ℤ)⟧' := Ext.mapExactFunctor_hom _ β
  have hA : sA.inv ≫ τA ≫ tA.hom⟦(1 : ℤ)⟧' =
      (sequence_shortExact C A).extClass.hom := singletonBoundary_normalized C A
  have hB : sB.inv ≫ τB ≫ tB.hom⟦(1 : ℤ)⟧' =
      (sequence_shortExact C B).extClass.hom := singletonBoundary_normalized C B
  simp only [Linear.comp_units_smul, Linear.units_smul_comp] at hconj
  rw [← hleft, ← hright, ← hsource, ← htarget, hA, hB] at hconj
  apply Ext.ext
  have hscalar : ((n : ℤ).negOnePow •
      (sequence_shortExact C A).extClass.comp (β.mapExactFunctor (target C))
        (Nat.add_comm 1 n)).hom =
      (n : ℤ).negOnePow •
        ((sequence_shortExact C A).extClass.comp (β.mapExactFunctor (target C))
          (Nat.add_comm 1 n)).hom := by
    simpa only [Units.smul_def] using
      Ext.smul_hom ((sequence_shortExact C A).extClass.comp
        (β.mapExactFunctor (target C)) (Nat.add_comm 1 n))
        ((n : ℤ).negOnePow : ℤ)
  rw [hscalar, Ext.comp_hom, Ext.comp_hom]
  simpa only [Nat.cast_add, Nat.cast_one] using hconj

/-- The canonical positive vertex coordinate sends the actual Yoneda product
of the vertex extension with a target-inflated degree-`n` class to
`n.negOnePow • β`. The sign comes from the native shifted short exact sequence
boundary. The equivalence and product are the previously constructed maps. -/
theorem degreeShiftEquiv_vertexYonedaProduct (A B : C) (n : ℕ) (β : Ext.{e} A B n) :
    degreeShiftEquiv A B n (vertexYonedaProduct A B n β) = (n : ℤ).negOnePow • β := by
  let E := degreeShiftEquiv A B n
  let u := (n : ℤ).negOnePow
  have hinv : E.symm β = u • vertexYonedaProduct A B n β := by
    rw [degreeShiftEquiv_symm_apply, sourceInflation_coordinate, vertex_extClass_graded_comm]
    rfl
  have hE : u • E (vertexYonedaProduct A B n β) = β := by
    calc
      _ = E (u • vertexYonedaProduct A B n β) := by
        change u • (degreeShiftLinearEquiv ℤ A B n) (vertexYonedaProduct A B n β) =
          (degreeShiftLinearEquiv ℤ A B n) (u • vertexYonedaProduct A B n β)
        simpa only [Units.smul_def] using
          ((degreeShiftLinearEquiv ℤ A B n).map_smul (u : ℤ)
            (vertexYonedaProduct A B n β)).symm
      _ = E (E.symm β) := congrArg E hinv.symm
      _ = β := E.apply_symm_apply β
  calc
    _ = u • (u • E (vertexYonedaProduct A B n β)) := by
      simp only [smul_smul, Int.units_mul_self, one_smul]
    _ = _ := congrArg (fun z => u • z) hE

end GradedExt

end CategoryTheory.ArrowVertex
