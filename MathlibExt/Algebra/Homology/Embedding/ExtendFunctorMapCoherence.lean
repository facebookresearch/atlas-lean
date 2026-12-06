/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Coefficient coherence of extension by zero

The canonical coefficient/extension comparison commutes with arbitrary
coefficient transformations. Its comparisons for composite coefficient
functors agree with successive comparisons, and its identity comparison
is the identity. Retained degrees use the existing public coordinate
formula; outside the embedding image the source is a zero object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe w w' uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (e : c.Embedding c') (K : HomologicalComplex C c)

/-- The canonical extension comparison commutes with every coefficient transformation. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_coefficient_naturality (η : F ⟶ G) :
    extendMap ((η.mapHomologicalComplex c).app K) e ≫
        (G.mapHomologicalComplexExtendIso e).hom.app K =
      (F.mapHomologicalComplexExtendIso e).hom.app K ≫
        (η.mapHomologicalComplex c').app (K.extend e) := by
  ext n
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, rfl⟩ := hn
    apply (cancel_mono (G.map ((K.extendXIso e rfl).hom))).1
    have hF : ((F.mapHomologicalComplexExtendIso e).hom.app K).f (e.f i) ≫
        F.map ((K.extendXIso e rfl).hom) =
      (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom :=
      F.mapHomologicalComplexExtendIso_hom_app_f e K i (e.f i) rfl
    have hG : ((G.mapHomologicalComplexExtendIso e).hom.app K).f (e.f i) ≫
        G.map ((K.extendXIso e rfl).hom) =
      (((G.mapHomologicalComplex c).obj K).extendXIso e rfl).hom :=
      G.mapHomologicalComplexExtendIso_hom_app_f e K i (e.f i) rfl
    simp only [comp_f, Category.assoc]
    change (extendMap ((η.mapHomologicalComplex c).app K) e).f (e.f i) ≫
        (((G.mapHomologicalComplexExtendIso e).hom.app K).f (e.f i) ≫
          G.map ((K.extendXIso e rfl).hom)) =
      ((F.mapHomologicalComplexExtendIso e).hom.app K).f (e.f i) ≫
        η.app ((K.extend e).X (e.f i)) ≫ G.map ((K.extendXIso e rfl).hom)
    calc
      _ = (extendMap ((η.mapHomologicalComplex c).app K) e).f (e.f i) ≫
          (((G.mapHomologicalComplex c).obj K).extendXIso e rfl).hom :=
        congrArg (fun f => (extendMap ((η.mapHomologicalComplex c).app K) e).f (e.f i) ≫ f) hG
      _ = (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom ≫
          η.app (K.X i) := by
        rw [HomologicalComplex.extendMap_f _ e rfl]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = ((F.mapHomologicalComplexExtendIso e).hom.app K).f (e.f i) ≫
          F.map ((K.extendXIso e rfl).hom) ≫ η.app (K.X i) := by
        simpa only [Category.assoc] using
          (congrArg (fun f => f ≫ η.app (K.X i)) hF).symm
      _ = _ := by rw [η.naturality ((K.extendXIso e rfl).hom)]
  · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e n
      (fun i h => hn ⟨i, h⟩)).eq_of_src _ _

/-- The identity coefficient functor has the identity canonical extension comparison. -/
@[simp]
theorem mapHomologicalComplexExtendIso_identity :
    (mapHomologicalComplexExtendIso (𝟭 C) e).hom.app K = 𝟙 (K.extend e) := by
  ext n
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, rfl⟩ := hn
    apply (cancel_mono ((K.extendXIso e rfl).hom)).1
    have h := mapHomologicalComplexExtendIso_hom_app_f (𝟭 C) e K i (e.f i) rfl
    have hX : ((((𝟭 C).mapHomologicalComplex c).obj K).extendXIso e
        (i := i) (i' := e.f i) rfl).hom =
        (K.extendXIso e (i := i) (i' := e.f i) rfl).hom := by rfl
    rw [hX, Functor.id_map] at h
    change ((mapHomologicalComplexExtendIso (𝟭 C) e).hom.app K).f (e.f i) ≫
      (K.extendXIso e rfl).hom = (K.extendXIso e rfl).hom
    exact h
  · exact (K.isZero_extend_X e n (fun i h => hn ⟨i, h⟩)).eq_of_src _ _

section Composition

variable {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E] [HasZeroObject E]
  (H : D ⥤ E) [H.PreservesZeroMorphisms]

/-- The canonical comparison for two coefficient functors is the successive comparison. -/
theorem mapHomologicalComplexExtendIso_comp :
    (mapHomologicalComplexExtendIso (F ⋙ H) e).hom.app K =
      (H.mapHomologicalComplexExtendIso e).hom.app ((F.mapHomologicalComplex c).obj K) ≫
        (H.mapHomologicalComplex c').map ((F.mapHomologicalComplexExtendIso e).hom.app K) := by
  ext n
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, rfl⟩ := hn
    apply (cancel_mono (H.map (F.map ((K.extendXIso e rfl).hom)))).1
    have hF := F.mapHomologicalComplexExtendIso_hom_app_f e K i (e.f i) rfl
    have hH := H.mapHomologicalComplexExtendIso_hom_app_f e
      ((F.mapHomologicalComplex c).obj K) i (e.f i) rfl
    have hFH := mapHomologicalComplexExtendIso_hom_app_f (F ⋙ H) e K i (e.f i) rfl
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc]
    change ((mapHomologicalComplexExtendIso (F ⋙ H) e).hom.app K).f (e.f i) ≫
        H.map (F.map ((K.extendXIso e rfl).hom)) =
      ((H.mapHomologicalComplexExtendIso e).hom.app ((F.mapHomologicalComplex c).obj K)).f
          (e.f i) ≫
        H.map (((F.mapHomologicalComplexExtendIso e).hom.app K).f (e.f i)) ≫
          H.map (F.map ((K.extendXIso e rfl).hom))
    calc
      _ = ((((F ⋙ H).mapHomologicalComplex c).obj K).extendXIso e rfl).hom := hFH
      _ = ((H.mapHomologicalComplexExtendIso e).hom.app
          ((F.mapHomologicalComplex c).obj K)).f (e.f i) ≫
          H.map ((((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom) := hH.symm
      _ = _ := by
        rw [← H.map_comp, hF]
  · exact ((((F ⋙ H).mapHomologicalComplex c).obj K).isZero_extend_X e n
      (fun i h => hn ⟨i, h⟩)).eq_of_src _ _

end Composition

end CategoryTheory.Functor
