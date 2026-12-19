/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiber
public import MathlibExt.Algebra.Homology.Embedding.ExtendFunctorMapCoordinates
public import MathlibExt.Algebra.Homology.HomotopyCofiberCoefficientNaturality

/-!
# Coefficient compatibility of extended homotopy cofibers

For an incoming-closed embedding, the native coefficient and extension
comparisons of homotopy cofibers agree. One path first identifies the
two extended coefficient arrows, then applies the coefficient comparison
and the original cofiber-extension comparison. The other path first
extends the cofiber of the mapped arrow, then uses the mapped original
cofiber comparison and the coefficient/extension identification.

The comparison of arrows is constructed from the original zero-preserving
coefficient/extension isomorphism. The ambient predecessor witness defines
its native cofiber map. Retained source and target inclusions determine
the equality; outside the embedding image the source cofiber terms vanish.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' uC vC uD vD

namespace HomologicalComplex.homotopyCofiber

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasBinaryBiproducts D]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  {K L : HomologicalComplex C c} (φ : K ⟶ L)
  (F : C ⥤ D) [F.Additive] (e : c.Embedding c') [e.IsTruncLE]

/-- The original coefficient/extension comparison identifies the actual
extended coefficient arrow with the coefficient image of the extended arrow. -/
noncomputable def coefficientExtensionArrowIso :
    Arrow.mk (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) ≅
      Arrow.mk ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e)) :=
  ((Functor.mapArrowFunctor _ _).mapIso (F.mapHomologicalComplexExtendIso e)).app (Arrow.mk φ)

@[reassoc]
private lemma inr_mapHomologicalComplexObjIso_inv :
    inr ((F.mapHomologicalComplex c).map φ) ≫ (mapHomologicalComplexObjIso φ F).inv =
      (F.mapHomologicalComplex c).map (inr φ) := by
  calc
    _ = ((F.mapHomologicalComplex c).map (inr φ) ≫
        (mapHomologicalComplexObjIso φ F).hom) ≫ (mapHomologicalComplexObjIso φ F).inv :=
      congrArg (fun f => f ≫ (mapHomologicalComplexObjIso φ F).inv)
        (inr_mapHomologicalComplexObjIso_hom φ F).symm
    _ = _ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
private lemma extendXIso_inv_canonicalExtendIso_hom_f
    (M : HomologicalComplex C c) {i : ι} {i' : ι'} (h : e.f i = i') :
    (((F.mapHomologicalComplex c).obj M).extendXIso e h).inv ≫
        ((F.mapHomologicalComplexExtendIso e).app M).hom.f i' =
      F.map ((M.extendXIso e h).inv) := by
  have hF : ((F.mapHomologicalComplexExtendIso e).hom.app M).f i' ≫
      F.map ((M.extendXIso e h).hom) =
    (((F.mapHomologicalComplex c).obj M).extendXIso e h).hom :=
    F.mapHomologicalComplexExtendIso_hom_app_f e M i i' h
  apply (cancel_mono (F.map ((M.extendXIso e h).hom))).1
  calc
    _ = (((F.mapHomologicalComplex c).obj M).extendXIso e h).inv ≫
        (((F.mapHomologicalComplex c).obj M).extendXIso e h).hom := by
      simpa only [Category.assoc] using
        congrArg (fun f =>
          (((F.mapHomologicalComplex c).obj M).extendXIso e h).inv ≫ f) hF
    _ = 𝟙 _ := (((F.mapHomologicalComplex c).obj M).extendXIso e h).inv_hom_id
    _ = _ := by rw [← F.map_comp, (M.extendXIso e h).inv_hom_id, F.map_id]

@[reassoc]
private lemma extendXIso_inv_extendMap_f
    {X Y : HomologicalComplex D c} (f : X ⟶ Y) (i : ι) :
    (X.extendXIso e rfl).inv ≫ (HomologicalComplex.extendMap f e).f (e.f i) =
      f.f i ≫ (Y.extendXIso e rfl).inv := by
  rw [HomologicalComplex.extendMap_f f e rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The coefficient and incoming-closed extension comparisons of cofibers
form a commuting square through their actual arrow comparison. -/
theorem extendIso_coefficient_comparison
    (hc' : ∀ j : ι', ∃ i, c'.Rel i j) :
    mapArrowHom
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
        ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e)) hc'
        (coefficientExtensionArrowIso φ F e).hom ≫
        (mapHomologicalComplexObjIso (HomologicalComplex.extendMap φ e) F).inv ≫
        (F.mapHomologicalComplex c').map ((extendIso φ e).hom) =
      (extendIso ((F.mapHomologicalComplex c).map φ) e).hom ≫
        HomologicalComplex.extendMap ((mapHomologicalComplexObjIso φ F).inv) e ≫
        ((F.mapHomologicalComplexExtendIso e).app (homotopyCofiber φ)).hom := by
  let a := coefficientExtensionArrowIso φ F e
  let A := mapArrowHom
      (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
      ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e)) hc' a.hom ≫
      (mapHomologicalComplexObjIso (HomologicalComplex.extendMap φ e) F).inv ≫
      (F.mapHomologicalComplex c').map ((extendIso φ e).hom)
  let B := (extendIso ((F.mapHomologicalComplex c).map φ) e).hom ≫
      HomologicalComplex.extendMap ((mapHomologicalComplexObjIso φ F).inv) e ≫
      ((F.mapHomologicalComplexExtendIso e).app (homotopyCofiber φ)).hom
  change A = B
  have haL : a.hom.left = ((F.mapHomologicalComplexExtendIso e).app K).hom := rfl
  have haR : a.hom.right = ((F.mapHomologicalComplexExtendIso e).app L).hom := rfl
  have htarget :
      inr (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) ≫ A =
        inr (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) ≫ B := by
    calc
      _ = ((F.mapHomologicalComplexExtendIso e).app L).hom ≫
          (F.mapHomologicalComplex c').map (inr (HomologicalComplex.extendMap φ e)) ≫
          (F.mapHomologicalComplex c').map ((extendIso φ e).hom) := by
        dsimp only [A]
        rw [inr_mapArrowHom_assoc, haR]
        rw [inr_mapHomologicalComplexObjIso_inv_assoc]
      _ = ((F.mapHomologicalComplexExtendIso e).app L).hom ≫
          (F.mapHomologicalComplex c').map
            (inr (HomologicalComplex.extendMap φ e) ≫ (extendIso φ e).hom) := by
        rw [(F.mapHomologicalComplex c').map_comp]
      _ = ((F.mapHomologicalComplexExtendIso e).app L).hom ≫
          (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap (inr φ) e) :=
        congrArg (fun f => ((F.mapHomologicalComplexExtendIso e).app L).hom ≫
          (F.mapHomologicalComplex c').map f) (inr_extendIso_hom φ e)
      _ = HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map (inr φ)) e ≫
          ((F.mapHomologicalComplexExtendIso e).app (homotopyCofiber φ)).hom :=
        ((F.mapHomologicalComplexExtendIso e).hom.naturality (inr φ)).symm
      _ = HomologicalComplex.extendMap
          (inr ((F.mapHomologicalComplex c).map φ) ≫
            (mapHomologicalComplexObjIso φ F).inv) e ≫
          ((F.mapHomologicalComplexExtendIso e).app (homotopyCofiber φ)).hom :=
        congrArg (fun f => HomologicalComplex.extendMap f e ≫
          ((F.mapHomologicalComplexExtendIso e).app (homotopyCofiber φ)).hom)
          (inr_mapHomologicalComplexObjIso_inv φ F).symm
      _ = _ := by
        dsimp only [B]
        rw [HomologicalComplex.extendMap_comp, Category.assoc, inr_extendIso_hom_assoc]
  have hsource (j k : ι) (hjk : c.Rel j k) :
      inlX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
          (e.f k) (e.f j) (e.rel hjk) ≫ A.f (e.f j) =
        inlX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
          (e.f k) (e.f j) (e.rel hjk) ≫ B.f (e.f j) := by
    have hA :
        inlX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
            (e.f k) (e.f j) (e.rel hjk) ≫ A.f (e.f j) =
          (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom ≫
            F.map (inlX φ k j hjk) ≫
              F.map (((homotopyCofiber φ).extendXIso e rfl).inv) := by
      change inlX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
          (e.f k) (e.f j) (e.rel hjk) ≫
          (mapArrowHom
            (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
            ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e))
            hc' a.hom).f (e.f j) ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.extendMap φ e) F (e.f j)).inv ≫
          F.map ((extendIso φ e).hom.f (e.f j)) = _
      rw [inlX_mapArrowHom_assoc, haL]
      rw [inlX_mapHomologicalComplexObjXIso_inv_assoc]
      rw [← F.map_comp, inlX_extendIso_hom_f]
      have hFK := F.mapHomologicalComplexExtendIso_hom_app_f e K k (e.f k) rfl
      simpa only [F.map_comp, Category.assoc] using
        congrArg (fun f => f ≫ F.map (inlX φ k j hjk) ≫
          F.map (((homotopyCofiber φ).extendXIso e rfl).inv)) hFK
    have hB :
        inlX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
            (e.f k) (e.f j) (e.rel hjk) ≫ B.f (e.f j) =
          (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom ≫
            F.map (inlX φ k j hjk) ≫
              F.map (((homotopyCofiber φ).extendXIso e rfl).inv) := by
      dsimp only [B]
      simp only [comp_f, Category.assoc]
      rw [inlX_extendIso_hom_f_assoc]
      rw [extendXIso_inv_extendMap_f_assoc]
      rw [extendXIso_inv_canonicalExtendIso_hom_f_assoc]
      rw [mapHomologicalComplexObjIso_inv_f,
        inlX_mapHomologicalComplexObjXIso_inv_assoc]
    exact hA.trans hB.symm
  ext n
  by_cases hn : ∃ j, e.f j = n
  · obtain ⟨j, rfl⟩ := hn
    have ht :
        inrX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) (e.f j) ≫
          A.f (e.f j) =
        inrX (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) (e.f j) ≫
          B.f (e.f j) := by
      simpa only [comp_f, inr_f] using congrArg (fun f => f.f (e.f j)) htarget
    by_cases hj : c'.Rel (e.f j) (c'.next (e.f j))
    · apply ext_from_X
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
        (c'.next (e.f j)) (e.f j) hj
      · by_cases hk : ∃ k, e.f k = c'.next (e.f j)
        · obtain ⟨k, hk⟩ := hk
          have hjk : c.Rel j k := (e.rel_iff j k).mp (by simpa only [hk] using hj)
          simpa only [hk] using hsource j k hjk
        · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e
            (c'.next (e.f j)) (fun k h => hk ⟨k, h⟩)).eq_of_src _ _
      · exact ht
    · exact ext_from_X'
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)
        (e.f j) hj ht
  · have hnone : ∀ j, e.f j ≠ n := fun j h => hn ⟨j, h⟩
    have hz : IsZero
        ((homotopyCofiber
          (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e)).X n) := by
      refine isZero_X
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e) n
        (((F.mapHomologicalComplex c).obj L).isZero_extend_X e n hnone) ?_
      intro k hnk
      exact ((F.mapHomologicalComplex c).obj K).isZero_extend_X e k
        (not_mem_of_rel_of_not_mem_source e hnk hnone)
    exact hz.eq_of_src _ _

end HomologicalComplex.homotopyCofiber
