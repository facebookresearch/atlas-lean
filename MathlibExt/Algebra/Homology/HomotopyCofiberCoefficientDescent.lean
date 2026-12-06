/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiberCoefficientNaturality

/-!
# Coefficient transport of cofiber descendants

An additive coefficient functor sends a supplied null-homotopy to a
null-homotopy of the mapped composite. The cofiber comparison identifies
the descendant defined by this actual mapped homotopy with the mapped
original descendant. Both projections of the cofiber are retained,
including degrees with no outgoing differential.

Coefficient transformations commute with these descendants through the
actual source, target and homotopy components. No invertibility of the
coefficient transformation or exactness of the coefficient functor is
required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w uC vC uD vD

namespace HomologicalComplex.homotopyCofiber

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L T : HomologicalComplex C c} (φ : K ⟶ L)
  (F : C ⥤ D) [F.Additive]

/-- The coefficient comparison preserves the target projection at every degree. -/
@[reassoc (attr := simp)]
theorem mapHomologicalComplexObjXIso_hom_sndX (i : ι) :
    (mapHomologicalComplexObjXIso φ F i).hom ≫
        sndX ((F.mapHomologicalComplex c).map φ) i = F.map (sndX φ i) := by
  apply mapped_ext_from_X φ F i
  · intro j hij
    calc
      _ = 0 := by
        rw [map_inlX_mapHomologicalComplexObjXIso_hom_assoc, inlX_sndX]
      _ = _ := by
        rw [← F.map_comp, inlX_sndX, F.map_zero]
  · calc
      _ = 𝟙 (F.obj (L.X i)) := by
        rw [map_inrX_mapHomologicalComplexObjXIso_hom_assoc, inrX_sndX]
      _ = _ := by
        rw [← F.map_comp, inrX_sndX, F.map_id]

/-- At related degrees the coefficient comparison preserves the shifted source projection. -/
@[reassoc (attr := simp)]
theorem mapHomologicalComplexObjXIso_hom_fstX (i j : ι) (hij : c.Rel i j) :
    (mapHomologicalComplexObjXIso φ F i).hom ≫
        fstX ((F.mapHomologicalComplex c).map φ) i j hij = F.map (fstX φ i j hij) := by
  obtain rfl := c.next_eq' hij
  apply mapped_ext_from_X φ F i
  · intro j hji
    obtain rfl := c.next_eq' hji
    calc
      _ = 𝟙 (F.obj (K.X (c.next i))) := by
        rw [map_inlX_mapHomologicalComplexObjXIso_hom_assoc, inlX_fstX]
      _ = _ := by
        rw [← F.map_comp, inlX_fstX, F.map_id]
  · calc
      _ = 0 := by
        rw [map_inrX_mapHomologicalComplexObjXIso_hom_assoc, inrX_fstX]
      _ = _ := by
        rw [← F.map_comp, inrX_fstX, F.map_zero]

/-- Map a supplied null-homotopy, identifying the mapped composite and zero
with the actual composite and zero in the target category of complexes. -/
noncomputable def mappedNullHomotopy (α : L ⟶ T)
    (h : _root_.Homotopy (φ ≫ α) 0) :
    _root_.Homotopy
      ((F.mapHomologicalComplex c).map φ ≫ (F.mapHomologicalComplex c).map α) 0 :=
  (_root_.Homotopy.ofEq ((F.mapHomologicalComplex c).map_comp φ α).symm).trans
    ((F.mapHomotopy h).trans (_root_.Homotopy.ofEq
      (show (F.mapHomologicalComplex c).map (0 : K ⟶ T) = 0 from
        (F.mapHomologicalComplex c).map_zero)))

/-- Every original homotopy component is mapped with the same indices. -/
@[simp]
lemma mappedNullHomotopy_hom (α : L ⟶ T)
    (h : _root_.Homotopy (φ ≫ α) 0) (i j : ι) :
    (mappedNullHomotopy φ F α h).hom i j = F.map (h.hom i j) := by
  change (0 : F.obj (K.X i) ⟶ F.obj (T.X j)) +
      (F.map (h.hom i j) + 0) = F.map (h.hom i j)
  simp only [zero_add, add_zero]

/-- Applying a coefficient functor to a cofiber descendant agrees with
the descendant of the mapped arrow, target map and supplied null-homotopy. -/
@[reassoc]
theorem mapHomologicalComplexObjIso_hom_desc (α : L ⟶ T)
    (h : _root_.Homotopy (φ ≫ α) 0) :
    (mapHomologicalComplexObjIso φ F).hom ≫
        desc ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map α) (mappedNullHomotopy φ F α h) =
      (F.mapHomologicalComplex c).map (desc φ α h) := by
  ext i
  change (mapHomologicalComplexObjXIso φ F i).hom ≫
      (desc ((F.mapHomologicalComplex c).map φ)
        ((F.mapHomologicalComplex c).map α) (mappedNullHomotopy φ F α h)).f i =
    F.map ((desc φ α h).f i)
  by_cases hi : c.Rel i (c.next i)
  · rw [desc_f _ _ _ i (c.next i) hi, desc_f _ _ _ i (c.next i) hi]
    simp only [Preadditive.comp_add, Category.assoc, mappedNullHomotopy_hom,
      mapHomologicalComplexObjXIso_hom_fstX_assoc,
      mapHomologicalComplexObjXIso_hom_sndX_assoc, F.map_add, F.map_comp]
  · rw [desc_f' _ _ _ i hi, desc_f' _ _ _ i hi]
    simp only [Category.assoc, mapHomologicalComplexObjXIso_hom_sndX_assoc,
      F.map_comp]

/-- The canonical descendant of every short complex is compatible with
the additive coefficient comparison, without a short-exactness hypothesis. -/
@[reassoc]
theorem mapHomologicalComplexObjIso_hom_descShortComplex
    (S : ShortComplex (HomologicalComplex C c)) :
    (mapHomologicalComplexObjIso S.f F).hom ≫
        descShortComplex (S.map (F.mapHomologicalComplex c)) =
      (F.mapHomologicalComplex c).map (descShortComplex S) := by
  ext i
  change (mapHomologicalComplexObjXIso S.f F i).hom ≫
      (descShortComplex (S.map (F.mapHomologicalComplex c))).f i =
    F.map ((descShortComplex S).f i)
  rw [descShortComplex_f, descShortComplex_f]
  change (mapHomologicalComplexObjXIso S.f F i).hom ≫
      sndX ((F.mapHomologicalComplex c).map S.f) i ≫ F.map (S.g.f i) =
    F.map (sndX S.f i ≫ S.g.f i)
  rw [mapHomologicalComplexObjXIso_hom_sndX_assoc, F.map_comp]

/-- An arbitrary coefficient transformation commutes with the descendants
of the mapped original null-homotopy through its actual third-term component. -/
@[reassoc]
theorem mappedNullHomotopy_desc_coefficient_naturality
    (G : C ⥤ D) [G.Additive] (η : F ⟶ G)
    (α : L ⟶ T) (h : _root_.Homotopy (φ ≫ α) 0)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    mapArrowHom ((F.mapHomologicalComplex c).map φ)
        ((G.mapHomologicalComplex c).map φ) hc
        (((Functor.mapArrowFunctor _ _).map (η.mapHomologicalComplex c)).app
          (Arrow.mk φ)) ≫
        desc ((G.mapHomologicalComplex c).map φ)
          ((G.mapHomologicalComplex c).map α) (mappedNullHomotopy φ G α h) =
      desc ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map α) (mappedNullHomotopy φ F α h) ≫
        (η.mapHomologicalComplex c).app T := by
  apply mapArrowHom_desc_naturality_of_rel hc
  · exact ((η.mapHomologicalComplex c).naturality α).symm
  · intro i j _
    change η.app (K.X i) ≫ (mappedNullHomotopy φ G α h).hom i j =
      (mappedNullHomotopy φ F α h).hom i j ≫ η.app (T.X j)
    rw [mappedNullHomotopy_hom, mappedNullHomotopy_hom]
    exact (η.naturality (h.hom i j)).symm

end HomologicalComplex.homotopyCofiber
