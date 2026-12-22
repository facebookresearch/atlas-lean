/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopySquare
public import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone

/-!
# Comparison with the integer mapping-cone maps

The arbitrary-shape maps specialize to the existing native strict-square
and homotopy-square mapping-cone maps on integer cochain complexes. The
comparison preserves the source, target and specified homotopy blocks.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {F G F' G' : CochainComplex C ℤ} {φ : F ⟶ G} {ψ : F' ⟶ G'}

/-- The strict arbitrary-shape map is precisely the canonical integer
mapping-cone map on its actual source and target maps. -/
theorem mapArrowHomAnyShape_up_eq_mappingCone_map (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapArrowHomAnyShape a = CochainComplex.mappingCone.map φ ψ a.left a.right a.w.symm := by
  rw [mapArrowHomAnyShape_eq_mapArrowHom (fun j : ℤ => ⟨j - 1, by simp⟩),
    mapArrowHom_eq_mappingCone_map]

/-- The general homotopy-square map retains exactly the native integer
mapping-cone map associated to that same specified homotopy. -/
theorem mapOfHomotopyAnyShape_up_eq_mappingCone_mapOfHomotopy
    {a : F ⟶ F'} {b : G ⟶ G'} (H : Homotopy (φ ≫ b) (a ≫ ψ)) :
    mapOfHomotopyAnyShape H = CochainComplex.mappingCone.mapOfHomotopy H := by
  ext n
  apply CochainComplex.mappingCone.ext_from φ (n + 1) n rfl
  · change inlX φ (n + 1) n rfl ≫ (mapOfHomotopyAnyShape H).f n =
      (CochainComplex.mappingCone.inl φ).v (n + 1) n (by simp) ≫
        (CochainComplex.mappingCone.mapOfHomotopy H).f n
    rw [inlX_mapOfHomotopyAnyShape_f, CochainComplex.mappingCone.mapOfHomotopy,
      CochainComplex.mappingCone.inl_v_desc_f]
    simp only [Cochain.equivHomotopy, Cochain.add_v,
      Cochain.comp_v _ _ (zero_add (-1 : ℤ)) (n + 1) (n + 1) n (add_zero _) (by simp),
      Cochain.comp_v _ _ (add_zero (-1 : ℤ)) (n + 1) n n (by simp) (add_zero _),
      Cochain.ofHom_v, Cochain.ofHomotopy, Cochain.mk_v,
      CochainComplex.mappingCone.inl, CochainComplex.mappingCone.inr]
  · change inrX φ n ≫ (mapOfHomotopyAnyShape H).f n =
      (CochainComplex.mappingCone.inr φ).f n ≫
        (CochainComplex.mappingCone.mapOfHomotopy H).f n
    rw [inrX_mapOfHomotopyAnyShape_f, CochainComplex.mappingCone.mapOfHomotopy,
      CochainComplex.mappingCone.inr_f_desc_f]
    rfl

end HomologicalComplex.homotopyCofiber
