/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Descent to a K-injective complex

A map to a K-injective complex descends across an actual quasi-isomorphism
up to homotopy. The native fully faithful localization on K-injective
targets supplies the map, without requiring the source complexes to be
K-injective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.IsKInjective

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An actual map to a K-injective complex descends across a
quasi-isomorphism, with the original map retained up to homotopy. -/
theorem exists_desc_homotopy {K L J : CochainComplex C ℤ}
    (q : K ⟶ L) [QuasiIso q] (f : K ⟶ J) [J.IsKInjective] :
    ∃ g : L ⟶ J, Nonempty (Homotopy (q ≫ g) f) := by
  letI : HasDerivedCategory C := HasDerivedCategory.standard C
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  haveI : IsIso (DerivedCategory.Q.map q) := by infer_instance
  let a := e.hom.app L ≫ inv (DerivedCategory.Q.map q) ≫
    DerivedCategory.Q.map f ≫ e.inv.app J
  obtain ⟨g, hg⟩ := (Qh_map_bijective (Q.obj L) J).surjective a
  obtain ⟨g, rfl⟩ := Q.map_surjective g
  have hq : DerivedCategory.Qh.map (Q.map q) ≫ e.hom.app L =
      e.hom.app K ≫ DerivedCategory.Q.map q := by
    simpa only [Functor.comp_map] using e.hom.naturality q
  have hf : DerivedCategory.Qh.map (Q.map f) ≫ e.hom.app J =
      e.hom.app K ≫ DerivedCategory.Q.map f := by
    simpa only [Functor.comp_map] using e.hom.naturality f
  have h : DerivedCategory.Qh.map (Q.map (q ≫ g)) =
      DerivedCategory.Qh.map (Q.map f) := by
    rw [Q.map_comp, DerivedCategory.Qh.map_comp, hg]
    change DerivedCategory.Qh.map (Q.map q) ≫
      (e.hom.app L ≫ inv (DerivedCategory.Q.map q) ≫
        DerivedCategory.Q.map f ≫ e.inv.app J) = _
    rw [← CategoryTheory.Category.assoc (obj := DerivedCategory C), hq]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    exact (CategoryTheory.Category.assoc (obj := DerivedCategory C)
      (e.hom.app K) (DerivedCategory.Q.map f) (e.inv.app J)).symm.trans
        ((congrArg (fun m ↦ m ≫ e.inv.app J) hf).symm.trans
          ((CategoryTheory.Category.assoc (obj := DerivedCategory C)
            (DerivedCategory.Qh.map (Q.map f)) (e.hom.app J) (e.inv.app J)).trans
              ((congrArg (fun m ↦ DerivedCategory.Qh.map (Q.map f) ≫ m)
                (e.hom_inv_id_app J)).trans
                  (Category.comp_id (DerivedCategory.Qh.map (Q.map f))))))
  refine ⟨g, ⟨HomotopyCategory.homotopyOfEq (q ≫ g) f ?_⟩⟩
  exact (Qh_map_bijective (Q.obj K) J).injective h

end CochainComplex.IsKInjective
