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

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Naturality of full pseudofunctor composition comparisons

Both-variable naturality holds for arbitrary supplied two-cells. Its
transported source form retains the prescribed composite images. The
invertible-cell form reuses that same full naturality theorem.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {D : Type u₁} [Bicategory.{w₁, v₁} D]
  {E : Type u₂} [Bicategory.{w₂, v₂} E] (P : Pseudofunctor D E)

/-- The given composition comparison is natural at two arbitrary supplied 2-cells. -/
theorem mapComp_naturality_both {a b c : D}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (alpha : f ⟶ f') (beta : g ⟶ g') :
    P.map₂ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ (P.mapComp f' g').hom =
      (P.mapComp f g).hom ≫ (P.map₂ alpha ▷ P.map g) ≫
        (P.map f' ◁ P.map₂ beta) := by
  have hRight : P.map₂ (f' ◁ beta) ≫ (P.mapComp f' g').hom =
      (P.mapComp f' g).hom ≫ (P.map f' ◁ P.map₂ beta) :=
    P.toOplax.mapComp_naturality_right f' beta
  have hLeft : P.map₂ (alpha ▷ g) ≫ (P.mapComp f' g).hom =
      (P.mapComp f g).hom ≫ (P.map₂ alpha ▷ P.map g) :=
    P.toOplax.mapComp_naturality_left alpha g
  rw [PrelaxFunctor.map₂_comp, Category.assoc, hRight,
    ← Category.assoc, hLeft, Category.assoc]

/-- For prescribed composites `hs : f ≫ g = p` and `hs' : f' ≫ g' = p'`,
`P.map₂ (eqToHom hs.symm ≫ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ eqToHom hs') ≫
(P.mapComp' f' g' p' hs').hom` equals
`(P.mapComp' f g p hs).hom ≫ (P.map₂ alpha ▷ P.map g) ≫ (P.map f' ◁ P.map₂ beta)`. -/
theorem mapComp'_naturality_both {a b c : D}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (alpha : f ⟶ f') (beta : g ⟶ g')
    (p : a ⟶ c) (p' : a ⟶ c) (hs : f ≫ g = p) (hs' : f' ≫ g' = p') :
    P.map₂ (eqToHom hs.symm ≫ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ eqToHom hs') ≫
        (P.mapComp' f' g' p' hs').hom =
      (P.mapComp' f g p hs).hom ≫ (P.map₂ alpha ▷ P.map g) ≫
        (P.map f' ◁ P.map₂ beta) := by
  change P.map₂ (eqToHom hs.symm ≫ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ eqToHom hs') ≫
      (P.map₂ (eqToHom hs'.symm) ≫ (P.mapComp f' g').hom) =
    (P.map₂ (eqToHom hs.symm) ≫ (P.mapComp f g).hom) ≫
      (P.map₂ alpha ▷ P.map g) ≫ (P.map f' ◁ P.map₂ beta)
  have hMap : P.map₂ (eqToHom hs.symm ≫ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ eqToHom hs') =
      P.map₂ (eqToHom hs.symm) ≫ P.map₂ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫
        P.map₂ (eqToHom hs') := by
    rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  rw [hMap]
  simp only [PrelaxFunctor.map₂_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [P.mapComp_naturality_both alpha beta]

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.mapComp_naturality_both
#print axioms CategoryTheory.Pseudofunctor.mapComp'_naturality_both

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped CategoryTheory.Bicategory

universe u₁ u₂ w₁ w₂ v₁ v₂

/-- The compositor is natural with respect to both supplied invertible 2-cells. -/
theorem mapComp_iso_naturality
    {A₀ : Type u₁} [Bicategory.{w₁, v₁} A₀]
    {B₀ : Type u₂} [Bicategory.{w₂, v₂} B₀]
    (K : Pseudofunctor A₀ B₀) {a b c : A₀}
    {u u' : a ⟶ b} {v v' : b ⟶ c} (E : u ≅ u') (D : v ≅ v') :
    K.map₂Iso (Bicategory.whiskerRightIso E v ≪≫
        Bicategory.whiskerLeftIso u' D) ≪≫ K.mapComp u' v' =
      K.mapComp u v ≪≫
        Bicategory.whiskerRightIso (K.map₂Iso E) (K.map v) ≪≫
          Bicategory.whiskerLeftIso (K.map u') (K.map₂Iso D) := by
  apply Iso.ext
  change K.map₂ ((E.hom ▷ v) ≫ (u' ◁ D.hom)) ≫ (K.mapComp u' v').hom =
    (K.mapComp u v).hom ≫ (K.map₂ E.hom ▷ K.map v) ≫ (K.map u' ◁ K.map₂ D.hom)
  exact K.mapComp_naturality_both E.hom D.hom

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.mapComp_iso_naturality
