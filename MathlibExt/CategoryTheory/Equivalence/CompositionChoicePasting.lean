/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Whiskering

/-!
# Horizontal pasting of actual natural inverse-choice comparisons

The source and target comparisons are specified actual natural isomorphisms.
Naturality makes nested choice changes coherent under composition.

The construction is Mathlib's `NatIso.hcomp`, used directly by callers.
These equations retain the specified component order and express its vertical
composition law through the standard natural-transformation exchange theorem.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ u₃ v₁ v₂ v₃
open CategoryTheory
namespace CategoryTheory.CompositionChoicePasting
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {D : Type u₃} [Category.{v₃} D]

/-- The component keeps the input map and target map in their specified order. -/
theorem paste_hom_app {F F' : A ⥤ B} {G G' : B ⥤ D} (a : F ≅ F') (b : G ≅ G') (x : A) :
    (NatIso.hcomp a b).hom.app x = G.map (a.hom.app x) ≫ b.hom.app (F'.obj x) := by
  rw [NatIso.hcomp_hom, NatTrans.hcomp_app]
  exact (b.hom.naturality (a.hom.app x)).symm

/-- Three actual inverse-choice comparisons compose coherently by ordinary naturality. -/
theorem paste_trans {F0 F1 F2 : A ⥤ B} {G0 G1 G2 : B ⥤ D}
    (a : F0 ≅ F1) (a' : F1 ≅ F2) (b : G0 ≅ G1) (b' : G1 ≅ G2) :
    NatIso.hcomp a b ≪≫ NatIso.hcomp a' b' = NatIso.hcomp (a ≪≫ a') (b ≪≫ b') := by
  apply Iso.ext
  simpa only [Iso.trans_hom, NatIso.hcomp_hom]
    using (NatTrans.exchange a.hom a'.hom b.hom b'.hom).symm

/-- Identity actual input and target comparisons paste to the original identity. -/
theorem paste_refl (F : A ⥤ B) (G : B ⥤ D) :
    NatIso.hcomp (Iso.refl F) (Iso.refl G) = Iso.refl (F ⋙ G) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [NatIso.hcomp_hom, NatTrans.hcomp_app, Iso.refl_hom, NatTrans.id_app,
    Functor.map_id, Category.id_comp, Functor.comp_obj]

end CategoryTheory.CompositionChoicePasting
