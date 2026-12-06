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

The source compatibility names are retained for existing callers. The
construction uses Mathlib's horizontal composition of natural Isos, and
the component theorem retains the original source ordering by naturality.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ u₃ v₁ v₂ v₃
open CategoryTheory
namespace CategoryTheory.CompositionChoicePasting
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {D : Type u₃} [Category.{v₃} D]

/-- Paste the actual input comparison, then the actual target comparison. -/
def paste {F F' : A ⥤ B} {G G' : B ⥤ D} (a : F ≅ F') (b : G ≅ G') :
    F ⋙ G ≅ F' ⋙ G' := NatIso.hcomp a b

/-- The component keeps the input map and target map in their specified order. -/
theorem paste_hom_app {F F' : A ⥤ B} {G G' : B ⥤ D} (a : F ≅ F') (b : G ≅ G') (x : A) :
    (paste a b).hom.app x = G.map (a.hom.app x) ≫ b.hom.app (F'.obj x) := by
  change (NatIso.hcomp a b).hom.app x = _
  rw [NatIso.hcomp_hom, NatTrans.hcomp_app]
  exact (b.hom.naturality (a.hom.app x)).symm

/-- Three actual inverse-choice comparisons compose coherently by ordinary naturality. -/
theorem paste_trans {F0 F1 F2 : A ⥤ B} {G0 G1 G2 : B ⥤ D}
    (a : F0 ≅ F1) (a' : F1 ≅ F2) (b : G0 ≅ G1) (b' : G1 ≅ G2) :
    paste a b ≪≫ paste a' b' = paste (a ≪≫ a') (b ≪≫ b') := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [paste_hom_app, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  have h := b.hom.naturality (a'.hom.app x)
  calc
    (G0.map (a.hom.app x) ≫ b.hom.app (F1.obj x)) ≫
        (G1.map (a'.hom.app x) ≫ b'.hom.app (F2.obj x)) =
      G0.map (a.hom.app x) ≫ (b.hom.app (F1.obj x) ≫ G1.map (a'.hom.app x)) ≫ b'.hom.app (F2.obj x) := by
        simp only [Category.assoc]
    _ = G0.map (a.hom.app x) ≫ (G0.map (a'.hom.app x) ≫ b.hom.app (F2.obj x)) ≫ b'.hom.app (F2.obj x) :=
      congrArg (fun k => G0.map (a.hom.app x) ≫ k ≫ b'.hom.app (F2.obj x)) h.symm
    _ = _ := by simp only [Category.assoc]

/-- Identity actual input and target comparisons paste to the original identity. -/
theorem paste_refl (F : A ⥤ B) (G : B ⥤ D) :
    paste (Iso.refl F) (Iso.refl G) = Iso.refl (F ⋙ G) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [paste_hom_app, Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.id_comp, Functor.comp_obj]

end CategoryTheory.CompositionChoicePasting
