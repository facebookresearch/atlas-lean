/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.ReplacementEnrichedOperations
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingParameterIsomorphisms
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentInternalCurrying

/-!
# Whole original currying through actual replacement and parameter triangles

The original source map, full internal currying, target map, and two
replacement legs define the entire map. The actual product and inner
parameter triangles imply its full canonical closed-comparison formula.
The model-specific clients prove both triangles from the literal
adjunction and original Smith units.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesFiniteProducts F]

/-- The whole original curried map retains the literal source, currying, target, and replacement maps. -/
def replacementCurrying (A B X P M : C) (j : A ⊗ B ⟶ P) (k : (ihom A).obj X ⟶ M)
    {HPX HBM : D} (rPX : F.obj ((ihom P).obj X) ≅ HPX) (rBM : F.obj ((ihom B).obj M) ≅ HBM) :
    HPX ⟶ HBM :=
  rPX.inv ≫ F.map ((pre j).app X) ≫ F.map (ihomCurryIso A B X).hom ≫
    F.map ((ihom B).map k) ≫ rBM.hom

/-- The actual parameter triangles identify the SAME whole curried map with the canonical internal currying map. -/
theorem replacementCurrying_comparison (A B X P M : C) {A' B' X' P' HAX HPX HBM : D}
    (a : F.obj A ≅ A') (b : F.obj B ≅ B') (x : F.obj X ≅ X') (p : F.obj P ≅ P')
    (m : F.obj M ≅ HAX) (product : P' ≅ A' ⊗ B') (j : A ⊗ B ⟶ P) (k : (ihom A).obj X ⟶ M)
    (rAX : F.obj ((ihom A).obj X) ≅ HAX) (rPX : F.obj ((ihom P).obj X) ≅ HPX)
    (rBM : F.obj ((ihom B).obj M) ≅ HBM)
    (hProduct : F.map j ≫ p.hom ≫ product.hom = prodComparison F A B ≫ (a.hom ⊗ₘ b.hom))
    (hInner : F.map k ≫ m.hom = rAX.hom) :
    replacementCurrying F A B X P M j k rPX rBM ≫
        replacementHomComparison F B M b m rBM ≫
        (ihom B').map (replacementHomComparison F A X a x rAX) =
      replacementHomComparison F P X p x rPX ≫ (pre product.inv).app X' ≫
        (ihomCurryIso A' B' X').hom := by
  have hki :
      (ihom (F.obj B)).map (F.map k) ≫ (pre b.inv).app (F.obj M) ≫
        (ihom B').map m.hom ≫ (ihom B').map rAX.inv =
      (pre b.inv).app (F.obj ((ihom A).obj X)) := by
    have hkm : F.map k ≫ m.hom ≫ rAX.inv = 𝟙 (F.obj ((ihom A).obj X)) := by
      rw [← Category.assoc, hInner, rAX.hom_inv_id]
    rw [(pre b.inv).naturality_assoc]
    rw [← (ihom B').map_comp, ← (ihom B').map_comp, hkm, (ihom B').map_id, Category.comp_id]
  have hprod :
      (a.inv ⊗ₘ b.inv) ≫ inv (prodComparison F A B) ≫ F.map j = product.inv ≫ p.inv := by
    apply (cancel_mono (p.hom ≫ product.hom)).mp
    simp only [Category.assoc]
    rw [hProduct, p.inv_hom_id_assoc, product.inv_hom_id,
      IsIso.inv_hom_id_assoc, tensorHom_comp_tensorHom, a.inv_hom_id, b.inv_hom_id]
    simp only [tensorHom_id, id_whiskerRight]
  have hpre :
      (pre (F.map j)).app (F.obj X) ≫ (pre (inv (prodComparison F A B))).app (F.obj X) ≫
        (pre (a.inv ⊗ₘ b.inv)).app (F.obj X) =
      (pre p.inv).app (F.obj X) ≫ (pre product.inv).app (F.obj X) := by
    simpa only [pre_map, NatTrans.comp_app, Category.assoc] using
      congrArg (fun f => (pre f).app (F.obj X)) hprod
  simp only [replacementCurrying, replacementHomComparison, Functor.map_comp, Category.assoc]
  rw [rBM.hom_inv_id_assoc, comparison_target_assoc]
  slice_lhs 5 8 => exact hki
  simp only [Category.assoc]
  slice_lhs 5 6 => exact ((pre b.inv).naturality ((comparison F A).app X)).symm
  simp only [Category.assoc]
  slice_lhs 3 5 => exact (CategoryTheory.MonoidalClosedComparison.comparison_currying F A B X).symm
  simp only [Category.assoc]
  slice_lhs 2 3 => exact (comparison_source F j X).symm
  simp only [Category.assoc]
  slice_lhs 5 8 => exact currying_isoConjugate a b x
  slice_lhs 3 5 => exact hpre
  simp only [Category.assoc]
  slice_lhs 4 5 => exact ((pre product.inv).naturality x.hom).symm
  simp only [Category.assoc]

end CategoryTheory.MonoidalClosedComparison
