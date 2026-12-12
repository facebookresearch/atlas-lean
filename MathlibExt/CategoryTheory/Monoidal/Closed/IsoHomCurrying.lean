/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingEvaluation

/-!
# Whole internal currying on the SAME represented Hom objects

The actual product and three whole Hom isomorphisms construct a currying
isomorphism between the original represented objects. Both complete
evaluations recover the original uncurried morphism for every parameter.
Only actual monoidal closed operations and given whole isomorphisms are
used; the object and Hom universes are independent.
-/

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory MonoidalClosed Opposite
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosed.IsoHomCurrying
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  (A B P X HAX HPX HBM : C) (p : P ≅ A ⊗ B)
  (a : HAX ≅ (ihom A).obj X) (r : HPX ≅ (ihom P).obj X) (b : HBM ≅ (ihom B).obj HAX)

/-- The SAME represented objects are related by the actual product and three whole Hom isomorphisms. -/
def curryingIso : HPX ≅ HBM :=
  r ≪≫ ((MonoidalClosed.internalHom.mapIso p.symm.op).app X) ≪≫ ihomCurryIso A B X ≪≫
    (ihom B).mapIso a.symm ≪≫ b.symm

/-- The complete currying map retains all original Hom and product comparison legs. -/
theorem curryingIso_hom :
    (curryingIso A B P X HAX HPX HBM p a r b).hom =
      r.hom ≫ (pre p.inv).app X ≫ (ihomCurryIso A B X).hom ≫ (ihom B).map a.inv ≫ b.inv := rfl

/-- The SAME curried map commutes with both original whole Hom comparisons. -/
@[reassoc] theorem curryingIso_comparison :
    (curryingIso A B P X HAX HPX HBM p a r b).hom ≫ b.hom ≫ (ihom B).map a.hom =
      r.hom ≫ (pre p.inv).app X ≫ (ihomCurryIso A B X).hom := by
  rw [curryingIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (ihom B).map_comp,
    Iso.inv_hom_id, (ihom B).map_id, Category.comp_id]

/-- Two complete evaluations of the SAME curried map recover the original product-source evaluation. -/
theorem curryingIso_evaluation (K : C) (g : K ⟶ HPX) :
    A ◁ (B ◁ (g ≫ (curryingIso A B P X HAX HPX HBM p a r b).hom) ≫
        (B ◁ b.hom ≫ (ihom.ev B).app HAX)) ≫ (A ◁ a.hom ≫ (ihom.ev A).app X) =
      (α_ A B K).inv ≫ p.inv ▷ K ≫ P ◁ g ≫ (P ◁ r.hom ≫ (ihom.ev P).app X) := by
  have h := congrArg (fun f => uncurry (uncurry (g ≫ f)))
    (curryingIso_comparison A B P X HAX HPX HBM p a r b)
  rw [← Category.assoc, ← Category.assoc, uncurry_natural_right] at h
  conv_rhs at h => rw [← Category.assoc, ← Category.assoc]
  rw [uncurry_currying_comp, uncurry_pre_app] at h
  simpa only [uncurry_eq, whiskerLeft_comp, Category.assoc] using h

end CategoryTheory.MonoidalClosed.IsoHomCurrying
