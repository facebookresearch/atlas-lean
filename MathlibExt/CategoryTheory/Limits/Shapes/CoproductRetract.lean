/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts of componentwise retracts

In a preadditive category with cokernels, a family of retracts of the
components of an existing coproduct has a coproduct. The construction is the cokernel of
`1 - e` on the original coproduct, where `e` is induced by the component
retractions. No coproduct existence assumption on the new family, or
global coproduct instance, is used.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Limits

open Category Preadditive

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]
  {I : Type w} {X Y : I → C} [HasCoproduct X]
  (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ X i)

/-- The endomorphism of the original coproduct induced by the component retract composites. -/
def componentRetractEndomorphism : (∐ X) ⟶ ∐ X :=
  Sigma.desc (fun i => f i ≫ g i ≫ Sigma.ι X i)

/-- The new family has the cokernel of `1 - e` as its actual coproduct. -/
def componentRetractCofan : Cofan Y :=
  Cofan.mk (cokernel (𝟙 (∐ X) - componentRetractEndomorphism f g))
    (fun i => g i ≫ Sigma.ι X i ≫
      cokernel.π (𝟙 (∐ X) - componentRetractEndomorphism f g))

/-- The literal cokernel cofan satisfies the actual coproduct universal property. -/
def isColimitComponentRetractCofan (hgf : ∀ i, g i ≫ f i = 𝟙 (Y i)) :
    IsColimit (componentRetractCofan f g) := by
  let e := componentRetractEndomorphism f g
  let π := cokernel.π (𝟙 (∐ X) - e)
  have hπ : π - e ≫ π = 0 := by
    simpa only [sub_comp, Category.id_comp] using cokernel.condition (𝟙 (∐ X) - e)
  have heπ : e ≫ π = π := (sub_eq_zero.mp hπ).symm
  have hgf_assoc (i : I) {A : C} (a : Y i ⟶ A) : g i ≫ f i ≫ a = a := by
    rw [← Category.assoc, hgf i, Category.id_comp]
  let desc (s : Cofan Y) : cokernel (𝟙 (∐ X) - e) ⟶ s.pt :=
    cokernel.desc (𝟙 (∐ X) - e) (Sigma.desc (fun i => f i ≫ s.inj i)) (by
      apply Sigma.hom_ext
      intro i
      simp only [comp_sub, sub_comp, Category.comp_id, Category.assoc,
        e, componentRetractEndomorphism, Sigma.ι_desc, Sigma.ι_desc_assoc,
        Category.id_comp, comp_zero, hgf_assoc, sub_self])
  refine Cofan.IsColimit.mk (componentRetractCofan f g) desc ?_ ?_
  · intro s i
    change g i ≫ Sigma.ι X i ≫ π ≫ desc s = s.inj i
    dsimp only [desc]
    simp only [Category.assoc, cokernel.π_desc, Sigma.ι_desc]
    rw [← Category.assoc, hgf i, Category.id_comp]
  · intro s m hm
    apply (cancel_epi π).1
    apply Sigma.hom_ext
    intro i
    have hm' : g i ≫ Sigma.ι X i ≫ π ≫ m = s.inj i := by
      simpa only [componentRetractCofan, cofan_mk_inj, Category.assoc] using hm i
    calc
      Sigma.ι X i ≫ π ≫ m = Sigma.ι X i ≫ e ≫ π ≫ m := by
        simpa only [Category.assoc] using
          congrArg (fun a => Sigma.ι X i ≫ a ≫ m) heπ.symm
      _ = f i ≫ (g i ≫ Sigma.ι X i ≫ π ≫ m) := by
        simp only [e, componentRetractEndomorphism, Sigma.ι_desc_assoc, Category.assoc]
      _ = f i ≫ s.inj i := congrArg (fun a => f i ≫ a) hm'
      _ = Sigma.ι X i ≫ π ≫ desc s := by
        dsimp only [desc]
        simp only [Category.assoc, cokernel.π_desc, Sigma.ι_desc]

/-- Every componentwise retract of a family with a coproduct has a
coproduct in a preadditive category with cokernels. The new colimit is earned from its
explicit cokernel cofan. -/
theorem hasCoproduct_of_componentwise_retract
    (hgf : ∀ i, g i ≫ f i = 𝟙 (Y i)) : HasCoproduct Y :=
  HasColimit.mk ⟨componentRetractCofan f g, isColimitComponentRetractCofan f g hgf⟩

end CategoryTheory.Limits
