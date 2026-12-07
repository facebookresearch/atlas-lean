/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarMorphismSplitEpi

/-! Doubling on the integers has a retraction as a function, but has none as a
morphism of free-abelian-group algebras. The carrier retraction nevertheless lifts
to the free algebra in every evaluated bar degree. -/

@[expose] public noncomputable section

namespace CategoryTheory.Monad.AdditiveBar

local notation "Tₐ" => AddCommGrpCat.adj.toMonad
local notation "Zₐ" => Functor.obj (comparison AddCommGrpCat.adj) (AddCommGrpCat.of ℤ)

/-- The algebra morphism induced by the additive map that doubles an integer. -/
def doubleHom : Zₐ ⟶ Zₐ :=
  (comparison AddCommGrpCat.adj).map
    (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ))

private def halve : (Zₐ).A ⟶ (Zₐ).A := by
  change (ℤ : Type) ⟶ (ℤ : Type)
  exact ↾fun x ↦ x / 2

private theorem double_halve : doubleHom.f ≫ halve = 𝟙 _ := by
  change (↾fun x : ℤ ↦ (x + x) / 2) = 𝟙 (ℤ : Type)
  ext x
  change (x + x) / 2 = x
  omega

private def degreeRetraction (n : ℕ) : SplitMono (emHomDegree doubleHom n) where
  retraction := (Tₐ).free.map ((monadPow Tₐ n).map halve)
  id := by
    have he : emHomDegree doubleHom n = (Tₐ).free.map ((monadPow Tₐ n).map doubleHom.f) := by
      change ((emHom doubleHom).left.app (Opposite.op (SimplexCategory.mk n))).app
        (Discrete.mk PUnit.unit) = _
      rw [emHom_left, twoSidedBarHom_app_app_op_mk]
      change (Tₐ).free.map ((monadPow Tₐ n).map doubleHom.f) ≫ 𝟙 _ = _
      exact Category.comp_id _
    rw [he]
    change (Tₐ).free.map ((monadPow Tₐ n).map doubleHom.f) ≫
        (Tₐ).free.map ((monadPow Tₐ n).map halve) =
      𝟙 ((Tₐ).free.obj ((monadPow Tₐ n).obj (Zₐ).A))
    rw [← Functor.map_comp, ← Functor.map_comp, double_halve, Functor.map_id, Functor.map_id]

private theorem action_read (z : FreeAbelianGroup ℤ) :
    (Zₐ).a z = FreeAbelianGroup.lift (fun x : ℤ ↦ x) z := by
  change AddCommGrpCat.adj.counit.app (AddCommGrpCat.of ℤ) z = _
  rw [← AddCommGrpCat.adj.homEquiv_symm_id]
  unfold AddCommGrpCat.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Doubling has no algebra retraction, but all the actual evaluated bar components
of its induced map are split monomorphisms. -/
theorem doubleHom_not_splitMono_and_emHomDegree_splitMono :
    ¬ Nonempty (SplitMono doubleHom) ∧ ∀ n, Nonempty (SplitMono (emHomDegree doubleHom n)) := by
  refine ⟨?_, fun n ↦ ⟨degreeRetraction n⟩⟩
  rintro ⟨s⟩
  let r : ℤ → ℤ := fun x ↦ s.retraction.f x
  have h := ConcreteCategory.congr_hom s.retraction.h
    (FreeAbelianGroup.of (1 : ℤ) + FreeAbelianGroup.of 1)
  change (Zₐ).a (FreeAbelianGroup.map r (FreeAbelianGroup.of 1 + FreeAbelianGroup.of 1)) =
    r ((Zₐ).a (FreeAbelianGroup.of 1 + FreeAbelianGroup.of 1)) at h
  simp only [action_read, map_add, FreeAbelianGroup.map_of_apply,
    FreeAbelianGroup.lift_apply_of] at h
  change r 1 + r 1 = r (1 + 1) at h
  have hr := ConcreteCategory.congr_hom (congrArg Algebra.Hom.f s.id) (1 : ℤ)
  change r (1 + 1) = 1 at hr
  omega

end CategoryTheory.Monad.AdditiveBar
