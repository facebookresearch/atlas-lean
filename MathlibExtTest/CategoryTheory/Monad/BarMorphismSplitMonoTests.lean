/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarMorphismSplitMono

/-! The evaluated degree-two map and a free-algebra retraction act on nested generators
by doubling and integer division, respectively. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad CategoryTheory.Monad.AdditiveBar

namespace BarMorphismSplitMonoTests

local notation "Tₐ" => AddCommGrpCat.adj.toMonad
local notation "Zₐ" => Functor.obj (comparison AddCommGrpCat.adj) (AddCommGrpCat.of ℤ)

private abbrev gen (x : ℤ) :=
  FreeAbelianGroup.of (FreeAbelianGroup.of (FreeAbelianGroup.of x))

private theorem actualMap :
    emHomDegree doubleHom 2 = (Tₐ).free.map ((monadPow Tₐ 2).map doubleHom.f) := by
  change ((emHom doubleHom).left.app (Opposite.op (SimplexCategory.mk 2))).app
    (Discrete.mk PUnit.unit) = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change (Tₐ).free.map ((monadPow Tₐ 2).map doubleHom.f) ≫ 𝟙 _ = _
  exact Category.comp_id _

private def half : (Zₐ).A ⟶ (Zₐ).A := by
  change (ℤ : Type) ⟶ (ℤ : Type)
  exact ↾fun x ↦ x / 2

private def actualSplit : SplitMono (emHomDegree doubleHom 2) where
  retraction := (Tₐ).free.map ((monadPow Tₐ 2).map half)
  id := by
    have h : doubleHom.f ≫ half = 𝟙 _ := by
      change (↾fun x : ℤ ↦ (x + x) / 2) = 𝟙 (ℤ : Type)
      ext x
      change (x + x) / 2 = x
      omega
    rw [actualMap]
    change (Tₐ).free.map ((monadPow Tₐ 2).map doubleHom.f) ≫
        (Tₐ).free.map ((monadPow Tₐ 2).map half) =
      𝟙 ((Tₐ).free.obj ((monadPow Tₐ 2).obj (Zₐ).A))
    rw [← Functor.map_comp, ← Functor.map_comp, h, (monadPow Tₐ 2).map_id]
    exact (Tₐ).free.map_id _

-- The original bar map reads the nested generator of a negative integer.
example : (emHomDegree doubleHom 2).f (gen (-3)) = gen (-6) := by
  rw [actualMap]
  change FreeAbelianGroup.map (FreeAbelianGroup.map (FreeAbelianGroup.map
    (fun x : ℤ ↦ x + x))) (gen (-3)) = _
  simp only [FreeAbelianGroup.map_of_apply]
  rfl

-- An independently supplied positive odd generator reads the actual lifted retraction.
example : actualSplit.retraction.f (gen 7) = gen 3 := by
  change FreeAbelianGroup.map (FreeAbelianGroup.map (FreeAbelianGroup.map
    (fun x : ℤ ↦ x / 2))) (gen 7) = _
  simp only [FreeAbelianGroup.map_of_apply]
  rfl

example : gen (-6) ≠ gen 7 := by
  intro h
  exact (by decide : (-6 : ℤ) ≠ 7)
    (FreeAbelianGroup.of_injective (FreeAbelianGroup.of_injective
      (FreeAbelianGroup.of_injective h)))

-- The carrier retraction itself is not additive at the generator of the integers.
example :
    let r : ℤ → ℤ := fun x ↦ half x
    r (1 + 1) ≠ r 1 + r 1 := by
  change ((1 : ℤ) + 1) / 2 ≠ 1 / 2 + 1 / 2
  decide

private theorem readAction (z : FreeAbelianGroup ℤ) :
    (Zₐ).a z = FreeAbelianGroup.lift (fun x : ℤ ↦ x) z := by
  change AddCommGrpCat.adj.counit.app (AddCommGrpCat.of ℤ) z = _
  rw [← AddCommGrpCat.adj.homEquiv_symm_id]
  unfold AddCommGrpCat.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

-- Any algebra retraction would send the sum of two copies of the generator to an even integer.
example (s : SplitMono doubleHom) : False := by
  let r : ℤ → ℤ := fun x ↦ s.retraction.f x
  let w : FreeAbelianGroup ℤ := FreeAbelianGroup.of 1 + FreeAbelianGroup.of 1
  have hadd := ConcreteCategory.congr_hom s.retraction.h w
  change (Zₐ).a (FreeAbelianGroup.map r w) = r ((Zₐ).a w) at hadd
  simp only [w, readAction, map_add, FreeAbelianGroup.map_of_apply,
    FreeAbelianGroup.lift_apply_of] at hadd
  change r 1 + r 1 = r (1 + 1) at hadd
  have hsplit := ConcreteCategory.congr_hom (congrArg Monad.Algebra.Hom.f s.id) (1 : ℤ)
  change r (1 + 1) = 1 at hsplit
  omega

example : ¬ Nonempty (SplitMono doubleHom) ∧ ∀ n, Nonempty (SplitMono (emHomDegree doubleHom n)) :=
  doubleHom_not_splitMono_and_emHomDegree_splitMono

end BarMorphismSplitMonoTests
