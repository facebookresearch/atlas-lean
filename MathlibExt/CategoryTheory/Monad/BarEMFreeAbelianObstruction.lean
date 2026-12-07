/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# A free-abelian bar without an algebra-valued right extra degeneracy

For the free-abelian-group monad, the degree-zero augmentation over `ℤ/2` evaluates
formal integer sums. An algebra section would preserve zero and doubling, so it would
send the nonzero residue to an element of order two in a free abelian group.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

local notation "Tℤ" => AddCommGrpCat.adj.toMonad

local notation "A₂" =>
  Functor.obj (comparison AddCommGrpCat.adj) (AddCommGrpCat.of (ZMod 2))

local notation "bar₂" => (emEvaluatedAugmented A₂)

private theorem counit_apply (G : AddCommGrpCat) (z : FreeAbelianGroup G) :
    AddCommGrpCat.adj.counit.app G z = FreeAbelianGroup.lift (fun x : G ↦ x) z := by
  rw [← AddCommGrpCat.adj.homEquiv_symm_id]
  unfold AddCommGrpCat.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The original degree-zero augmentation evaluates the free abelian sum in `ℤ/2`. -/
theorem freeAbelianModTwo_augmentation_apply (z : FreeAbelianGroup (ZMod 2)) :
    ((bar₂).hom.app (op (SimplexCategory.mk 0))).f z =
      FreeAbelianGroup.lift (fun x : ZMod 2 ↦ x) z := by
  have h : ((bar₂).hom.app (op (SimplexCategory.mk 0))).f = (A₂).a :=
    (whiskeringObj_obj_hom_app_mk (Tℤ).forget bar₂ 0).symm.trans
      (emLiteralAugmented_hom_zero A₂)
  rw [h]
  exact counit_apply (AddCommGrpCat.of (ZMod 2)) z

/-- The original augmentation has no section in the algebra category. -/
theorem freeAbelianModTwo_no_algebra_section :
    ¬ ∃ s : (bar₂).right ⟶ (bar₂).left.obj (op (SimplexCategory.mk 0)),
      s ≫ (bar₂).hom.app (op (SimplexCategory.mk 0)) = 𝟙 (bar₂).right := by
  rintro ⟨s, hs⟩
  let f : ZMod 2 → FreeAbelianGroup (ZMod 2) := fun v ↦ s.f v
  have freeAction (z : FreeAbelianGroup (FreeAbelianGroup (ZMod 2))) :
      AddCommGrpCat.adj.counit.app (AddCommGrpCat.free.obj (ZMod 2)) z =
        FreeAbelianGroup.lift (fun x : FreeAbelianGroup (ZMod 2) ↦ x) z :=
    counit_apply (AddCommGrpCat.free.obj (ZMod 2)) z
  have f_zero : f 0 = 0 := by
    have h := ConcreteCategory.congr_hom s.h (0 : FreeAbelianGroup (ZMod 2))
    change AddCommGrpCat.adj.counit.app (AddCommGrpCat.free.obj (ZMod 2))
      (FreeAbelianGroup.map f 0) =
        f (AddCommGrpCat.adj.counit.app (AddCommGrpCat.of (ZMod 2)) 0) at h
    simp only [freeAction, map_zero] at h
    exact h.symm
  have doubled : f 1 + f 1 = 0 := by
    let z := FreeAbelianGroup.of (1 : ZMod 2) + FreeAbelianGroup.of (1 : ZMod 2)
    have h := ConcreteCategory.congr_hom s.h z
    change AddCommGrpCat.adj.counit.app (AddCommGrpCat.free.obj (ZMod 2))
      (FreeAbelianGroup.map f z) =
        f (AddCommGrpCat.adj.counit.app (AddCommGrpCat.of (ZMod 2)) z) at h
    have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [z, freeAction, counit_apply, map_add, FreeAbelianGroup.map_of_apply,
      FreeAbelianGroup.lift_apply_of, h₂, f_zero] at h
    exact h
  have f_one : f 1 = 0 := by
    let e := FreeAbelianGroup.equivFinsupp (ZMod 2)
    apply e.injective
    ext i
    have h := congrArg (fun z ↦ e z i) doubled
    simp only [map_add, map_zero, Finsupp.add_apply, Finsupp.zero_apply] at h ⊢
    omega
  have h := congrArg (fun g : (bar₂).right ⟶ (bar₂).right ↦ g.f (1 : ZMod 2)) hs
  change ((bar₂).hom.app (op (SimplexCategory.mk 0))).f (f 1) = (1 : ZMod 2) at h
  rw [f_one, freeAbelianModTwo_augmentation_apply, map_zero] at h
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) h

/-- The original evaluated augmented bar over `ℤ/2` has no algebra-valued right extra
degeneracy, since that would supply a section of its augmentation. -/
theorem freeAbelianModTwo_no_rightExtraDegeneracy :
    ¬ Nonempty (RightExtraDegeneracy (emEvaluatedAugmented A₂)) := by
  rintro ⟨extra⟩
  exact freeAbelianModTwo_no_algebra_section ⟨extra.s', extra.s'_comp_ε⟩

end CategoryTheory.Monad
