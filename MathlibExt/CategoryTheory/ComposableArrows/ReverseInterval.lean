/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Reversed interval presentations over a preorder

The arrow-reversal equivalence presents an interval in the order dual as the
opposite of its reversed interval. Transporting its object values
to these `mk₁` presentations retains the same functor and gives the
reversed endpoint maps as its components.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uI

namespace CategoryTheory.ComposableArrows

variable (I : Type uI) [Preorder I]

private theorem reverseInterval_obj_eq (S : ComposableArrows Iᵒᵈ 1) :
    ((((orderDualEquivalence I).functor.mapComposableArrows 1 ⋙
      (opEquivalence I 1).inverse).obj S).unop) =
      mk₁ (((orderDualEquivalence I).functor.map S.hom).unop) := by
  apply ext₁ rfl rfl
  exact Subsingleton.elim _ _

/-- Present the arrow-reversal equivalence by the exact reversed
`mk₁` intervals, retaining its maps through canonical object transports. -/
def reverseIntervalFunctor : ComposableArrows Iᵒᵈ 1 ⥤ (ComposableArrows I 1)ᵒᵖ := by
  let F := (orderDualEquivalence I).functor.mapComposableArrows 1 ⋙ (opEquivalence I 1).inverse
  let obj (S : ComposableArrows Iᵒᵈ 1) :=
    Opposite.op (mk₁ (((orderDualEquivalence I).functor.map S.hom).unop))
  let h : ∀ S, obj S = F.obj S := by
    intro S
    exact (congrArg Opposite.op (reverseInterval_obj_eq I S)).symm
  exact
    { obj := obj
      map {S S'} α := (eqToIso (h S)).hom ≫ F.map α ≫ (eqToIso (h S')).inv
      map_id S := by rw [F.map_id, Category.id_comp, Iso.hom_inv_id]
      map_comp α β := by simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc] }

/-- The reversed interval has precisely the reversed endpoints
and arrow under the order-dual/opposite equivalence. -/
@[simp]
theorem reverseIntervalFunctor_obj (S : ComposableArrows Iᵒᵈ 1) :
    (reverseIntervalFunctor I).obj S =
      Opposite.op (mk₁ (((orderDualEquivalence I).functor.map S.hom).unop)) := rfl

/-- Reversed interval maps use the right and left endpoint maps
in that order, with their directions reversed. -/
theorem reverseIntervalFunctor_map_unop {S S' : ComposableArrows Iᵒᵈ 1} (α : S ⟶ S') :
    ((reverseIntervalFunctor I).map α).unop =
      homMk₁ (((orderDualEquivalence I).functor.map (α.app 1)).unop)
        (((orderDualEquivalence I).functor.map (α.app 0)).unop)
        (Subsingleton.elim _ _) := by
  apply NatTrans.ext
  funext j
  exact Subsingleton.elim _ _

/-- The reversed interval presentation is naturally isomorphic to the
existing arrow-reversal equivalence, with its index maps. -/
def reverseIntervalFunctorIso : reverseIntervalFunctor I ≅
    (orderDualEquivalence I).functor.mapComposableArrows 1 ⋙ (opEquivalence I 1).inverse := by
  let h (S : ComposableArrows Iᵒᵈ 1) : (reverseIntervalFunctor I).obj S =
      (((orderDualEquivalence I).functor.mapComposableArrows 1 ⋙
        (opEquivalence I 1).inverse).obj S) :=
    (congrArg Opposite.op (reverseInterval_obj_eq I S)).symm
  refine NatIso.ofComponents (fun S => eqToIso (h S)) ?_
  intro S S' α
  change ((eqToIso (h S)).hom ≫ _ ≫ (eqToIso (h S')).inv) ≫ (eqToIso (h S')).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.ComposableArrows
