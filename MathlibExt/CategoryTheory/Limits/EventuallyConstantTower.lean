/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Limits of inverse towers with eventually invertible cone legs

A cone over an inverse natural-number tower is limiting if all its legs after
some stage are isomorphisms. The universal map is obtained from any cone's leg
at that stage and the inverse of the distinguished cone's leg. Comparing both
legs at a common later stage proves every factorization equation, including
the equations at the earlier stages. No completeness assumption on the target
category is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory Opposite

namespace CategoryTheory.Limits.Cone

variable {C : Type u} [Category.{v} C] {T : ℕᵒᵖ ⥤ C}

/-- An inverse-tower cone with invertible legs on a tail has the limit
universal property, with no assumed limit or complete target category. -/
def isLimitOfTailIsomorphisms (c : Cone T) (N : ℕ)
    (h : ∀ m : ℕ, N ≤ m → IsIso (c.π.app (op m))) : IsLimit c := by
  letI := h N le_rfl
  refine
    { lift := fun s => s.π.app (op N) ≫ inv (c.π.app (op N))
      fac := ?_
      uniq := ?_ }
  · intro s j
    let m := unop j
    let k := max N m
    let fN : op k ⟶ op N := (homOfLE (le_max_left N m)).op
    let fm : op k ⟶ op m := (homOfLE (le_max_right N m)).op
    letI := h k (le_max_left N m)
    have hchange :
        s.π.app (op N) ≫ inv (c.π.app (op N)) =
          s.π.app (op k) ≫ inv (c.π.app (op k)) := by
      apply (cancel_mono (c.π.app (op N))).1
      calc
        (s.π.app (op N) ≫ inv (c.π.app (op N))) ≫ c.π.app (op N) =
            s.π.app (op N) := by
              simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        _ = s.π.app (op k) ≫ T.map fN := (s.w fN).symm
        _ = (s.π.app (op k) ≫ inv (c.π.app (op k))) ≫
            (c.π.app (op k) ≫ T.map fN) := by
              simp only [Category.assoc, IsIso.inv_hom_id_assoc]
        _ = (s.π.app (op k) ≫ inv (c.π.app (op k))) ≫ c.π.app (op N) := by
              rw [c.w fN]
    change (s.π.app (op N) ≫ inv (c.π.app (op N))) ≫ c.π.app (op m) =
      s.π.app (op m)
    calc
      (s.π.app (op N) ≫ inv (c.π.app (op N))) ≫ c.π.app (op m) =
          (s.π.app (op k) ≫ inv (c.π.app (op k))) ≫ c.π.app (op m) := by
            rw [hchange]
      _ = (s.π.app (op k) ≫ inv (c.π.app (op k))) ≫
          (c.π.app (op k) ≫ T.map fm) := by rw [c.w fm]
      _ = s.π.app (op k) ≫ T.map fm := by
            simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = s.π.app (op m) := s.w fm
  · intro s f hf
    apply (cancel_mono (c.π.app (op N))).1
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hf (op N)

end CategoryTheory.Limits.Cone
