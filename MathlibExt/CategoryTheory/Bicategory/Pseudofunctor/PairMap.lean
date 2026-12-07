/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Pair

/-!
# Whole pairing is compatible with the actual product of functors

Both paths retain the same original component maps, native
two-cell maps, identity comparisons and composition comparisons.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD uE vE wE

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E]

/-- The same complete paired functor followed by the actual product functor is the pair of the
same two chronological composites. -/
theorem pair_prodMap (P : A ⥤ᵖ B) (Q : A ⥤ᵖ C) (F : B ⥤ᵖ D) (G : C ⥤ᵖ E) :
    (pair P Q).comp (prodMap F G) = pair (P.comp F) (Q.comp G) := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl

end CategoryTheory.Pseudofunctor
