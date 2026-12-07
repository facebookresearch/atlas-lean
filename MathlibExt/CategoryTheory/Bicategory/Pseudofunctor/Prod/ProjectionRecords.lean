/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.PairMap
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence

/-!
# Whole projection records for the original displayed pair domain

The actual strict swap is the full opposite pair of projections. Mapping
both source hom functors retains their full product functor constraints.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.ProjectionRecords

open Category Bicategory Pseudofunctor

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- The actual entire strict swap is the same complete opposite pair of projections. -/
theorem swap_eq :
    (Bicategory.Prod.swap B A).toPseudofunctor =
      pair (Bicategory.Prod.snd B A).toPseudofunctor
        (Bicategory.Prod.fst B A).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro x
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl
  · intro x y z f g
    apply heq_of_eq
    apply Iso.ext
    apply Prod.ext <;> rfl

/-- The whole original swapped product map retains both complete projected functors. -/
theorem swap_prodMap_eq (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) :
    (Bicategory.Prod.swap B A).toPseudofunctor.comp (Pseudofunctor.prodMap F G) =
      pair ((Bicategory.Prod.snd B A).toPseudofunctor.comp F)
        ((Bicategory.Prod.fst B A).toPseudofunctor.comp G) :=
  (congrArg (fun P => P.comp (Pseudofunctor.prodMap F G))
    (swap_eq (A := A) (B := B))).trans
      (Pseudofunctor.pair_prodMap (Bicategory.Prod.snd B A).toPseudofunctor
        (Bicategory.Prod.fst B A).toPseudofunctor F G)

end CategoryTheory.Pseudofunctor.ProjectionRecords
