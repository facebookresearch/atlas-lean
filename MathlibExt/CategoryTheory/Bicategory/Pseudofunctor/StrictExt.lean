/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Strict
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Extensionality from the underlying data of strict pseudofunctors

The actual strict comparison Isos are the corresponding eqToIso values.
Thus equality of the underlying prelax functors determines the complete
strict pseudofunctors, including their chosen comparison directions.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe uA vA wA uB vB wB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {F G : A ⥤ᵖ B}

/-- The underlying prelax data determine both complete actual strict pseudofunctors. -/
theorem IsStrict.eq_of_toPrelaxFunctor_eq (hF : F.IsStrict) (hG : G.IsStrict)
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  cases F
  cases G
  cases h
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    exact heq_of_eq ((hF.mapId_eq a).trans (hG.mapId_eq a).symm)
  · intro a b c f g
    exact heq_of_eq ((hF.mapComp_eq f g).trans (hG.mapComp_eq f g).symm)

end CategoryTheory.Pseudofunctor


namespace CategoryTheory

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- Strict unit and composition comparisons are determined by the complete prelax functor. -/
theorem StrictPseudofunctor.eq_of_toPrelaxFunctor_eq {F G : StrictPseudofunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  cases F with
  | mk F fc fce =>
    cases G with
    | mk G gc gce =>
      cases F with
      | mk F fi fie =>
        cases G with
        | mk G gi gie =>
          cases F with
          | mk P I K wl wr a l r =>
            cases G with
            | mk Q J L wl' wr' a' l' r' =>
              cases h
              have hI : I = J := funext fun a => (fie a).trans (gie a).symm
              have hK : @K = @L := by
                funext a b c f g
                exact (fce f g).trans (gce f g).symm
              cases hI
              cases hK
              rfl


end CategoryTheory
