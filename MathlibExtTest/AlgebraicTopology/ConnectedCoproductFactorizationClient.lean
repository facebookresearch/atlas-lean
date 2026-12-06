/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ConnectedCoproductFactorization

/-!
# Client: maps from a connected simplicial set into a binary coproduct

For the literal chosen coproduct `A ⨿ B` with legs `coprod.inl`, `coprod.inr`, and for an
arbitrary colimit cofan, a map out of a connected simplicial set factors uniquely through one
leg. The summands are arbitrary; in particular `B` may be empty.
-/

open CategoryTheory Limits Simplicial

namespace ConnectedCoproductFactorizationClient

open SSet

variable {K A B : SSet.{0}} [K.IsConnected]

example (f : K ⟶ A ⨿ B) :
    (∃! g : K ⟶ A, g ≫ coprod.inl = f) ∨ ∃! g : K ⟶ B, g ≫ coprod.inr = f :=
  existsUnique_factor_of_isConnected (coprodIsCoprod A B) f

example {c : BinaryCofan A B} (hc : IsColimit c) (f : K ⟶ c.pt) :
    (∃ g : K ⟶ A, g ≫ c.inl = f) ∨ ∃ g : K ⟶ B, g ≫ c.inr = f :=
  exists_factor_of_isConnected hc f

/-- The empty-opposite-summand step, in isolation: if the pullback along `coprod.inr` has no
vertex, the pullback leg along `coprod.inl` is an isomorphism. -/
example (f : K ⟶ A ⨿ B) [IsEmpty ((pullback f (coprod.inr : B ⟶ A ⨿ B)) _⦋0⦌)] :
    IsIso (pullback.fst f (coprod.inl : A ⟶ A ⨿ B)) :=
  @isIso_pullback_fst_inl _ _ _ _ (coprodIsCoprod A B) f ‹_›

end ConnectedCoproductFactorizationClient
