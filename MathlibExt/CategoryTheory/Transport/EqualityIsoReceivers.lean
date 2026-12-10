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

public import MathlibExt.CategoryTheory.Transport.EqualityIsos

@[expose] public section

/-! # Equality-Iso transport across complete category receivers and endpoints -/

namespace CategoryTheory

universe u v

/-- A full receiver equality preserves the chosen whole equality Iso and both directions. -/
theorem isEqualityTransport_receiverHEq {C D : Type u}
    {CN : Category.{v} C} {CD : Category.{v} D}
    (hCarrier : C = D) (hCategory : HEq CN CD)
    {a b : C} {a' b' : D} (ha : HEq a a') (hb : HEq b b')
    {E : @CategoryTheory.Iso C CN a b} {E' : @CategoryTheory.Iso D CD a' b'}
    (hE : HEq E E') (hE' : @IsEqualityTransport D CD a' b' E') :
    @IsEqualityTransport C CN a b E := by
  cases hCarrier
  cases eq_of_heq hCategory
  cases eq_of_heq ha
  cases eq_of_heq hb
  cases eq_of_heq hE
  exact hE'

end CategoryTheory
