/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.GoodPairQuotientSequence

/-! # The last terms of the good-pair quotient sequence -/

open CategoryTheory AlgebraicTopology Set Topology

variable {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A))

-- The surjective arrow is the action of the quotient map itself, with no connectedness hypothesis.
example : Function.Surjective
    ((reducedSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) 0).map q) :=
  (goodPairQuotient_exact q hq hA hker).2.2.2

-- A reduced degree-zero class of A dies in X exactly when it bounds in the quotient sequence.
example
    (a : reducedSingularHomology AddCommGrpCat (AddCommGrpCat.of ℤ) 0 (TopPair.ofSubset A).snd) :
    (reducedSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) 0).map
        (TopPair.ofSubset A).map a = 0 ↔
      ∃ y, goodPairQuotientBoundary q hq hA hker 0 y = a :=
  (goodPairQuotient_exact q hq hA hker).2.2.1 0 a
