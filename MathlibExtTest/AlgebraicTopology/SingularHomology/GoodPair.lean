/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.GoodPair

/-!
# Tests for the singular homology of a good pair
-/

open CategoryTheory Topology AlgebraicTopology

-- The integral isomorphism `Hₙ(X, A) ≅ Hₙ(X/A, A/A)` for a good pair.
noncomputable example (n : ℕ) {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q)
    {A : Set X} (hA : IsGoodPair A) (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    (relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) n).obj
        (TopPair.ofSubset A) ≅
      (relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) n).obj
        (TopPair.ofSubset (q '' A)) :=
  haveI := isIso_relativeSingularHomologyℤ_map_collapse_of_isGoodPair n q hq hA hker
  asIso ((relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) n).map
    (TopPair.ofSubsetHom q (Set.mapsTo_image q A)))
