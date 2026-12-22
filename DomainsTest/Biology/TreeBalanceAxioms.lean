/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.TreeBalanceAxioms

/-!
# Tests for the tree balance and imbalance index axioms
-/

@[expose] public section

open WantedExt.Biology.TreeBalanceAxiomsWanted

namespace DomainsTest.Biology.TreeBalanceAxioms

/-- A statistic is a balance index exactly when caterpillars minimize it and fully balanced
trees maximize it. -/
example (binaryOnly : Bool) (t : ShapeStatistic binaryOnly) :
    (balanceAndImbalanceIndices binaryOnly).1.1 t ↔
      (∀ n : ℕ, 1 ≤ n →
        UniqueMinOn t (withLeaves binaryOnly n) (caterpillar binaryOnly n)) ∧
      (∀ h : ℕ,
        UniqueMaxOn t (binaryWithLeaves binaryOnly (2 ^ h)) (fullyBalanced binaryOnly h)) :=
  ((balanceAndImbalanceIndices binaryOnly).2 t).1

/-- A statistic that is both a balance and an imbalance index is constant on the caterpillar's
leaf-count class: the caterpillar is both a minimum and a maximum there. -/
example (binaryOnly : Bool) (t : ShapeStatistic binaryOnly)
    (hb : (balanceAndImbalanceIndices binaryOnly).1.1 t)
    (hi : (balanceAndImbalanceIndices binaryOnly).1.2 t) (n : ℕ) (hn : 1 ≤ n)
    (U : Trees binaryOnly) (hU : U ∈ withLeaves binaryOnly n) :
    t.value U = t.value (caterpillar binaryOnly n) := by
  have hmin := (((balanceAndImbalanceIndices binaryOnly).2 t).1.1 hb).1 n hn
  have hmax := (((balanceAndImbalanceIndices binaryOnly).2 t).2.1 hi).1 n hn
  exact le_antisymm (hmax.2.1 hU) (hmin.2.1 hU)

end DomainsTest.Biology.TreeBalanceAxioms
