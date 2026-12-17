/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ForeheadCylinderPartition

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech.OSSS in
-- With zero parties there are no bit tests; a leaf still gives a one-region partition.
example (X : Fin 0 → Type) (b : Bool) : ∃ (m : ℕ) (R : Fin m → Set ((j : Fin 0) → X j)),
    m ≤ 1 ∧ ∀ x, ∃! t, x ∈ R t := by
  obtain ⟨m, R, _, hm, hp, _, _⟩ := exists_monochromatic_cylinder_partition
    (X := X) (DecisionTree.leaf b)
  exact ⟨m, R, by simpa [depth] using hm, hp⟩
