/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DecisionListThreshold

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech.OSSS

-- A read at the root may immediately accept and leave a list in the other branch.
example {n : ℕ} (i : Fin n) (D : DecisionTree (Fin n)) (h : IsListShaped D) :
    ∃ (c : ℤ) (w : Fin n → ℤ), ∀ x, (DecisionTree.node i (.leaf true) D).eval x = true ↔
      0 < c + ∑ j, if x j then w j else 0 :=
  decision_list_integer_threshold _ ⟨trivial,h,Or.inl ⟨true,rfl⟩⟩
