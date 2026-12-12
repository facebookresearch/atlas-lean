/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeGaps

example : ∃ m ≥ 100, ∀ i < 10, ¬Squarefree (m + i) := Nat.exists_interval_not_squarefree 10 100

#print axioms Nat.exists_squarefree_gap_ge
