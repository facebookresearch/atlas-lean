/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SimultaneousFermatPseudoprimesThroughThirtyThousand

import Mathlib

example : IsLeast {b : ℕ | 0 < b ∧ ¬b ^ 2701 ≡ b [MOD 2701]} 5 := by
  have h := MetaMathlibExt.simultaneous_fermat_pseudoprimes_through_thirty_thousand.2.2.2.2
  exact h 2701 (by decide)
