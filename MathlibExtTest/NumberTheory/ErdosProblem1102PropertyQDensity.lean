/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.ErdosProblem1102PropertyQDensity

/-! # Tests for the property-Q upper density bound -/

open MathlibExt.NumberTheory.ErdosProblem1102Wanted

-- The initial segment 0, 1, 2, 3 obstructs every shift n ≥ 4 for the identity sequence.
example (n : ℕ) (hn : 4 ≤ n) : ∃ a < 4, a < n ∧ ¬Squarefree (n + a) := by
  let a := (4 - n % 4) % 4
  have ha : a < 4 := Nat.mod_lt _ (by decide)
  refine ⟨a, ha, ha.trans_le hn, fun hs ↦ ?_⟩
  have hdiv : 4 ∣ n + a := by dsimp [a]; omega
  exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two hdiv

-- Omitting 1 modulo 4 and 2 modulo 9 leaves 3 × 8 classes in one block of length 36.
example : ((Finset.range 36).filter fun n ↦ n % 4 ≠ 1 ∧ n % 9 ≠ 2).card = 24 := by
  decide

example : upperDensityQ := upperDensityQ_holds
