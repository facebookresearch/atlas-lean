/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA375178.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA375178

example : oddMultichoosePowerSum 1 0 = 0 := by
  simp only [oddMultichoosePowerSum, Nat.multichoose_eq]
  decide +kernel
example : oddMultichoosePowerSum 1 1 = 1 := by
  simp only [oddMultichoosePowerSum, Nat.multichoose_eq]
  decide +kernel
example : oddMultichoosePowerSum 1 2 = 9 := by
  simp only [oddMultichoosePowerSum, Nat.multichoose_eq]
  decide +kernel
example : oddMultichoosePowerSum 1 3 = 244 := by
  simp only [oddMultichoosePowerSum, Nat.multichoose_eq]
  decide +kernel

example : oddMultichoosePowerSum 0 3 = 10 := by
  simp only [oddMultichoosePowerSum, Nat.multichoose_eq]
  decide +kernel
example (h : odd_multichoose_power_supercongruence) :
    Nat.ModEq (7 ^ 9) (oddMultichoosePowerSum 1 49) (oddMultichoosePowerSum 1 7) := by
  have claim : ∀ m r p : ℕ, 1 ≤ m → 2 ≤ r → p.Prime → 2 * m + 5 ≤ p →
      Nat.ModEq (p ^ (3 * r + 2 * m + 1)) (oddMultichoosePowerSum m (p ^ r))
        (oddMultichoosePowerSum m (p ^ (r - 1))) := h
  exact claim 1 2 7 (by decide) (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : odd_multichoose_power_supercongruence) :
    (∀ m r p : ℕ, 1 ≤ m → 2 ≤ r → p.Prime → 2 * m + 5 ≤ p →
    Nat.ModEq (p ^ (3 * r + 2 * m + 1)) (oddMultichoosePowerSum m (p ^ r))
      (oddMultichoosePowerSum m (p ^ (r - 1)))) := by
  exact h

example (h :
    (∀ m r p : ℕ, 1 ≤ m → 2 ≤ r → p.Prime → 2 * m + 5 ≤ p →
    Nat.ModEq (p ^ (3 * r + 2 * m + 1)) (oddMultichoosePowerSum m (p ^ r))
      (oddMultichoosePowerSum m (p ^ (r - 1))))) : odd_multichoose_power_supercongruence := by
  exact h
