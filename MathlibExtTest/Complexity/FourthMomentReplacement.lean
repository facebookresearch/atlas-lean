/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourthMomentReplacement
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {A : Type*} [Fintype A] [Nonempty A] (X Y : Fin 1 → A → ℝ)
    (mom : ∀ i (k : ℕ), k ≤ 3 → (𝔼 a, X i a^k) = 𝔼 a, Y i a^k) :=
  fourth_moment_replacement X Y (fun x => 3*x 0-2)
    (by intro x i t; fin_cases i; simp [sub_eq_add_neg,add_comm]) mom
