/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VoteAgreementMaximizers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (p : ∀ x : BoolCube n, (0 < ∑ i, cubeVal (x i)) → f x = 1)
    (m : ∀ x : BoolCube n, (∑ i, cubeVal (x i)) < 0 → f x = -1) :=
  (vote_agreement_maximizers f sg).2.2.mpr (fun x => ⟨p x, m x⟩)
