/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.UnrestrictedExactLearning
import Mathlib.Tactic.NormNum

open Cslib.MachineLearning.PACLearning Finset
open scoped BigOperators

example (learner : (Fin 1 → Bool × Bool) → Bool → Bool) :
    (𝔼 f : Bool → Bool, if learner (fun _ => (false,f false)) = f then (1:ℝ) else 0) ≤ 1/2 := by
  have h := (unrestricted_exact_recovery (X := Bool) 1).1 learner (fun _ => false)
  have card : ((univ.image (fun _ : Fin 1 => false))ᶜ : Finset Bool).card = 1 := by decide
  simpa only [card,pow_one] using h
