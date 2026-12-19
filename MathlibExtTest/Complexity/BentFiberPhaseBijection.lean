/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BentFiberPhaseBijection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (L : BoolCube n → Finset (Fin n)) (g : BoolCube n → ℝ) (hg : ∀ y, |g y|=1)
    (A : Finset (Fin n)) (miss : ∀ y,L y≠A) :
    ¬ ∀ A B : Finset (Fin n), |𝔼 y,𝔼 x : BoolCube n,
      g y*cubeChi n (L y) x*(cubeChi n A x*cubeChi n B y)|=1/(2:ℝ)^n := by
  intro h; obtain ⟨y,e⟩ := ((bent_fiber_phase_bijection L g hg).2.1.mp h).2 A; exact miss y e
