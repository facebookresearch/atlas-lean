/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeSignErasureBudget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (unit : ∀ x, f x^2 = 1) (k : ℕ) (hk : k ≤ 2^n)
    (h : BoolCube n → ℝ) (fit : k ≤ (univ.filter (fun x => f x * h x ≤ 0)).card) :
    (k : ℝ) ≤ ∑ x, (h x - f x)^2 := by
  have nz (x) : f x ≠ 0 := by intro e; simpa [e] using unit x
  obtain ⟨A,mem,_,least,_⟩ := cube_sign_erasure_budget f nz k hk
  have le := least.2 (show ∃ g : BoolCube n → ℝ,
    k ≤ (univ.filter (fun x => f x*g x ≤ 0)).card ∧
    (∑ x, (g x-f x)^2) = ∑ x, (h x-f x)^2 from ⟨h,fit,rfl⟩)
  simpa [unit,(mem_powersetCard.mp mem).2] using le
