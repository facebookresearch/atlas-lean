/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA000224.Statement
import Mathlib.Tactic.NormNum

open OpenConjectures.NumberTheory.OeisA000224

/-- Literal sequence values detect indexing, coefficient and sign errors. -/
example : a 0 = 1 := by decide +kernel
example : a 1 = 1 := by decide +kernel
example : a 2 = 2 := by decide +kernel
example : a 3 = 2 := by decide +kernel
example : a 4 = 2 := by decide +kernel
example : a 5 = 3 := by decide +kernel
example : ¬ ((1 : ℕ).Prime ↔ 1 ^ 2 ≡ 1 [MOD a 1 * (a 1 - 1)]) := by decide +kernel

/-- Source-domain instances exercise the claim and excluded boundaries. -/
example (h : oddPrimeCriterion) : 3 ^ 2 ≡ 1 [MOD a 3 * (a 3 - 1)] :=
  (h 3 (by decide +kernel)).mp ⟨by decide +kernel, by decide +kernel⟩
example : ¬ ((2 : ℕ).Prime ∧ (2 : ℕ) ≠ 2) := by decide +kernel
example : ¬ (4 ^ 2 ≡ 1 [MOD a 4 * (a 4 - 1)]) := by decide +kernel
