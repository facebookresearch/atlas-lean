/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryBranchOfTheLevelElevenOrdinaryDiscriminant

import Mathlib

open Finset

example :
    let D {s : ℕ} (w : ZMod (3 ^ s)) := 6 + 2 * w + 11 * w ^ 2 + 8 * w ^ 3 + 4 * w ^ 4
    let zeros (s : ℕ) := univ.filter fun w : ZMod (3 ^ s) ↦ 3 ∣ w.val ∧ D w = 0
    zeros 2 = {6} ∧ zeros 3 = {15} ∧ zeros 4 = {42} ∧ zeros 5 = {204} := by
  intro D zeros
  have one (s : ℕ) (r : ZMod (3 ^ s)) (h : ∀ x : ZMod (3 ^ s),
      (3 ∣ x.val ∧ D x = 0) ↔ x = r) : zeros s = {r} := by
    ext x; simpa [zeros] using h x
  exact ⟨one _ _ (by decide +kernel), one _ _ (by decide +kernel),
    one _ _ (by decide +kernel), one _ _ (by decide +kernel)⟩
