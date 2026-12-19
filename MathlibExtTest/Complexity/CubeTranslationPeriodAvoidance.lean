/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeTranslationPeriodAvoidance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (C : Type*) [Fintype C] [DecidableEq C] (D : Finset (Fin n → ZMod 2))
    (zero : 0 ∈ D) :
    (∑ S∈D.powerset, (-1:ℤ)^S.card * Fintype.card C ^
      Nat.card ((Fin n → ZMod 2) ⧸ AddSubgroup.closure (S : Set (Fin n → ZMod 2)))) = 0 := by
  have e := (cube_translation_period_avoidance C D).2
  rw [←e]; suffices h : (univ.filter (fun f : (Fin n → ZMod 2) → C =>
    ∀ d∈D, ¬∀ x, f (x+d) = f x)) = ∅ by rw [h]; simp
  apply filter_eq_empty_iff.mpr; intro f _ no; exact no 0 zero (by simp)
