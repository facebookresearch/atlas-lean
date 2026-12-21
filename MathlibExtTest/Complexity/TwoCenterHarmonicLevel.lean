/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoCenterHarmonicLevel
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (a : Finset I → ℝ) (t : ℝ) (pt : t ≠ 0)
    (balanced : ∀ i : I, (∑ S ∈ (univ : Finset I).powersetCard 2 with {i} ⊆ S, a S) = 0)
    (x : I → ℝ) : (∑ S ∈ (univ : Finset I).powersetCard 2, a S * ∏ i ∈ S, (x i+t)) =
      ∑ S ∈ (univ : Finset I).powersetCard 2, a S * ∏ i ∈ S, x i := by
  apply (two_center_harmonic_level 2 (by decide) a t pt).2.2 _ t x
  intro T h; obtain ⟨i, rfl⟩ := card_eq_one.mp (show T.card = 1 from h)
  exact balanced i
