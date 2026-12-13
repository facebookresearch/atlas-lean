/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedRelationsForTheRoundedGenusTwoRegulator

import Mathlib

example : ¬ ∃ i j : ℤ, (-35 / 2 : ℚ) = i ∧ (3 / 2 : ℚ) = j := by
  intro h
  have e := MetaMathlibExt.bounded_relations_for_the_rounded_genus_two_regulator.2.2.2.2.2.2
  exact e (-35 / 2) (3 / 2) ⟨h, 0, 0, by norm_num, by norm_num⟩
