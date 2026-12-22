/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeWordNoiseMinimum
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (q : ℝ) (pq : 0<q) (uq : q<1) : 3*q^4 < q^6+q^2+q^4 := by
  have h := (three_word_noise_minimum 6 (by decide) q pq uq).1 4 2 0 (by decide)
  norm_num at h
  rcases h with ⟨le,ne⟩; linarith only [lt_of_le_of_ne le (Ne.symm ne)]
