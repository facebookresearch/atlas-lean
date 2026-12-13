/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DualSideLengthsOfFiveNormalizedLatticeTriangles

import Mathlib

open MetaMathlibExt

example : ∃ a b c h : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a * h = a + b + c ∧ a + b + c ≤ 9 := by
  obtain ⟨a, b, c, h, ha, hb, hc, eq, lim, _⟩ :=
    dual_side_lengths_of_five_normalized_lattice_triangles.2 2
  exact ⟨a, b, c, h, ha, hb, hc, eq, lim⟩
