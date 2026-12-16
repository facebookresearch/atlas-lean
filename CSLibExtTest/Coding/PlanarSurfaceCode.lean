/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PlanarSurfaceCode

/-! Boundary and non-periodicity tests on the five- and thirteen-qubit planar patches. -/

open Cslib.CodingTheory.PlanarSurfaceCode

-- The smallest patch has five qubits, two sites and two faces (no identification of free ends).
example : Fintype.card (Edge 0) = 5 ∧ Fintype.card (Site 0) = 2 ∧ Fintype.card (Face 0) = 2 := by
  decide

-- At L = 2 the two smooth sides give different stars; the two rough sides give different faces.
example : star (n := 0) (0, 0) ≠ star (n := 0) (1, 0) ∧
    plaquette (n := 0) (0, 0) ≠ plaquette (0, 1) := by decide

-- At L = 3 the middle column has a four-body site check; the outer columns have three.
example : (star (n := 1) (0, 0)).card = 3 ∧ (star (n := 1) (1, 0)).card = 4 ∧
    (star (n := 1) (2, 0)).card = 3 := by decide

-- The analogous truncation for plaquettes occurs in rows, not columns.
example : (plaquette (n := 1) (0, 0)).card = 3 ∧ (plaquette (n := 1) (0, 1)).card = 4 ∧
    (plaquette (n := 1) (0, 2)).card = 3 := by decide

-- A dangling link meets the first physical site but is not on the opposite boundary face.
example : Sum.inr (0, 0) ∈ star (n := 1) (0, 0) ∧ Sum.inr (0, 0) ∈ plaquette (n := 1) (0, 0) ∧
    Sum.inr (0, 0) ∉ plaquette (n := 1) (0, 2) := by decide

-- The logical strings have length three and meet once, on the qubit with both specified indices.
example : (column (n := 1) 2).card = 3 ∧ (cut (n := 1) 1).card = 3 ∧
    column (n := 1) 2 ∩ cut 1 = {Sum.inr (2, 1)} := by decide
