/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BeltramiRetinotopicSmoothing
import Mathlib.Tactic.NormNum

open Complex RetinotopicSmoothing

noncomputable section

private def corners : Fin 3 → ℂ := ![0, 1, I]

private def triangle : Mesh (Fin 3) Unit where
  u := corners
  corner _ := id
  positive _ := by norm_num [det_edgeFrame, corners, Function.comp_def]

-- The finite supremum accepts the reference triangle and rejects a fold or a collapse.
example : triangle.Admissible corners := by
  rw [triangle.admissible_iff]
  exact triangle.positive

example : ¬ triangle.Admissible ![0, I, 1] := by
  intro h
  have ht := (triangle.admissible_iff _).1 h ()
  norm_num [det_edgeFrame, triangle, Function.comp_def] at ht

example : ¬ triangle.Admissible ![0, 1, 2] := by
  intro h
  have ht := (triangle.admissible_iff _).1 h ()
  norm_num [det_edgeFrame, triangle, Function.comp_def] at ht

-- The published strict projection trigger fixes the unit circle, not just its interior.
example (ε : {r : ℝ // 0 < r}) : chopped ε I = I := by simp [chopped]

-- Zero confidence does not remove the smoothness cost. A constant fit still has zero energy,
-- but it is inadmissible because its target face collapses.
example (z : ℂ) (s : {r : ℝ // 0 < r}) :
    triangle.energy (fun _ => z) (fun _ => 0) s (fun _ => z) = 0 := by
  simp [Mesh.energy, Mesh.faceDifferential, edgeFrame, Function.comp_def]
