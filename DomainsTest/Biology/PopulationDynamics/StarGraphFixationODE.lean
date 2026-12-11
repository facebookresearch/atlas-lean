/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.StarGraphFixationODE
import Mathlib.Tactic.NormNum

/-! # Fixation on the two-vertex star and a frequency-dependent transition -/

open StarGraphFixation

-- A state-dependent fitness distinguishes the frequency including the mutant centre from the
-- leaf frequency: on three vertices and no mutant leaves the two arguments are 1/3 and 0.
example : flip (fun _ => 0) (fun x => 3 * x) (mesh 2) true 0 = 2 / 5 := by
  norm_num [flip, mesh, flipFraction]

-- For neutral fitness on the two-vertex star, either single-mutant placement fixes with
-- probability exactly one half, not just within a uniform approximation error.
example : fixation (fun _ => 0) (fun _ => 0) 1 true 0 = 1 / 2 ∧
    fixation (fun _ => 0) (fun _ => 0) 1 false 1 = 1 / 2 := by
  obtain ⟨he, hf, _, h⟩ := exact_system (m := 1) (ψ₁ := fun _ => 0) (ψ₂ := fun _ => 0)
    (fun _ _ => by norm_num)
  obtain ⟨hc, hr⟩ := h 0 (by decide)
  norm_num [flip, mesh, flipFraction, he, hf] at hc hr
  exact ⟨hc, hr⟩
