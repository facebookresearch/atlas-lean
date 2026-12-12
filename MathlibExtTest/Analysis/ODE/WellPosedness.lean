/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.WellPosedness

/-!
# Tests for well-posedness and stability of an ODE on a set

An equilibrium as a constant solution in a set, uniqueness from well-posedness, and a point that
no solution in the set starts near, which is then stable relative to the set.
-/

namespace MathlibExtTest.Analysis.ODE.WellPosedness

open MathlibExt.Analysis.ODE Set

/-- The origin is a constant solution of `x' = -x` in `[0, ∞)`. -/
example : IsSolutionIn (fun x : ℝ => -x) (Ici 0) (fun _ => 0) :=
  isSolutionIn_const (by simp) (mem_Ici.2 le_rfl)

/-- On a set where the ODE is well posed, a solution in the set that starts at an equilibrium is
constant on `[0, ∞)`. -/
example {f : ℝ → ℝ} {K : Set ℝ} (h : IsWellPosedOn f K) {p : ℝ} (hf : f p = 0) (hp : p ∈ K)
    {x : ℝ → ℝ} (hx : IsSolutionIn f K x) (h0 : x 0 = p) (t : ℝ) (ht : 0 ≤ t) : x t = p :=
  h.eqOn_Ici hx (isSolutionIn_const hf hp) h0 ht

/-- Stability relative to the empty set holds vacuously: no path is a solution in `∅`. -/
example (f : ℝ → ℝ) (p : ℝ) : IsLyapunovStableIn f ∅ p := fun _ _ =>
  ⟨1, one_pos, fun _ hx => absurd (hx.2 0 le_rfl) (notMem_empty _)⟩

end MathlibExtTest.Analysis.ODE.WellPosedness
