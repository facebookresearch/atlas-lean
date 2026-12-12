/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.StommelGyre
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-!
# Checks for Stommel's barotropic gyre equation

The subtype's clauses are read back on the unit basin with unit parameters and zero surface
stress: the solution predicate unfolds to its defining conjunction, and the zero streamfunction,
which satisfies the zero-drag balance, has vanishing zonal stress-curl integral.
-/

open Set
open scoped ContDiff

namespace EarthScience

/-- Unit basin, unit depth, density and beta, and zero surface stress. -/
private noncomputable def unitBasin :=
  stommelGyreEquation 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos (fun _ _ => 0)
    contDiffOn_const (fun _ _ => rfl)

-- A solution has nonnegative drag.
example (r : ℝ) (ψ : ℝ × ℝ → ℝ) (h : unitBasin.1 r ψ) : 0 ≤ r :=
  ((unitBasin.2.1 r ψ).1 h).1

-- With zero stress, the zonal stress-curl integral vanishes for the zero streamfunction.
example : ∫ x in (0 : ℝ)..1,
    (derivWithin (fun x => (fun _ : ℝ × ℝ => (0 : ℝ)) (x, (1 / 2 : ℝ))) (Icc 0 1) x -
      derivWithin (fun y => (fun _ : ℝ × ℝ => (0 : ℝ)) (x, y)) (Icc 0 1) (1 / 2)) = 0 :=
  unitBasin.2.2.2.2.2 (fun _ => 0) contDiffOn_const (fun p _ => by simp)
    (fun _ _ => ⟨rfl, rfl⟩) (1 / 2) ⟨by norm_num, by norm_num⟩

end EarthScience
