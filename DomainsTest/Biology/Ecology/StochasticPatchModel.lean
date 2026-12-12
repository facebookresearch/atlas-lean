/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.StochasticPatchModel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the stochastic patch model definitions

Witnesses for the declarations of `Domains.Biology.Ecology.StochasticPatchModel`:

* the Beverton–Holt response `2 / (1 + x)` has the fixed point `1` in a single patch;
* the dispersal matrix `(1 - η) I + η U_2` has the column sums `1` and, for `η = 1`, is primitive;
* the coordinates of the product measure of Dirac masses at the constant environment with `r = 2`,
  `κ = 1` and all the dispersal weights `1 / 2` form an i.i.d. sequence.
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.Ecology.StochasticPatchModel

namespace DomainsTest.Biology.Ecology.StochasticPatchModel

/-- In a single patch with no dispersal loss the Beverton–Holt response `2 / (1 + x)` has the
fixed point `1`. -/
example : patchStep (n := 1) (Matrix.of fun _ _ => (1 : ℝ)) (fun _ => bhGrowth 2 1)
    (fun _ => 1) = fun _ => 1 := by
  ext i
  simp [patchStep, bhGrowth]
  norm_num

/-- The columns of the dispersal matrix `(1 - η) I + η U_2` sum to `1`. -/
example (η : ℝ) (j : Fin 2) : ∑ i, uniformDispersal 2 η i j = 1 := by
  fin_cases j <;> simp [uniformDispersal, Fin.sum_univ_two] <;> ring

/-- Complete mixing is primitive. -/
example : IsPrimitiveMatrix (uniformDispersal 2 1) := by
  refine ⟨fun i j => ?_, 1, fun i j => ?_⟩ <;> simp [uniformDispersal]

/-- The constant environment: `r = 2`, `κ = 1`, all the dispersal weights `1 / 2`. -/
noncomputable def env : PatchEnv 2 := (fun _ => 2, fun _ => 1, fun _ _ => 1 / 2)

/-- The coordinates of the product of Dirac masses form an i.i.d. sequence. -/
example : IsIID (Measure.infinitePi fun _ : ℕ => Measure.dirac env)
    (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) := by
  refine ⟨fun t => measurable_pi_apply t, ?_, fun t => ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.dirac env) (X := fun _ => id)
      (fun _ => measurable_id)
  · refine ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

end DomainsTest.Biology.Ecology.StochasticPatchModel
