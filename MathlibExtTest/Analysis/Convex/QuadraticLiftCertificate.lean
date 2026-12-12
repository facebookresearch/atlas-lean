/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.QuadraticLiftCertificate

@[expose] public section

open Matrix

-- Strict positivity cannot be weakened to nonnegativity: value zero coexists with a
-- feasible rank-one point. The entrywise multiplier may have nonzero diagonal.
example (e : Fin 1 → ℝ) (he : e ⬝ᵥ e = 1) :
    QuadraticLiftFeasible (fun _ : Unit => 0) (0 : Matrix (Fin 1) (Fin 1) ℝ) e
        (vecMulVec e e) ∧
      QuadraticLiftDualFeasible (fun _ : Unit => 0) (0 : Matrix (Fin 1) (Fin 1) ℝ) e
        0 1 0 0 0 := by
  constructor
  · exact QuadraticLiftFeasible.of_vecMulVec he (by simp) (by simp)
  · refine ⟨by simp, isSymm_one, ?_, PosSemidef.zero, by simp⟩
    intro i j
    simp [Matrix.one_apply, Subsingleton.elim i j]

-- A concrete normalizing vector meets the premise above, unlike the zero vector.
example : (Pi.single 0 1 : Fin 1 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
