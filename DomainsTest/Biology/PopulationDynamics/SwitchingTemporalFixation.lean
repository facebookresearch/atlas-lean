/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SwitchingTemporalFixation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary and order checks for alternating-network fixation -/

open Finset Matrix SwitchingTemporalFixation
open Domains.Biology.Ecology.BdDbMoran

namespace SwitchingTemporalFixationTest

-- With one vertex the initial mutant already occupies the entire population.
private noncomputable def single : Network (Fin 1) where
  weight := 1
  nonneg := by intro i j; simp [Matrix.one_apply]; split <;> norm_num
  symm := Matrix.isSymm_one
  strength_pos := by intro i; simp [Matrix.one_apply]

example (A B : Network (Fin 1)) {r : ℝ} (hr : 0 < r) {t : ℕ} (ht : t ≠ 0) :
    fixation A B r t = 1 := by
  have hc : JointlyConnected A B := ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  obtain ⟨_, hu, _⟩ := (fixation_system_iff A B hr ht hc _).mp rfl
  have h : ({0} : Finset (Fin 1)) = univ := by decide
  simpa [fixation, Fin.sum_univ_one, h] using hu

-- A zero-length block does nothing; in particular it is not a fast-switching limit.
example : period single single 1 0 = 1 := by simp [period]

end
