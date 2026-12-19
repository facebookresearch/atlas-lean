/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.FPUT
import Mathlib.Tactic.NormNum

/-! # Fixed-wall and anharmonic checks for the FPUT chain -/

open FPUT

-- One moving site: the opposite cubic terms cancel even when both coefficients are nonzero.
example : hamiltonian 7 2 ![2] ![4] = 28 := by rw [hamiltonian_one]; norm_num

-- Two moving sites: the right spring and the left wall pull with opposite signs.
example : force 1 0 ![1, 3] 0 = 4 := by
  change tension 1 0 (3 - 1) - tension 1 0 (1 - 0) = 4
  norm_num [tension]

-- The total mode energy is the harmonic energy, not the full anharmonic energy.
example : modeEnergy ![2] ![4] 0 = 12 := by
  have h := sum_modeEnergy (![2] : Fin 1 → ℝ) (![4] : Fin 1 → ℝ)
  rw [Fin.sum_univ_one, hamiltonian_one] at h
  norm_num at h ⊢
  exact h
