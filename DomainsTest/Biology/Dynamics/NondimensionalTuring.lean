/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NondimensionalTuring
import Mathlib.Tactic.NormNum

/-!
# Tests for the nondimensional Turing conditions

For `F = 3`, `G = 2`: Turing's conditions hold for `D = 8`, where `D_c = (1 + √3)² < 8`, the band
of unstable squared wavenumbers is `(1/4, 1/2)`, the mode with `k² = 3/8` is unstable, and the
first Neumann mode of `[0, 8π/5]` is unstable; they fail for `D = 2`, where no mode is unstable.
-/

namespace DomainsTest.Biology.Dynamics.NondimensionalTuring

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns
open WantedExt.Biology.NondimensionalTuringWanted

private theorem sqrt_eight_lt_three : Real.sqrt 8 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem turing_three_two_eight : 2 * Real.sqrt (8 * (3 - 2)) < 8 - 2 := by
  norm_num
  linarith [sqrt_eight_lt_three]

-- The conditions hold for `D = 8`: the state is stable without diffusion and some mode is unstable.
example : (nondimJacobian 3 2).IsHurwitz ∧ ∃ k : ℝ, IsUnstableMode (nondimJacobian 3 2) 1 8 k :=
  ((nondimensional_turing_conditions (by norm_num) (by norm_num) (by norm_num)).1).2
    ⟨by norm_num, by norm_num, turing_three_two_eight⟩

-- The dispersion polynomial at `k = 1`: `8 - 6 + 1 = 3`.
example : (modeMatrix (nondimJacobian 3 2) 1 8 1).det = 3 := by
  rw [(nondimensional_turing_conditions (F := 3) (G := 2) (D := 8) (by norm_num) (by norm_num)
    (by norm_num)).2.1 1]
  norm_num

-- The band is `(1/4, 1/2)`, so the mode with `k² = 3/8` is unstable.
example : IsUnstableMode (nondimJacobian 3 2) 1 8 (Real.sqrt (3 / 8)) := by
  rw [(nondimensional_turing_conditions (F := 3) (G := 2) (D := 8) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 (by norm_num) (by norm_num) turing_three_two_eight,
    Real.sq_sqrt (by norm_num)]
  norm_num [sqrt_four]

-- The first Neumann mode of `[0, 8π/5]` has `k² = 25/64`, inside the band.
example : ∃ n : ℕ, 1 ≤ n ∧
    IsUnstableMode (nondimJacobian 3 2) 1 8 (neumannWavenumber (8 * Real.pi / 5) n) := by
  have hL : 0 < 8 * Real.pi / 5 := by positivity
  have h := ((nondimensional_turing_conditions (F := 3) (G := 2) (D := 8) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.1 _ hL).2
  refine (h ⟨by norm_num, by norm_num, turing_three_two_eight, 1, le_rfl, ?_⟩).2
  have hk : ((1 : ℕ) * Real.pi / (8 * Real.pi / 5)) = 5 / 8 := by
    field_simp
    norm_num
  rw [hk]
  norm_num [sqrt_four]

-- The critical ratio `D_c = (1 + √3)²` is below `8`.
example : (Real.sqrt (3 - 2) + Real.sqrt 3) ^ 2 < 8 :=
  ((nondimensional_turing_conditions (F := 3) (G := 2) (D := 8) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.1 (by norm_num) (by norm_num)).1 turing_three_two_eight

-- For `D = 2` the conditions fail (`D - G = 0`), so no mode of the kinetically stable state is
-- unstable.
example : ¬ ∃ k : ℝ, IsUnstableMode (nondimJacobian 3 2) 1 2 k := by
  intro hk
  have hH : (nondimJacobian 3 2).IsHurwitz :=
    (((nondimensional_turing_conditions (F := 3) (G := 2) (D := 8) (by norm_num) (by norm_num)
      (by norm_num)).1).2 ⟨by norm_num, by norm_num, turing_three_two_eight⟩).1
  have h := ((nondimensional_turing_conditions (F := 3) (G := 2) (D := 2) (by norm_num)
    (by norm_num) (by norm_num)).1).1 ⟨hH, hk⟩
  have := h.2.2
  norm_num at this
  linarith [Real.sqrt_nonneg 2]

end DomainsTest.Biology.Dynamics.NondimensionalTuring
