/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.SteppingStoneEquilibrium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the equilibrium correlations of the stepping-stone model

The example specializes
`WantedExt.Biology.SteppingStoneEquilibriumWanted.stepping_stone_equilibrium` to $m_1 = 3/5$ and
$m_\infty = 2/5$, where $\alpha = 0$, $\beta = 3/10$, $R_1 = R_2 = 4/5$, $\lambda_2 = 1/3$,
$\lambda_4 = -1/3$ and $C_2 = C_4 = 1/2$. Every admissible correlation sequence then has
$r_1 = 0$ and $r_2 = 1/9$.
-/

open scoped Topology

namespace DomainsTest.Biology.PopulationGenetics.SteppingStoneEquilibrium

example (r : ℕ → ℝ) (hr₀ : r 0 = 1) (hr_lim : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_rec : ∀ k : ℕ, 2 ≤ k → -(41 / 50) * r k + 9 / 100 * (r (k + 2) + r (k - 2)) = 0)
    (hr_boundary : -(41 / 50) * r 1 + 9 / 100 * (r 3 + r 1) = 0) :
    r 1 = 0 ∧ r 2 = 1 / 9 := by
  have h := WantedExt.Biology.SteppingStoneEquilibriumWanted.stepping_stone_equilibrium
    (3 / 5) (2 / 5) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  have hsqrt : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hclosed := (h.2.2 r hr₀ hr_lim
    (fun k hk => by have := hr_rec k hk; norm_num; linarith)
    (by norm_num; linarith)).1
  have h1 := hclosed 1
  have h2 := hclosed 2
  norm_num [hsqrt] at h1 h2
  exact ⟨h1, h2⟩

end DomainsTest.Biology.PopulationGenetics.SteppingStoneEquilibrium
