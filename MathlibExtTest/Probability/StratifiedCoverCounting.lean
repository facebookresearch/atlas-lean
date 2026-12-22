/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StratifiedCoverCounting
import Mathlib.Tactic

/-! # Overlap and an allocation that beats equal stratification

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, count DNF assignments using occurrence samples. The fixed-row budgets below are a local finite diagnostic. -/

open Finset ProbabilityTheory.StratifiedCoverCounting
open scoped BigOperators
namespace StratifiedCoverCountingTest

private def rows : Fin 3 → Finset (Fin 6) := ![{0,1},{1,2,3},{2,3,4,5}]
private def owner (x : Fin 6) : Fin 3 := if x < 2 then 0 else if x < 4 then 1 else 2
private def n : Fin 3 → ℕ := ![1,2,3]

-- Each row owns two outcomes, so the three variance numerators are 0, 2 and 4.
-- Both allocations cost six draws. The row of size two needs no extra draw.
example : 𝔼 x, estimate rows owner n x = 6 ∧
    𝔼 x, (estimate rows owner n x - 6)^2 = 7/3 ∧
    𝔼 x, (estimate rows owner (fun _ ↦ 2) x - 6)^2 = 3 := by
  have hr : ∀ i, (rows i).Nonempty := by decide +kernel
  have hc : ∀ x, x ∈ rows (owner x) := by decide +kernel
  have a : ∀ i : Fin 3, (univ.filter fun x ↦ owner x = i).card = 2 := by decide +kernel
  have H := cover rows hr owner hc n (by decide)
  have J := cover rows hr owner hc (fun _ ↦ 2) (by decide)
  norm_num [a,Fin.sum_univ_three,rows,n] at H J
  exact ⟨H.1,H.2,J.2⟩

-- Extra budget must go to the only row with nonzero variance; a second sample halves it.
example : cost (![0,6] : Fin 2 → ℝ) ![1,2] = 3 ∧ cost (![0,6] : Fin 2 → ℝ) ![2,1] = 6 := by
  norm_num [cost,Fin.sum_univ_two]

end StratifiedCoverCountingTest
