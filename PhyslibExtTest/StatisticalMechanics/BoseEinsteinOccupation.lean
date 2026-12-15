/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.BoseEinsteinOccupation
import Mathlib.Tactic.NormNum

/-!
# Tests for the Bose–Einstein occupation of independent modes

Two modes, a one-mode limit of the convergence criterion, and the Physlib bridge.

## i. Overview

The modes `Fin 2` have energies `1` and `2`, at `β = 1` and `μ = 0`. The tests read off the
factorized grand partition function, the mean occupation of each mode, and the variance, and
check that the series diverges at `μ = 1`, the ground-mode energy, and converges below it. A
counting-measure Physlib ensemble on the configurations exists, so the bridge lemma is not
vacuous. All test lemmas are private.

## ii. Key results

The tests check `Ξ = (1 - e⁻¹)⁻¹ (1 - e⁻²)⁻¹`, `⟨n₀⟩ = 1 / (e - 1)`, the variance
`n_B (1 + n_B)` of `n₀`, divergence at `μ = 1` and convergence at `μ = 1 / 2`, and the bridge
for an explicit ensemble.

## iii. Table of contents

- A. Two modes
- B. The convergence criterion
- C. The Physlib bridge

## iv. References

D. Tong, *Statistical Physics*, University of Cambridge Part II Mathematical Tripos lecture
notes, §3.5.1.
-/

open Real BoseEinsteinOccupation

namespace BoseEinsteinOccupationTest

/-! ## A. Two modes -/

private def ε₂ : Fin 2 → ℝ := ![1, 2]

private lemma inf'_ε₂ : Finset.univ.inf' Finset.univ_nonempty ε₂ = 1 := by
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ 0)
  · simp [Finset.le_inf'_iff, Fin.forall_fin_two, ε₂]

private lemma hμ₂ : (0 : ℝ) < Finset.univ.inf' Finset.univ_nonempty ε₂ := by
  rw [inf'_ε₂]; norm_num

-- The grand partition function factorizes over the two modes.
private lemma grand_partition_two :
    ∑' n : Fin 2 → ℕ, exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ))) =
      1 / (1 - exp (-1)) * (1 / (1 - exp (-2))) := by
  have h := ((boseEinstein_occupation ε₂ one_pos hμ₂).1).2.1
  simp only at h
  rw [h, Fin.prod_univ_two]
  norm_num [ε₂]

-- The ground mode has mean occupation `1 / (e - 1)`.
private lemma mean_ground :
    HasSum (fun n : Fin 2 → ℕ =>
      exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ))) /
        (∑' n : Fin 2 → ℕ, exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ)))) * n 0)
      (1 / (exp 1 - 1)) := by
  have h := (boseEinstein_occupation ε₂ one_pos hμ₂).2.2.1 0
  simpa [ε₂] using h

-- The variance of the ground-mode occupation is `n_B (1 + n_B)`.
private lemma variance_ground :
    let P := fun n : Fin 2 → ℕ => exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ))) /
      ∑' n : Fin 2 → ℕ, exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ)))
    ∑' n, P n * (n 0 : ℝ) ^ 2 - (∑' n, P n * (n 0 : ℝ)) ^ 2 =
      1 / (exp 1 - 1) * (1 + 1 / (exp 1 - 1)) := by
  have h := ((boseEinstein_occupation ε₂ one_pos hμ₂).2.2.2.2.2.2 0).2.1
  simpa [ε₂] using h

/-! ## B. The convergence criterion -/

-- At the ground-mode energy the grand-canonical series diverges.
private lemma diverges_at_ground :
    ¬ Summable (fun n : Fin 2 → ℕ =>
      exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 1 * ∑ k, (n k : ℝ)))) := by
  have h := ((boseEinstein_occupation ε₂ one_pos hμ₂).1).2.2 1
  rw [inf'_ε₂] at h
  exact fun hs => lt_irrefl _ (h.1 hs)

-- Below it the series converges.
private lemma converges_below_ground :
    Summable (fun n : Fin 2 → ℕ =>
      exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - (1 / 2) * ∑ k, (n k : ℝ)))) := by
  have h := ((boseEinstein_occupation ε₂ one_pos hμ₂).1).2.2 (1 / 2)
  rw [inf'_ε₂] at h
  exact h.2 (by norm_num)

/-! ## C. The Physlib bridge -/

open MeasureTheory in
-- The counting-measure ensemble on the configurations, with energy `E - 0 * N`.
private noncomputable def ensemble₂ : CanonicalEnsemble (Fin 2 → ℕ) where
  energy n := ∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ)
  dof := 0
  μ := Measure.count
  energy_measurable := measurable_of_countable _

private lemma bridge (kB : BoltzmannConstant) :
    ∑' n : Fin 2 → ℕ, exp (-1 * (∑ k, (n k : ℝ) * ε₂ k - 0 * ∑ k, (n k : ℝ))) =
      ensemble₂.mathematicalPartitionFunction kB (Temperature.ofβ kB (1 : ℝ).toNNReal) :=
  tsum_weight_eq_mathematicalPartitionFunction ε₂ one_pos
    (fun k => by fin_cases k <;> simp [ε₂]) kB ensemble₂ rfl rfl

end BoseEinsteinOccupationTest
