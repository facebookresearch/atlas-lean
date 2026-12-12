/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.PCRObservabilityThreshold

/-!
# Tests for the observability threshold of real-time PCR

Every definition is evaluated directly with asymmetric parameters.

* `replicationProb (1/2) 3 1 = 3/8`, not `1/8` (`v z / (K + z)`) or `1/2`.
* `meanMap (1/3) 1 = 7/6`, not the linearization `4/3`, and `meanMap (1/3) 2 = 20/9`.
* `moleculeCount` and `density` run on the deterministic array `U n j = (j + 1) / (n + 2)`:
  with `v = 1`, `K = 2` and one molecule the counts are `1, 2, 3` (reading the probability at
  the initial count would give `4`), the density after two cycles is `3/2`, and with
  `v = 1/4` the molecule does not replicate in the first cycle, so the density is `1/2`.
* `limitFunction` is the identity for `v = 0`, vanishes at `0`, and for `v = 1/3` its value at
  `1` lies in `[1/4, 25/28]`, so it is not `1`.
-/

@[expose] public section

namespace DomainsTest.Biology.Biochemistry.PCRObservabilityThreshold

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting
open Domains.Biology.Biochemistry.PCRObservabilityThreshold

theorem replicationProb_value : replicationProb (1 / 2) 3 1 = 3 / 8 := by
  norm_num [replicationProb]

theorem replicationProb_value_ne : replicationProb (1 / 2) 3 1 ≠ 1 / 8 ∧
    replicationProb (1 / 2) 3 1 ≠ 1 / 2 := by
  rw [replicationProb_value]
  norm_num

theorem meanMap_one : meanMap (1 / 3) 1 = 7 / 6 := by
  norm_num [meanMap]

theorem meanMap_two : meanMap (1 / 3) 2 = 20 / 9 := by
  norm_num [meanMap]

theorem meanMap_one_ne : meanMap (1 / 3) 1 ≠ (1 + 1 / 3) * 1 := by
  rw [meanMap_one]
  norm_num

/-- The deterministic test array `U n j = (j + 1) / (n + 2)` on `Unit`. -/
noncomputable def testArray : ℕ → ℕ → Unit → ℝ := fun n j _ => ((j : ℝ) + 1) / ((n : ℝ) + 2)

private lemma successes_eq_sum (p : ℕ → ℝ) (U : ℕ → ℕ → Unit → ℝ) (n z : ℕ) :
    successes p U n z () = ∑ j ∈ Finset.range z, if U n j () ≤ p z then 1 else 0 := by
  unfold successes
  rw [Finset.card_filter]

theorem moleculeCount_one : moleculeCount 1 2 testArray 1 1 () = 2 := by
  have h : moleculeCount 1 2 testArray 1 1 () =
      1 + successes (replicationProb 1 2) testArray 0 1 () := rfl
  rw [h, successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray, replicationProb]
  norm_num

/-- From one molecule with `v = 1` and `K = 2` the counts are `1, 2, 3`. -/
theorem moleculeCount_two : moleculeCount 1 2 testArray 1 2 () = 3 := by
  have h : moleculeCount 1 2 testArray 1 2 () = moleculeCount 1 2 testArray 1 1 () +
      successes (replicationProb 1 2) testArray 1 (moleculeCount 1 2 testArray 1 1 ()) () := rfl
  rw [h, moleculeCount_one, successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray, replicationProb]
  norm_num

/-- Reading the probability `2/3` at the initial count in every cycle would give `4`. -/
theorem moleculeCount_two_ne : moleculeCount 1 2 testArray 1 2 () ≠ 4 := by
  rw [moleculeCount_two]
  norm_num

/-- With `v = 1/4` and `K = 2` the probability `1/6` is less than `U 0 0 = 1/2`. -/
theorem moleculeCount_low_efficiency : moleculeCount (1 / 4) 2 testArray 1 1 () = 1 := by
  have h : moleculeCount (1 / 4) 2 testArray 1 1 () =
      1 + successes (replicationProb (1 / 4) 2) testArray 0 1 () := rfl
  rw [h, successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray, replicationProb]
  norm_num

/-- With `v = 1/4` and `K = 2` the single molecule stays alone, so the density is `1/2`. -/
theorem density_low_efficiency : density (1 / 4) 2 testArray 1 1 () = 1 / 2 := by
  rw [density, moleculeCount_low_efficiency]
  norm_num

theorem density_two : density 1 2 testArray 1 2 () = 3 / 2 := by
  rw [density, moleculeCount_two]
  norm_num

theorem density_two_ne : density 1 2 testArray 1 2 () ≠ 3 := by
  rw [density_two]
  norm_num

/-- For `v = 0` the mean map is the identity and the limit function is too. -/
theorem limitFunction_zero_efficiency : limitFunction 0 2 = 2 := by
  unfold limitFunction
  have hid : meanMap 0 = id := by
    funext x
    simp [meanMap]
  have : (fun n : ℕ => (meanMap 0)^[n] (2 / (1 + 0) ^ n)) = fun _ => (2 : ℝ) := by
    funext n
    rw [hid, Function.iterate_id]
    simp
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

theorem limitFunction_at_zero : limitFunction (1 / 3) 0 = 0 := by
  unfold limitFunction
  have h0 : meanMap (1 / 3) 0 = 0 := by simp [meanMap]
  have : (fun n : ℕ => (meanMap (1 / 3))^[n] (0 / (1 + 1 / 3) ^ n)) = fun _ => (0 : ℝ) := by
    funext n
    rw [zero_div, Function.iterate_fixed h0]
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- For `v = 1/3` the value at `1` is at least `1 - 1/(4/3) = 1/4` and at most the first
rescaled iterate `meanMap (1/3) (3/4) = 25/28`. -/
theorem limitFunction_one_bounds :
    1 / 4 ≤ limitFunction (1 / 3) 1 ∧ limitFunction (1 / 3) 1 ≤ 25 / 28 := by
  have h := tendsto_limitFunction (v := 1 / 3) (x := 1) (by norm_num) (by norm_num)
  have hb := (limitFunction_bounds (v := 1 / 3) (x := 1) (by norm_num) (by norm_num)).1
  refine ⟨by norm_num at hb ⊢; linarith, ?_⟩
  have h1 := h.1.le_of_tendsto h.2 1
  have hval : (meanMap (1 / 3))^[1] (1 / (1 + 1 / 3) ^ 1) = 25 / 28 := by
    norm_num [meanMap]
  rw [hval] at h1
  exact h1

theorem limitFunction_one_ne : limitFunction (1 / 3) 1 ≠ 1 := by
  have := limitFunction_one_bounds.2
  intro h
  rw [h] at this
  norm_num at this


-- A single initial individual and a negative index exercise the boundary and the integer power.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) :
    (∀ᵐ ω ∂μ, limitFunction (1 / 2) ((1 + 1 / 2) ^ (-1 : ℤ) * linearLimit (1 / 2) U 1 ω) <
      limitFunction (1 / 2) ((1 + 1 / 2) ^ (0 : ℤ) * linearLimit (1 / 2) U 1 ω)) ∧
      (∀ x : ℝ, μ {ω | limitFunction (1 / 2) ((1 + 1 / 2) ^ (-1 : ℤ) *
        linearLimit (1 / 2) U 1 ω) = x} = 0) ∧
      0 < Var[fun ω => limitFunction (1 / 2) ((1 + 1 / 2) ^ (-1 : ℤ) *
        linearLimit (1 / 2) U 1 ω); μ] := by
  obtain ⟨hmono, hentry⟩ := limitSequence_continuous hU (v := 1 / 2) (by norm_num) (by norm_num)
    (z₀ := 1) le_rfl
  exact ⟨hmono.mono (fun _ h => h (show (-1 : ℤ) < 0 by norm_num)), hentry (-1)⟩

end DomainsTest.Biology.Biochemistry.PCRObservabilityThreshold
