/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.NatLawConvergence

@[expose] public section

namespace MathlibExt.Probability.NatLawConvergenceTests

open Filter Topology
open MathlibExt.Probability.NatLawConvergence

/-- A point mass gives mass one at its point and zero elsewhere. -/
theorem mass_pure_self : mass (PMF.pure 3) 3 = 1 := by simp [mass]

theorem mass_pure_ne : mass (PMF.pure 3) 2 = 0 := by simp [mass, PMF.pure_apply]

/-- The distribution function of a point mass jumps from `0` to `1` at the point. -/
theorem cdf_pure_before : cdf (PMF.pure 2) 1 = 0 := by
  simp [cdf, mass, Finset.sum_range_succ, PMF.pure_apply]

theorem cdf_pure_at : cdf (PMF.pure 2) 2 = 1 := by
  simp [cdf, mass, Finset.sum_range_succ, PMF.pure_apply]

/-- The distance of a law to itself is `0`. -/
theorem dTV_self (p : PMF ℕ) : dTV p p = 0 := by simp [dTV]

/-- Two different point masses are at distance `1`. -/
theorem dTV_pure_zero_one : dTV (PMF.pure 0) (PMF.pure 1) = 1 := by
  have h : ∑' k, |mass (PMF.pure 0) k - mass (PMF.pure 1) k| = 2 := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [mass, PMF.pure_apply]
      norm_num
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [mass, PMF.pure_apply, hk.1, hk.2]
  unfold dTV
  rw [h]
  norm_num

/-- A constant sequence of laws satisfies the three criteria for its own law, so its
distribution functions converge uniformly. -/
theorem constant_sequence_uniform (q : PMF ℕ) :
    TendstoUniformly (fun (_ : ℕ) k => cdf q k) (cdf q) atTop := by
  have h := (tendsto_cdf_mass_dTV_tfae (fun _ => q) q).2
  exact (h fun k => tendsto_const_nhds).1

/-- The criteria are equivalent for the constant sequence of the point mass at `4`. -/
example : (∀ k, Tendsto (fun _ : ℕ => cdf (PMF.pure 4) k) atTop (𝓝 (cdf (PMF.pure 4) k))) ↔
    Tendsto (fun _ : ℕ => dTV (PMF.pure 4) (PMF.pure 4)) atTop (𝓝 0) := by
  have h := (tendsto_cdf_mass_dTV_tfae (fun _ => PMF.pure 4) (PMF.pure 4)).1
  exact h.out 1 3

end MathlibExt.Probability.NatLawConvergenceTests
