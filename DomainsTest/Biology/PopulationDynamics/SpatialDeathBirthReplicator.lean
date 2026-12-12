/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.SpatialDeathBirthReplicator
import Mathlib.Tactic.NormNum

/-! # Checks of the death-birth update, boundary mutation and the two-strategy reduction -/

@[expose] public section

open SpatialDeathBirth

example : density (fun _ : Bool => (1 : ℝ) / 2) id true = 1 / 2 := by
  norm_num [density, Fintype.sum_bool]

example (P : Bool → Bool → ℝ) (ξ : Bool → Bool) :
    parentRate (fun x y => if x = y then 0 else 1) P 0 ξ true false = 1 := by
  norm_num [parentRate, fitness, Fintype.sum_bool]

example (P : Bool → Bool → ℝ) (a b c w : ℝ) (μ : Bool → ℝ) :
    replicatorDrift P a b c w μ (fun i => if i then 0 else 1) true = μ true := by
  simp [replicatorDrift]

example (r b c u w : ℝ) (μ : Bool → ℝ) (a d e : ℝ) (hr : a - d = r) (hn : a + d - e = 1) :
    replicatorDrift (donationPayoff b c) a d e w μ (fun i => if i then u else 1-u) true =
      w * (b*r-c) * u * (1-u) + μ true * (1-u) - μ false * u := by
  rw [donation_drift, hr, hn, one_mul, mul_comm r b]

-- With equal pair coefficients the benefit cancels, even at an interior frequency.
example (a e : ℝ) :
    replicatorDrift (donationPayoff 6 1) a a e 1 (fun _ => 0) (fun _ => 1/2) true =
      replicatorDrift (donationPayoff 9 1) a a e 1 (fun _ => 0) (fun _ => 1/2) true := by
  have hd (b : ℝ) := donation_drift b 1 a a e 1 (1/2) (fun _ => 0)
  have hp : (fun i : Bool => if i then (1/2 : ℝ) else 1-1/2) = (fun _ => 1/2) := by
    funext i; cases i <;> norm_num
  simp only [hp, sub_self, zero_mul] at hd
  exact (hd 6).trans (hd 9).symm
