/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ReversedReconstructedYule

@[expose] public section

open Phylogenetics.Reconstructed Real

private noncomputable def halfSample : Parameters := ⟨2, 1, ⟨1/2, by norm_num⟩, by norm_num, by norm_num⟩

-- Incomplete sampling can yield an exactly linear clock: ψλ = λ − μ, even though μ ≠ 0.
example (t : ℝ) : halfSample.clock t = t := by
  change log (1 + (1 / 2 * 2) / (2 - 1) * (exp ((2 - 1) * t) - 1)) = t
  norm_num

-- A death threshold reached exactly at an event time is no longer counted as surviving.
example (z : Fin 1 → ℝ) (h : z 0 = 1) : reconstructed halfSample z 1 = 0 := by
  rw [(time_rescaling halfSample z (by norm_num : (0 : ℝ) ≤ 1)).1]
  change {i : Fin 1 | log (1 + (1 / 2 * 2) / (2 - 1) * (exp ((2 - 1) * 1) - 1)) < z i}.ncard = 0
  have hz : ∀ i, z i = 1 := fun i => Subsingleton.elim i 0 ▸ h
  simp only [hz]
  norm_num

private noncomputable def quarterSample : Parameters := ⟨2, 1, ⟨1/4, by norm_num⟩, by norm_num, by norm_num⟩

-- For a genuinely nonlinear clock, two Yule waits of log 2 give event times log 3 and log 7,
-- not log 3 and log 9: the second calendar wait depends on the first event time.
example : nextEvent quarterSample 0 (log 2) = log 3 ∧
    nextEvent quarterSample (log 3) (log 2) = log 7 := by
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  norm_num [nextEvent, Parameters.inverseClock, Parameters.clock, Parameters.survivalDenominator,
    Parameters.growth, Parameters.sampledBirth, quarterSample, max_eq_right h₂, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2), exp_log (by norm_num : (0 : ℝ) < 3)]

-- The conditional survival factors use two distinct merger partners; the stem is not a merger.
example : pendantUnmerged 2 4 = 1 / 6 ∧ pendantUnmerged 1 4 = 0 := by
  norm_num [pendantUnmerged, Nat.choose]
