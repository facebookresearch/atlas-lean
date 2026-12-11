/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.DirectMethodNonstationaryInfo
import Mathlib.Tactic.NormNum

/-! Checks for the trial and time indices, unobserved words, and deterministic responses. -/

@[expose] public section

open Neuroscience.DirectMethod Finset Real

-- Two trials at one time in an infinite alphabet; a third word is never observed.
example : wordFrequency (fun k (_ : Unit) => k) 2 () 0 = 1 / 2 ∧
    wordFrequency (fun k (_ : Unit) => k) 2 () 2 = 0 := by
  norm_num [wordFrequency, Finset.sum_range_succ]

-- With one trial and two distinct deterministic time responses the entire information is log 2.
example : directInformation (wordFrequency (fun (_ : ℕ) (t : Bool) => t) 1) = log 2 := by
  rw [empirical_information_eq_mean_divergence]
  norm_num [divergenceToPool, timeMean, wordFrequency, tsum_fintype, Fintype.sum_bool]

-- With a single observation time, pooling cannot produce any information, even on an infinite alphabet.
example (x : ℕ → Unit → ℕ) (m : ℕ) : directInformation (wordFrequency x m) = 0 := by
  simp [directInformation, timeMean]
