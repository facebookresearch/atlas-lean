/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RankedTreePitchforks
import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreePitchforks

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

-- Compatibility with counting three-leaf blocks after taking the union over all ranks.
example {n : ℕ} (h : RankedHistory n) : h.pitchforks =
    (((partitionsOf h).toFinset.biUnion id).filter (fun B => B.card = 3)).card := rfl

-- There is only a cherry with two leaves. With three leaves its parent is a pitchfork.
example : jointCount 1 1 0 = 1 ∧ jointCount 1 1 1 = 0 ∧ jointCount 2 1 1 = 1 := by decide +kernel

-- At four leaves the comb contains a pitchfork and the balanced tree contains none.
example : jointCount 3 1 1 = 1 ∧ jointCount 3 2 0 = 1 := by
  rw [jointCount_fast 2, jointCount_fast 2]
  decide +kernel

-- At five leaves the two-cherry shapes do not all have the same pitchfork count.
-- These are the x² and x²v coefficients of 4! Y₄/z⁴, not probabilities.
example : (jointPolynomial 4).coeff (markDegrees 2 0) = 1 ∧
    (jointPolynomial 4).coeff (markDegrees 2 1) = 3 := by
  have h : jointCount 4 2 0 = 1 ∧ jointCount 4 2 1 = 3 := by
    rw [jointCount_fast 3, jointCount_fast 3]
    decide +kernel
  rw [coeff_jointPolynomial, coeff_jointPolynomial, h.1, h.2]
  norm_num

-- The corresponding weighted conditional law, computed on independent uniform pair choices.
example :
    (ProbabilityTheory.cond (randomJoining 5) {h : RankedHistory 5 | h.cherries = 2}
      {h : RankedHistory 5 | h.pitchforks = 1}).toReal = 3 / 4 := by
  have hc : Fintype.card (RankedHistory 5) = 180 := by rw [card_rankedHistory]; rfl
  have hm : mass 5 2 = 2 / 3 := by
    rw [show mass 5 2 = (massNum 3 2 : ℚ) / Fintype.card (RankedHistory 5) from mass_fast 3 2,
      show massNum 3 2 = 120 by decide +kernel, hc]
    norm_num
  have hj : jointMass 5 2 1 = 1 / 2 := by
    rw [show jointMass 5 2 1 = (jointMassNum 3 2 1 : ℚ) / Fintype.card (RankedHistory 5) from
      jointMass_fast 3 2 1, show jointMassNum 3 2 1 = 90 by decide +kernel, hc]
    norm_num
  rw [(cond_pitchforks_of_cherries 5 2 1 (by rw [hm]; norm_num)).2, hj, hm]
  norm_num
