/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RankedTreePitchforks

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

-- Compatibility with counting three-leaf blocks after taking the union over all ranks.
example {n : ℕ} (h : RankedHistory n) : h.pitchforks =
    (((partitionsOf h).toFinset.biUnion id).filter (fun B => B.card = 3)).card := rfl

-- There is only a cherry with two leaves. With three leaves its parent is a pitchfork.
example : jointCount 1 1 0 = 1 ∧ jointCount 1 1 1 = 0 ∧ jointCount 2 1 1 = 1 := by decide +kernel

-- At four leaves the comb contains a pitchfork and the balanced tree contains none.
example : jointCount 3 1 1 = 1 ∧ jointCount 3 2 0 = 1 := by decide +kernel

-- At five leaves the two-cherry shapes do not all have the same pitchfork count.
-- These are the x² and x²v coefficients of 4! Y₄/z⁴, not probabilities.
set_option maxRecDepth 32768 in
example : (jointPolynomial 4).coeff (markDegrees 2 0) = 1 ∧
    (jointPolynomial 4).coeff (markDegrees 2 1) = 3 := by
  rw [coeff_jointPolynomial, coeff_jointPolynomial]
  norm_cast

-- The corresponding weighted conditional law, computed on independent uniform pair choices.
set_option maxRecDepth 32768 in
example :
    (ProbabilityTheory.cond (randomJoining 5) {h : RankedHistory 5 | h.cherries = 2}
      {h : RankedHistory 5 | h.pitchforks = 1}).toReal = 3 / 4 := by
  rw [(cond_pitchforks_of_cherries 5 2 1 (by decide +kernel)).2,
    show jointMass 5 2 1 = 1 / 2 by decide +kernel, show mass 5 2 = 2 / 3 by decide +kernel]
  norm_num
