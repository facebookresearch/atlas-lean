/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Regulatory.MiRNADuplexScore

/-! # Regression tests for position-weighted antiparallel duplex scoring -/

open CSLibExt.Bioinformatics.Regulatory.MiRNADuplexScore
open Base
open Cslib.Algorithms.Lean

namespace CSLibExtTest.Bioinformatics.Regulatory.MiRNADuplexScore

-- Every ordered pair, including both wobble orientations and the ten mismatches.
private theorem pair_matrix : ([A, C, G, U].map fun a => [A, C, G, U].map (pairScore a)) =
    [[-3, -3, -3, 5], [-3, -3, 5, -3], [-3, 5, -3, 2], [5, -3, 2, -3]] := by decide

-- One-based positions; neither 2 nor 8 is an endpoint of the published profile.
private theorem position_boundaries : [0, 1, 2, 8, 9, 11, 12].map positionWeight = [1, 2, 2, 2, 2, 2, 1] := by decide

-- An eleven-base perfect proximal duplex contributes eleven times ten.
private theorem perfect_proximal : duplexScore (List.replicate 11 A) (List.replicate 11 U) = 110 := by decide +kernel

-- Reverse the target, but do not complement it twice. The wrong orientation loses one match.
private theorem antiparallel : duplexScore [A, C] [G, U] = 20 ∧ duplexScore [A, C] [U, G] = 10 := by decide +kernel

-- Local starts must keep their original indices. Pairing at residue 11 is still proximal;
-- shifting it to residue 12 halves the wobble score rather than restarting the weight profile.
private theorem internal_wobble : duplexScore (List.replicate 10 C ++ [G]) [U] = 4 ∧
    duplexScore (List.replicate 11 C ++ [G]) [U] = 2 := by decide +kernel

-- Either strand may contain a gap. A single interruption in six perfect pairs costs 8;
-- extending it costs only another 2, not a second opening or a proximal multiplier.
private theorem affine_gaps : duplexScore [A, A, A, C, C, C] [G, G, G, C, U, U, U] = 52 ∧
    duplexScore [A, A, A, C, C, C] [G, G, G, C, C, U, U, U] = 50 ∧
    duplexScore [A, A, A, G, G, C, C, C] [G, G, G, U, U, U] = 50 := by decide +kernel

-- The score can stop and start inside either strand: mismatching ends are not forced.
private theorem local_restart : duplexScore [C, A, A, C] [A, U, U, A] = 20 ∧ duplexScore [A, A] [C, C] = 0 ∧
    duplexScore [] [A] = 0 ∧ duplexScore [U] [] = 0 := by decide +kernel

-- Uniformly doubling only pair scores does not double the optimal *gapped* score.
private theorem fixed_gap_nonhomogeneity : siteScore (fun _ => 1) (-8) (-2) [A, A, A, C, C, C] [G, G, G, C, U, U, U] = 22 ∧
    siteScore (fun _ => 2) (-8) (-2) [A, A, A, C, C, C] [G, G, G, C, U, U, U] = 52 := by decide +kernel

-- A fixed trace containing a mismatch, a two-column gap and a wobble. Turning the mismatch at
-- position 2 into a Watson–Crick pair gains exactly 16, independently of that gap.
private theorem trace_improvement : let pre : Alignment (Base × ℕ) := [(some (A, 1), some (U, 1))]
          let post : Alignment (Base × ℕ) :=
            [(some (C, 3), none), (some (A, 4), none), (some (G, 5), some (U, 3))]
          let score := affineScore (weightedPair positionWeight) (-8) (-2)
          score (pre ++ (some (A, 2), some (U, 2)) :: post) = 14 ∧
            score (pre ++ (some (A, 2), some (C, 2)) :: post) = -2 := by decide +kernel

end CSLibExtTest.Bioinformatics.Regulatory.MiRNADuplexScore
