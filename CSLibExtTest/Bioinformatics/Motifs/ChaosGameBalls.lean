/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.ChaosGameBalls
import Mathlib.Tactic.FinCases

/-! # Examples of the chaos game with controlled balls -/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.ChaosGameRepresentation

open Metric

-- Two letters on the real line, at `-1` and `1`, so that every vertex is at distance `1` from `0`.
private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem dist_sign (b : Bool) : dist (sign b) 0 = 1 := by
  cases b <;> norm_num [sign, Real.dist_eq]

-- With ratio `1 / 3`, distinct letters satisfy the separation hypothesis.
private theorem sep_third (a b : Bool) (h : a ≠ b) :
    2 * (1 / 3 : ℝ) * 1 ≤ (1 - 1 / 3) * dist (sign a) (sign b) := by
  cases a <;> cases b <;> first | exact absurd rfl h | norm_num [sign, Real.dist_eq]

-- Exact points: `true, false` from `0` ends at `-4 / 9`, and its two cuts are `0` and `2 / 3`.
private theorem point_tf : forwardPoint sign (1 / 3) 0 ![true, false] = -4 / 9 := by
  norm_num [forwardPoint_two, sign]

private theorem pointAt_tf :
    forwardPointAt sign (1 / 3) 0 ![true, false] 1 (by omega) = 2 / 3 := by
  norm_num [forwardPointAt, forwardPoint, sign, Fin.init]

-- The dyadic forward map is the ratio `1 / 2` instance, here for Jeffrey's square.
private theorem dyadic_instance :
    forwardCoord dnaVertex (fun _ => 1 / 2) ![0, 1, 3, 2] =
      forwardPoint (fun a j => bitReal (dnaVertex a j)) 2⁻¹ (fun _ => 1 / 2) ![0, 1, 3, 2] :=
  forwardCoord_eq_forwardPoint _ _ _

-- The point at cut `2` of `true, true, false` lies in the open ball of radius `(1 / 3) ^ 2` of
-- the window `true, true`.
private theorem mem_ball_window :
    forwardPointAt sign (1 / 3) 0 ![true, true, false] (0 + 2) (by omega) ∈
      ball (forwardPoint sign (1 / 3) 0 ![true, true]) ((1 / 3) ^ 2 * 1) := by
  have h := forwardPointAt_mem_ball (t := 1 / 3) (fun b => (dist_sign b).le) (by norm_num)
    (by norm_num) one_pos ![true, true, false] 0 2 (by omega)
  convert h using 3
  funext j
  fin_cases j <;> rfl

-- Words of different lengths have different points: `true` and `true, true` are told apart.
private theorem one_ne_two :
    forwardPoint sign (1 / 3) 0 ![true] ≠ forwardPoint sign (1 / 3) 0 ![true, true] := by
  intro h
  have := (eq_of_forwardPoint_eq dist_sign (by norm_num) (by norm_num) one_pos sep_third _ _ h).1
  omega

open scoped Classical in
-- In `true, true, false, true`, the letter `true` occurs three times, so exactly three of the
-- five cuts have their point in the closed ball of `true`.
private theorem count_true :
    (Finset.univ.filter fun i : Fin 5 =>
      forwardPointAt sign (1 / 3) 0 ![true, true, false, true] i (Nat.lt_succ_iff.mp i.isLt) ∈
        closedBall (forwardPoint sign (1 / 3) 0 ![true]) ((1 / 3) ^ 1 * 1)).card = 3 := by
  rw [card_mem_closedBall_eq_card_window dist_sign (by norm_num) (by norm_num) one_pos sep_third,
    Finset.filter_congr_decidable]
  decide

-- The hypothesis `t < 1 / 2` is needed: with ratio `1 / 2` the seed `0` already lies on the
-- boundary of the closed ball of `true`, before any letter is read.
private theorem seed_on_boundary :
    (0 : ℝ) ∈ closedBall (forwardPoint sign (1 / 2) 0 ![true]) ((1 / 2) ^ 1 * 1) := by
  norm_num [forwardPoint_one, sign, Real.dist_eq]

-- Tangency: with ratio `1 / 2` the balls of the two letters meet only at `0`.
private theorem tangent_half :
    closedBall (forwardPoint sign (1 / 2) 0 ![true]) ((1 / 2) * 1) ∩
        closedBall (forwardPoint sign (1 / 2) 0 ![false]) ((1 / 2) * 1) = {0} := by
  rw [closedBall_one_inter_closedBall_one (by norm_num) (by norm_num [sign, Real.dist_eq])]
  norm_num [forwardPoint_one, sign, midpoint_eq_smul_add]

end Cslib.Bioinformatics.Motifs.ChaosGameRepresentation
