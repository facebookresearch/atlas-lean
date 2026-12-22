/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.SupNormEnclosingCenters
import Mathlib.Data.Fin.VecNotation

open Set Metric Bornology SupNormEnclosingCenters

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.3(b), p. 31, https://www.jirka.org/ra/.
-- These are the sup-norm balls on the real coordinate space, not Euclidean balls.
example (n : ℕ) : ball (0 : Fin n → ℝ) 1 = univ.pi (fun _ => Ioo (-1 : ℝ) 1) := by
  rw [ball_pi _ zero_lt_one]; simp [Real.ball_eq_Ioo]

private abbrev X := Fin 2 → ℝ
private abbrev pair : Set X := {0, ![2, 0]}
private theorem bounded_pair : IsBounded pair := ((finite_singleton _).insert _).isBounded

-- The segment of optimal centers for two points separated in just the first coordinate.
example (t : ℝ) : pair ⊆ closedBall ![1, t] 1 ↔ |t| ≤ 1 := by
  rw [encloses_iff (insert_nonempty ..) bounded_pair zero_le_one]
  simp only [image_insert_eq, image_singleton, Function.eval, csSup_pair, csInf_pair,
    Fin.forall_fin_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mem_Icc]; rw [abs_le]; norm_num

-- The radius really is one even though these optimal centers are not unique.
example : diam pair = 2 ∧ ¬ ∃! c : X, pair ⊆ closedBall c (diam pair / 2) := by
  have hd : diam pair = 2 := by
    rw [pair, diam_pair]; change dist (0 : X) (![2, 0] : X) = 2
    apply le_antisymm
    · apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr
      intro i; fin_cases i <;> norm_num [Real.dist_eq]
    · have H := dist_le_pi_dist (0 : X) (![2, 0] : X) 0
      norm_num [Real.dist_eq] at H; exact H
  refine ⟨hd, ?_⟩; rw [unique_center_iff (insert_nonempty ..) bounded_pair]
  intro h; have H := h 1
  norm_num [hd, pair, Function.eval, csSup_pair, csInf_pair] at H

-- The constant one for canonical centers is sharp even for singleton sets.
example {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    dist (center {x}) (center {y}) = hausdorffDist {x} {y} := by
  have e (a : ι → ℝ) : center {a} = a := by
    ext i; simp [SupNormEnclosingCenters.center, Function.eval]
  rw [e, e, hausdorffDist_singleton]

-- No full-dimensionality or closedness is needed by either the attainment or stability theorem.
example {ι : Type*} [Fintype ι] {S T : Set (ι → ℝ)} (hs : S.Nonempty) (ht : T.Nonempty)
    (bs : IsBounded S) (bt : IsBounded T) : S ⊆ closedBall (center S) (diam S / 2) ∧
      (∀ r : ℝ, (∃ c : ι → ℝ, S ⊆ closedBall c r) → diam S / 2 ≤ r) ∧
      dist (center S) (center T) ≤ hausdorffDist S T :=
  ⟨(least_radius hs bs).1, fun _ hr => (least_radius hs bs).2.2 hr, center_stable hs ht bs bt⟩
