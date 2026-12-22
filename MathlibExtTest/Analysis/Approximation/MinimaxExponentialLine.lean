/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.MinimaxExponentialLine
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Real Set Polynomial

-- Lebl's convexity inequality, including the endpoints, follows directly from Mathlib.
example {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    exp x ≤ exp a * ((b - x) / (b - a)) + exp b * ((x - a) / (b - a)) := by
  have hp := sub_pos.mpr hab
  let s := (b - x) / (b - a)
  let t := (x - a) / (b - a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) hp.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have hsum : s + t = 1 := by dsimp [s, t]; field_simp; ring
  have hpt : s * a + t * b = x := by dsimp [s, t]; field_simp; ring
  have h := convexOn_exp.2 (mem_univ a) (mem_univ b) hs ht hsum
  simp only [smul_eq_mul, hpt] at h
  simpa only [s, t, mul_comm] using h

-- On [0,1] the exact best error is attained; no degree-one competitor admits a smaller bound.
example : let m := exp 1 - 1
    let E := (1 + m * log m - m) / 2
    IsLeast {e : ℝ | ∃ q : ℝ[X], q.natDegree ≤ 1 ∧ ∀ x ∈ Icc 0 1, |exp x - q.eval x| ≤ e} E := by
  intro m E
  obtain ⟨_, _, hupp, _, hopt⟩ := exp_affine_minimax (a := 0) (b := 1) zero_lt_one
  let p : ℝ[X] := C m * X + C (1 - E)
  have he : ∀ x ∈ Icc 0 1, |exp x - p.eval x| ≤ E := by
    simpa [m, E, p] using hupp
  refine ⟨⟨p, (natDegree_add_le _ _).trans (max_le ?_ ?_), he⟩, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · rw [natDegree_C]; decide
  · rintro e ⟨q, hq, h⟩
    simpa [E, m] using (hopt q hq e h).1

-- A line meeting that exact bound on [0,1] must be the shifted chord, coefficient for coefficient.
example (q : ℝ[X]) (hq : q.natDegree ≤ 1) : let m := exp 1 - 1
    let E := (1 + m * log m - m) / 2
    (∀ x ∈ Icc 0 1, |exp x - q.eval x| ≤ E) → q = C m * X + C (1 - E) := by
  intro m E he
  obtain ⟨_, _, _, _, hopt⟩ := exp_affine_minimax (a := 0) (b := 1) zero_lt_one
  simpa [E, m] using (hopt q hq E he).2 (by simp [E, m])

-- At the interior log-slope point the unshifted chord misses the exponential by twice the
-- optimal error, so the chord itself is not a best approximant.
example {a b : ℝ} (hab : a < b) :
    let m := (exp b - exp a) / (b - a)
    let E := (exp a + m * (log m - a) - m) / 2
    ∃ x ∈ Icc a b, E < |exp x - (exp a + m * (x - a))| := by
  intro m E
  obtain ⟨hu, hp, _, _, _⟩ := exp_affine_minimax hab
  have hm : 0 < m := div_pos (sub_pos.mpr (exp_lt_exp.mpr hab)) (sub_pos.mpr hab)
  refine ⟨log m, Ioo_subset_Icc_self hu, ?_⟩
  rw [exp_log hm]
  have he : m - (exp a + m * (log m - a)) = -(2 * E) := by dsimp [E]; ring
  change 0 < E at hp
  rw [he, abs_neg, abs_of_pos (by positivity : 0 < 2 * E)]; linarith
