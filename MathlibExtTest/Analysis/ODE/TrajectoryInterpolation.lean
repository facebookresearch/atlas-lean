/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.TrajectoryInterpolation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MathlibExt.TrajectoryInterpolation
open scoped Topology

namespace TrajectoryInterpolationTest

private noncomputable def euler (k t y : ℝ) := k * y / t

private lemma monomial (k : ℕ) (hk : 1 < k) (c : ℝ) :
    (fun t : ℝ ↦ c * t ^ k) ∈ trajectories univ (euler k) (fun _ ↦ univ) := by
  refine ⟨fun _ ↦ trivial, fun t _ ↦ ?_⟩
  have h := (hasDerivAt_pow k t).const_mul c
  apply hasDerivWithinAt_univ.mpr
  convert h using 1; unfold euler; by_cases ht : t = 0
  · subst t; simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have hp : t ^ k = t ^ (k - 1) * t := by
      rw [← pow_succ]; congr 1; omega
    field_simp; rw [hp]; ring

-- Jiří Lebl, Basic Analysis I, v6.3, §6.3, Exercise 6.3.9(a), p. 253: each C t² solves
-- t y′ = 2y, including at zero. The additional assertion places its envelopes with another
-- such parabola in the same scalar trajectory family.
example (c d : ℝ) :
    (∀ t : ℝ, t * deriv (fun s : ℝ ↦ c * s ^ 2) t = 2 * (c * t ^ 2)) ∧
    (fun t : ℝ ↦ min (c * t ^ 2) (d * t ^ 2)) ∈ trajectories univ (euler 2) (fun _ ↦ univ) := by
  refine ⟨fun t ↦ ?_, (envelopes (monomial 2 (by decide) c) (monomial 2 (by decide) d)).1⟩
  rw [((hasDerivAt_pow 2 t).const_mul c).deriv]; norm_num; ring

private noncomputable abbrev cubes := trajectories univ (euler 3) (fun _ ↦ univ)
private lemma zero_cube : (fun _ ↦ (0 : ℝ)) ∈ cubes := by simpa using monomial 3 (by decide) 0
private lemma cube : (fun t : ℝ ↦ t ^ 3) ∈ cubes := by simpa using monomial 3 (by decide) 1

-- The cube crosses the zero solution. The envelopes really switch branches and stay
-- differentiable at the meeting time; neither branch dominates the other globally.
example : (fun t : ℝ ↦ max 0 (t ^ 3)) ∈ cubes ∧ (fun t : ℝ ↦ min 0 (t ^ 3)) ∈ cubes :=
  ⟨(envelopes zero_cube cube).2, (envelopes zero_cube cube).1⟩

-- Three exact observations of the crossing. Each ordered pair uses just a single original
-- branch, but neither original branch has all three prescribed values.
example : let t := fun i : Fin 3 ↦ (i.val : ℝ) - 1
    ∃ u ∈ cubes, ∀ i, u (t i) = max 0 ((t i)^3) := by
  let t := fun i : Fin 3 ↦ (i.val : ℝ) - 1
  let a := fun i ↦ max 0 ((t i)^3)
  have pairs (i j : Fin 3) : ∃ u ∈ cubes, a i ≤ u (t i) ∧ u (t j) ≤ a j := by
    by_cases hi : (t i)^3 ≤ 0
    · exact ⟨_, zero_cube, (max_eq_left hi).le, le_max_left ..⟩
    · exact ⟨_, cube, (max_eq_right (le_of_not_ge hi)).le, le_max_right ..⟩
  obtain ⟨u, hu, H⟩ := (finite_observations_iff t a a ⟨_, zero_cube⟩).mpr pairs
  exact ⟨u, hu, fun i ↦ le_antisymm (H i).2 (H i).1⟩

-- Each of two repeated-time observations is feasible alone. Testing only a lower and
-- upper bound with the same label would miss the incompatible ordered pair.
example : ¬ (∃ u ∈ cubes, ∀ i : Bool,
    (if i then (1 : ℝ) else 0) ≤ u 1 ∧ u 1 ≤ (if i then (1 : ℝ) else 0)) := by
  intro H
  have pairs := (finite_observations_iff (fun _ : Bool ↦ (1 : ℝ))
    (fun i ↦ if i then 1 else 0) (fun i ↦ if i then 1 else 0) ⟨_, zero_cube⟩).mp H
  obtain ⟨u, _, hlo, hhi⟩ := pairs true false
  change 1 ≤ u 1 at hlo; change u 1 ≤ 0 at hhi; linarith

private def constantBand (s : Set ℝ) := trajectories univ (fun _ _ ↦ 0) (fun _ ↦ s)
private lemma const_mem {s : Set ℝ} {c : ℝ} (h : c ∈ s) : (fun _ ↦ c) ∈ constantBand s :=
  ⟨fun _ ↦ h, fun t _ ↦ (hasDerivAt_const t c).hasDerivWithinAt⟩

private lemma band_eq (s : Set ℝ) : constantBand s = (fun c : ℝ ↦ fun _ : ℝ ↦ c) '' s := by
  ext f; constructor
  · intro hf
    have d (t : ℝ) := hasDerivWithinAt_univ.mp (hf.2 t trivial)
    exact ⟨f 0, hf.1 0, funext fun t ↦ is_const_of_deriv_eq_zero
      (fun x ↦ (d x).differentiableAt) (fun x ↦ (d x).deriv) 0 t⟩
  · rintro ⟨c, hc, rfl⟩; exact const_mem hc

-- An uncountable family of observations for y′ = 0 in a closed state band. Each
-- lower/upper pair may be certified by a different constant.
example (l r : ℝ → ℝ) : (∃ u ∈ constantBand (Icc 0 1), ∀ t, l t ≤ u t ∧ u t ≤ r t) ↔
    ∀ i j, ∃ u ∈ constantBand (Icc 0 1), l i ≤ u i ∧ u j ≤ r j := by
  have hc : IsCompact (constantBand (Icc 0 1)) := by
    rw [band_eq]; exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)
  exact compact_observations_iff id l r ⟨_, const_mem (left_mem_Icc.mpr zero_le_one)⟩ hc

-- Without compactness all pairs can be feasible while the full countable prescription fails.
-- Repeated time labels force the initial value of a constant in [0,1) to lie above 1−1/(n+1).
example : let l := fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)
    (∀ i j : ℕ, ∃ u ∈ constantBand (Ico 0 1), l i ≤ u 0 ∧ u 0 ≤ (1 : ℝ) + j) ∧
    ¬ (∃ u ∈ constantBand (Ico 0 1), ∀ i : ℕ, l i ≤ u 0 ∧ u 0 ≤ (1 : ℝ) + i) := by
  dsimp only; constructor
  · intro i j; have hi : 0 < 1 / ((i : ℝ) + 1) := by positivity
    have hi' : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by
      linarith [Nat.cast_nonneg (α := ℝ) i])
    refine ⟨_, const_mem (c := 1 - 1 / ((i : ℝ) + 1)) ⟨by linarith, by linarith⟩, le_rfl, ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · rintro ⟨u, hu, H⟩
    have lim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have bound := le_of_tendsto lim (Eventually.of_forall fun i ↦ (H i).1)
    linarith [(hu.1 0).2]

end TrajectoryInterpolationTest
