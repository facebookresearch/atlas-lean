/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Analysis.OptimalVelocity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Optimal Velocity instability checks

The examples in `DomainsTest.Analysis.OptimalVelocity` apply
`MathlibExt.Analysis.ODE.OptimalVelocityWanted.ring_road_optimal_velocity_instability`
to four vehicles with `V(h) = h / (1 + h)` at unit headway. They check unstable first and
third modes, a stable first mode, the even midpoint, quotient thresholds, the ring threshold,
and the large-ring corollary. The function satisfies the boundedness, monotonicity, and
continuous differentiability hypotheses on positive headways.
-/

open Filter Set
open MathlibExt.Analysis.ODE.OptimalVelocityWanted
open scoped Topology

namespace DomainsTest.Analysis.OptimalVelocity

private noncomputable def velocity (h : ℝ) : ℝ := h / (1 + h)

private lemma velocity_contDiff : ContDiffOn ℝ 1 velocity (Ioi 0) := by
  exact contDiffOn_id.div (contDiffOn_const.add contDiffOn_id)
    (fun x hx => ne_of_gt (by change 0 < x at hx; linarith))

private lemma velocity_monotone : MonotoneOn velocity (Ioi 0) := by
  intro x hx y hy hxy
  change x / (1 + x) ≤ y / (1 + y)
  rw [div_le_div_iff₀ (by change 0 < x at hx; linarith)
    (by change 0 < y at hy; linarith)]
  nlinarith

private lemma velocity_range (h : ℝ) (hh : h ∈ Ioi 0) : velocity h ∈ Icc 0 1 := by
  change 0 < h at hh
  constructor
  · exact div_nonneg hh.le (by linarith)
  · change h / (1 + h) ≤ 1
    rw [div_le_iff₀ (by linarith : 0 < 1 + h)]
    linarith

private lemma velocity_deriv : deriv velocity 1 = 1 / 4 := by
  have hd1 : HasDerivAt (fun h : ℝ => 1 + h) 1 1 := by
    convert HasDerivAt.add (hasDerivAt_const (1 : ℝ) (1 : ℝ))
      (hasDerivAt_id (1 : ℝ)) using 1 <;> norm_num
    ext h
    rfl
  have hd : HasDerivAt velocity (1 / 4) 1 := by
    convert (hasDerivAt_id (1 : ℝ)).div hd1 (by norm_num) using 1 <;> norm_num [velocity]
    ext h
    rfl
  exact hd.deriv

private lemma cos_first_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma cos_third_sq : Real.cos (Real.pi * 3 / 4) ^ 2 = 1 / 2 := by
  rw [show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, neg_sq]
  exact cos_first_sq

private lemma concrete_modes (α : ℝ) (hα : 0 < α) :
    (modeUnstable 4 α (1 / 4) 1 ↔ α < 1 / 4) ∧
    (modeUnstable 4 α (1 / 4) 3 ↔ α < 1 / 4) ∧
    ¬ modeUnstable 4 α (1 / 4) 2 ∧
    (modeUnstable 4 α (1 / 4) 1 ↔
      α / (2 * Real.cos (Real.pi / 4) ^ 2) < 1 / 4) ∧
    (ringUnstable 4 α (1 / 4) ↔ α < 1 / 4) := by
  obtain ⟨_, _, _, _, _, _, _, _, hm, heven, _, hr, _, _⟩ :=
    ring_road_optimal_velocity_instability 4 (by norm_num) 4 α 1 (by norm_num) hα
      (by norm_num) velocity velocity_contDiff velocity_monotone velocity_range
  norm_num only [Nat.cast_ofNat, div_self (by norm_num : (4 : ℝ) ≠ 0), velocity_deriv] at *
  have h1 := (hm 1 (by norm_num) (by norm_num)).2.2.1
  have h3 := (hm 3 (by norm_num) (by norm_num)).2.2.1
  have hq := (hm 1 (by norm_num) (by norm_num)).2.2.2
  simp only [Nat.cast_one, mul_one, cos_first_sq] at h1 hr
  norm_num at h1 hr
  simp only [Nat.cast_ofNat, cos_third_sq] at h3
  norm_num at h3
  simp only [Nat.cast_one, mul_one] at hq
  refine ⟨h1, h3, ?_, ?_, hr⟩
  · simpa using heven (by decide : Even 4)
  · exact hq
      (by intro h; have hc := cos_first_sq; rw [h] at hc; norm_num at hc)

example : modeUnstable 4 (1 / 8) (1 / 4) 1 ∧
    modeUnstable 4 (1 / 8) (1 / 4) 3 ∧ ringUnstable 4 (1 / 8) (1 / 4) := by
  obtain ⟨h1, h3, _, _, hr⟩ := concrete_modes (1 / 8) (by norm_num)
  exact ⟨h1.mpr (by norm_num), h3.mpr (by norm_num), hr.mpr (by norm_num)⟩

example : ¬ modeUnstable 4 1 (1 / 4) 1 ∧ ¬ ringUnstable 4 1 (1 / 4) := by
  obtain ⟨h1, _, _, _, hr⟩ := concrete_modes 1 (by norm_num)
  constructor
  · rw [h1]; norm_num
  · rw [hr]; norm_num

example : ¬ modeUnstable 4 (1 / 8) (1 / 4) 2 :=
  (concrete_modes (1 / 8) (by norm_num)).2.2.1

example : modeUnstable 4 (1 / 8) (1 / 4) 1 ↔
    (1 / 8 : ℝ) / (2 * Real.cos (Real.pi / 4) ^ 2) < 1 / 4 :=
  (concrete_modes (1 / 8) (by norm_num)).2.2.2.1

example : ¬ ringUnstable 4 (1 / 4) (1 / 4) := by
  rw [(concrete_modes (1 / 4) (by norm_num)).2.2.2.2]
  exact lt_irrefl _

example : ∀ᶠ M : ℕ in atTop,
    3 ≤ M ∧ modeUnstable M (1 / 8) (1 / 4) 1 ∧ ringUnstable M (1 / 8) (1 / 4) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlarge⟩ :=
    ring_road_optimal_velocity_instability 4 (by norm_num) 4 (1 / 8) 1 (by norm_num)
      (by norm_num) (by norm_num) velocity velocity_contDiff velocity_monotone velocity_range
  norm_num only [Nat.cast_ofNat, div_self (by norm_num : (4 : ℝ) ≠ 0), velocity_deriv] at hlarge
  exact hlarge (by norm_num)

end DomainsTest.Analysis.OptimalVelocity
