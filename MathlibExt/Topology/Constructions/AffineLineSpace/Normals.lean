/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Incidence
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# The closest point and the sign ambiguity of the normal
-/

public noncomputable section
open Set Metric Complex Function
namespace Topology.AffineLineSpace
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}

lemma frame_mem (u : Circle) (t r : ℝ) : ((t : ℂ) + r * I) * u ∈ (normalLine (u, t)).val := by
  apply (incidence ..).mpr; simp [Circle.coe_ne_zero]

lemma foot_mem (u : Circle) (t : ℝ) : (t : ℂ) * u ∈ (normalLine (u, t)).val := by
  simpa using frame_mem u t 0

lemma pythagoras (u : Circle) {t : ℝ} {z : ℂ} (h : z ∈ (normalLine (u, t)).val) :
    ‖z‖ ^ 2 = t ^ 2 + (z / (u : ℂ)).im ^ 2 := by
  have he := (incidence ..).mp h
  have hn : ‖z / (u : ℂ)‖ = ‖z‖ := by simp
  rw [← hn, Complex.sq_norm, Complex.normSq_apply, he]; ring

lemma least_norm (u : Circle) {t : ℝ} {z : ℂ} (h : z ∈ (normalLine (u, t)).val) : |t| ≤ ‖z‖ := by
  nlinarith [pythagoras u h, sq_nonneg (z / (u : ℂ)).im, sq_abs t, abs_nonneg t, norm_nonneg z]

lemma unique_nearest (u : Circle) {t : ℝ} {z : ℂ} (h : z ∈ (normalLine (u, t)).val) :
    ‖z‖ = |t| ↔ z = (t : ℂ) * u := by
  constructor
  · intro he; have eq := pythagoras u h; rw [he, sq_abs] at eq
    have h0 : (z / (u : ℂ)).im = 0 := sq_eq_zero_iff.mp (by linarith)
    exact (div_eq_iff (Circle.coe_ne_zero u)).mp (Complex.ext ((incidence ..).mp h) h0)
  · rintro rfl; simp

lemma offset (u : Circle) (t : ℝ) : infDist 0 ((normalLine (u, t)).val : Set ℂ) = |t| := by
  refine le_antisymm ((infDist_le_dist_of_mem (foot_mem u t)).trans_eq ?_) ?_
  · simp
  · apply (le_infDist ⟨_, foot_mem u t⟩).mpr; intro z hz; simpa using least_norm u hz

/-- **A plane line has exactly the simultaneous sign ambiguity in its normal and offset.**
Two unit-normal equations $(u,t)$ and $(v,s)$ cut out the same affine line precisely when
$(v,s)=(u,t)$ or $(v,s)=(-u,-t)$. This also holds for lines through the origin.

Source: Derived here for the identifications posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a, b), printed p. 128. -/
theorem same_line (u v : Circle) (t s : ℝ) : normalLine (u, t) = normalLine (v, s) ↔
    (v = u ∧ s = t) ∨ (v = -u ∧ s = -t) := by
  constructor
  · intro e
    have h (r : ℝ) : (((t : ℂ) + r * I) * (u / v : ℂ)).re = s := by
      have h := frame_mem u t r; rw [e] at h
      simpa only [mul_div_assoc] using (incidence ..).mp h
    have a := h 0; have b := h 1
    simp only [ofReal_zero, zero_mul, add_zero, mul_re, ofReal_re, ofReal_im, sub_zero,
      ofReal_one, one_mul, add_re, I_re, add_im, I_im, zero_add] at a b
    have hi : (u / v : ℂ).im = 0 := by linarith
    have hreal : (u / v : ℂ) = (((u / v : ℂ).re : ℝ) : ℂ) := Complex.ext rfl hi
    have hnorm : ‖(u / v : ℂ)‖ = 1 := by simp
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases abs_eq_abs.mp (show |(u / v : ℂ).re| = |(1 : ℝ)| by simpa using hnorm) with h1 | h1
    · have uv : (u / v : ℂ) = 1 := by rw [hreal, h1]; norm_num
      exact Or.inl ⟨Subtype.ext (by simpa using ((div_eq_iff (Circle.coe_ne_zero v)).mp uv).symm),
        by rw [h1] at a; linarith⟩
    · have uv : (u / v : ℂ) = -1 := by rw [hreal, h1]; norm_num
      have hu := (div_eq_iff (Circle.coe_ne_zero v)).mp uv
      exact Or.inr ⟨Subtype.ext (by simp only [Circle.coe_neg]; linear_combination hu),
        by rw [h1] at a; linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); · rfl
    exact (flip_line u t).symm

end Topology.AffineLineSpace
