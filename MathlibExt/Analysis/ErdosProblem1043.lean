/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1043.lean` (google-deepmind/formal-conjectures, commit
f87fce5f938c694fd9bae38ce737f8d16415a1f5):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A polynomial sublevel set with long projections in every direction
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace MathlibExt.Analysis.ErdosProblem1043Wanted

/-- The sublevel set `{z : |f(z)| ≤ 1}`. -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- One-dimensional Hausdorff length of the orthogonal projection of the
sublevel set onto the real line spanned by `u`. -/
noncomputable def projectionLength (f : Polynomial ℂ) (u : ℂ) : ℝ≥0∞ :=
  MeasureTheory.Measure.hausdorffMeasure 1
    ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f)

/-- The historical uniform length-2 projection claim. -/
def conjecture : Prop :=
  ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
    ∃ (u : ℂ), ‖u‖ = 1 ∧
    projectionLength f u ≤ 2

-- Along this segment, the eighth power stays in the real interval [0, c].
private lemma diameter_subset {z : ℂ} {c : ℝ} (hz : z ^ 8 = (c : ℂ))
    (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) :
    segment ℝ (-z) z ⊆ levelSet ((X : ℂ[X]) ^ 8 - 1) := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have habs : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : (b - a) ^ 8 ≤ 1 := by
    simpa only [(show Even 8 by decide).pow_abs] using
      pow_le_one₀ (abs_nonneg (b - a)) habs (n := 8)
  have hmem : a • (-z) + b • z = ((b - a : ℝ) : ℂ) * z := by
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub]; ring
  change ‖eval _ ((X : ℂ[X]) ^ 8 - 1)‖ ≤ 1
  rw [hmem, eval_sub, eval_pow, eval_X, eval_one, mul_pow, hz, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor
  · linarith [mul_nonneg (by positivity : 0 ≤ (b - a) ^ 8) hc₀]
  · linarith [mul_le_mul_of_nonneg_right hp hc₀]

-- The projection of a diameter is a segment of length twice its projected radius.
private lemma projection_radius_le_one {f : ℂ[X]} {u : ℂ} (hu : ‖u‖ = 1)
    (hlen : projectionLength f u ≤ 2) {z : ℂ} (hz : segment ℝ (-z) z ⊆ levelSet f) :
    |inner ℝ u z| ≤ 1 := by
  let p := (ℝ ∙ u).orthogonalProjectionOnto
  have hseg : segment ℝ (p (-z)) (p z) ⊆ p '' levelSet f := by
    calc
      segment ℝ (p (-z)) (p z) = p '' segment ℝ (-z) z :=
        (image_segment ℝ p.toLinearMap.toAffineMap (-z) z).symm
      _ ⊆ p '' levelSet f := Set.image_mono hz
  have hed : edist (p (-z)) (p z) ≤ 2 := by
    rw [← MeasureTheory.hausdorffMeasure_segment]
    exact (measure_mono hseg).trans hlen
  have hdist := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hed
  rw [edist_dist, ENNReal.toReal_ofReal (dist_nonneg), ENNReal.toReal_ofNat,
    map_neg, dist_eq_norm, show -p z - p z = -(p z + p z) by abel, norm_neg,
    ← two_smul ℝ, norm_smul] at hdist
  have hnorm : ‖p z‖ = |inner ℝ u z| := by
    change ‖(ℝ ∙ u).starProjection z‖ = _
    rw [Submodule.starProjection_unit_singleton ℝ hu, norm_smul, hu, mul_one, Real.norm_eq_abs]
  rw [hnorm, Real.norm_of_nonneg (by norm_num)] at hdist
  linarith

private lemma octagon_bound {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (ha : a ≤ 0.92) (hs : a + b ≤ 1.3) : a ^ 2 + b ^ 2 < 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr ha),
    mul_nonneg hb (sub_nonneg.mpr hs)]

/--
There exists a monic polynomial $f\in\mathbb C[X]$ of degree at least $1$ such that, for every
$u\in\mathbb C$ with $|u|=1$, the orthogonal projection of $\{z\in\mathbb C:|f(z)|\le 1\}$ onto
$\mathbb R u$ has one-dimensional Hausdorff measure strictly greater than $2$.

This answers the question of Erdős, Herzog and Piranian in
[Erdős Problem 1043](https://www.erdosproblems.com/1043). The record (page read 10 December 2026)
credits Pommerenke with a stronger result: some monic polynomial has a closed unit sublevel set
whose projection onto each line has measure at least $2.386$.

Source: T. F. Bloom, Erdős Problems, Problem #1043, https://www.erdosproblems.com/1043.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨u, hu, hlen⟩ := h ((X : ℂ[X]) ^ 8 - 1) (monic_X_pow_sub_one (by decide)) (by
    rw [← C_1, degree_X_pow_sub_C (by decide)]; norm_num)
  -- Take diameters in the two coordinate and two diagonal directions.
  have bound (x y c : ℝ) (hz : (⟨x, y⟩ : ℂ) ^ 8 = (c : ℂ)) (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) :
      |x * u.re + y * u.im| ≤ 1 := by
    simpa [Complex.inner, Complex.mul_re] using
      projection_radius_le_one hu hlen (diameter_subset hz hc₀ hc₂)
  have hx := bound 1.09 0 (1.09 ^ 8) (by norm_num [Complex.ext_iff, pow_succ,
    Complex.mul_re, Complex.mul_im]) (by norm_num) (by norm_num)
  have hy := bound 0 1.09 (1.09 ^ 8) (by norm_num [Complex.ext_iff, pow_succ,
    Complex.mul_re, Complex.mul_im]) (by norm_num) (by norm_num)
  have hp := bound 0.77 0.77 (16 * 0.77 ^ 8) (by norm_num [Complex.ext_iff, pow_succ,
    Complex.mul_re, Complex.mul_im]) (by norm_num) (by norm_num)
  have hm := bound 0.77 (-0.77) (16 * 0.77 ^ 8) (by norm_num [Complex.ext_iff, pow_succ,
    Complex.mul_re, Complex.mul_im]) (by norm_num) (by norm_num)
  have hxy : |u.re| + |u.im| ≤ 1.3 := by
    rcases abs_le.mp hp with ⟨hp₁, hp₂⟩
    rcases abs_le.mp hm with ⟨hm₁, hm₂⟩
    rcases le_total 0 u.re with h₁ | h₁ <;> rcases le_total 0 u.im with h₂ | h₂ <;>
      simp [abs_of_nonneg, abs_of_nonpos, h₁, h₂] <;> linarith
  have hbounds : |u.re| ≤ 0.92 ∧ |u.im| ≤ 0.92 := by
    simp only [zero_mul, add_zero, zero_add, abs_mul, abs_of_pos (by norm_num : 0 < (1.09 : ℝ))]
      at hx hy
    constructor <;> linarith
  have hnorm := Complex.sq_norm_sub_sq_re u
  rw [hu, one_pow] at hnorm
  rcases le_total |u.im| |u.re| with hle | hle
  · have hlt := octagon_bound (abs_nonneg _) hle hbounds.1 hxy
    rw [sq_abs, sq_abs] at hlt
    linarith
  · have hlt := octagon_bound (abs_nonneg _) hle hbounds.2
      (by simpa only [add_comm |u.im| |u.re|] using hxy)
    rw [sq_abs, sq_abs] at hlt
    linarith

end MathlibExt.Analysis.ErdosProblem1043Wanted
