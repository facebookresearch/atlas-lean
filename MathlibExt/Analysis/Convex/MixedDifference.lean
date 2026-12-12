/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signs of rectangular second differences

Two increments with opposite orientations reverse the convexity inequality. No
monotonicity or differentiability assumption on the function is needed.
-/

@[expose] public section

open Set SignType

/-- For a real function convex on the whole line, translating any nonnegative increment
by a nonnegative amount cannot decrease it. Either increment may be zero.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Methods,
Eqs. (16)–(17), https://doi.org/10.1371/journal.pgen.1012073; weak form derived here. -/
theorem ConvexOn.mixedDifference_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ f (x + a + b) - f (x + a) - f (x + b) + f x := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have h₁ := hf.secant_mono_aux1 (mem_univ x) (mem_univ (x + a + b))
    (show x < x + a by linarith) (by linarith)
  have h₂ := hf.secant_mono_aux1 (mem_univ x) (mem_univ (x + a + b))
    (show x < x + b by linarith) (by linarith)
  by_contra! h
  nlinarith only [h₁, h₂, mul_neg_of_pos_of_neg (add_pos ha hb) h]

/-- For any convex real function on the line and any two oriented real steps, a nonzero
rectangular second difference has the product of the two step signs. Unlike the strictly
convex case, the difference can vanish even when both steps are nonzero.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Methods, Eqs. (16)–(17),
https://doi.org/10.1371/journal.pgen.1012073; non-strict curvature version derived here. -/
theorem ConvexOn.sign_mixedDifference_of_ne_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (x a b : ℝ) (hn : f (x + a + b) - f (x + a) - f (x + b) + f x ≠ 0) :
    sign (f (x + a + b) - f (x + a) - f (x + b) + f x) = sign a * sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := hf.mixedDifference_nonneg (x + a + b) (neg_nonneg.mpr ha.le) (neg_nonneg.mpr hb.le)
      ring_nf at h hn ⊢
      rw [sign_pos (lt_of_le_of_ne (by linarith only [h]) hn.symm),
        sign_neg ha, sign_neg hb]; decide
    · simp
    · have h := hf.mixedDifference_nonneg (x + a) (neg_nonneg.mpr ha.le) hb.le
      ring_nf at h hn ⊢
      rw [sign_neg (lt_of_le_of_ne (by linarith only [h]) hn), sign_neg ha, sign_pos hb]; decide
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := hf.mixedDifference_nonneg (x + b) ha.le (neg_nonneg.mpr hb.le)
      ring_nf at h hn ⊢
      rw [sign_neg (lt_of_le_of_ne (by linarith only [h]) hn), sign_pos ha, sign_neg hb]; decide
    · simp
    · rw [sign_pos (lt_of_le_of_ne (hf.mixedDifference_nonneg x ha.le hb.le) hn.symm),
        sign_pos ha, sign_pos hb]; decide

private theorem mixedDifference_pos {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < f (x + a + b) - f (x + a) - f (x + b) + f x := by
  have h₁ := hf.secant_strict_mono_aux1 (mem_univ x) (mem_univ (x + a + b))
    (show x < x + a by linarith) (by linarith)
  have h₂ := hf.secant_strict_mono_aux1 (mem_univ x) (mem_univ (x + a + b))
    (show x < x + b by linarith) (by linarith)
  by_contra! h
  nlinarith only [h₁, h₂, mul_nonpos_of_nonneg_of_nonpos (add_pos ha hb).le h]

/-- For a strictly convex real function on the whole line, the sign of the rectangular
second difference with real increments `a, b` at any `x` is the product of their signs,
including zero increments. No differentiability or monotonicity is required.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Methods,
Eqs. (16)–(17), https://doi.org/10.1371/journal.pgen.1012073; oriented form derived here. -/
theorem StrictConvexOn.sign_mixedDifference {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (x a b : ℝ) : sign (f (x + a + b) - f (x + a) - f (x + b) + f x) = sign a * sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := mixedDifference_pos hf (x + a + b) (neg_pos.mpr ha) (neg_pos.mpr hb)
      ring_nf at h ⊢
      rw [sign_pos (by linarith only [h]), sign_neg ha, sign_neg hb]; decide
    · simp
    · have h := mixedDifference_pos hf (x + a) (neg_pos.mpr ha) hb
      ring_nf at h ⊢
      rw [sign_neg (by linarith only [h]), sign_neg ha, sign_pos hb]; decide
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := mixedDifference_pos hf (x + b) ha (neg_pos.mpr hb)
      ring_nf at h ⊢
      rw [sign_neg (by linarith only [h]), sign_pos ha, sign_neg hb]; decide
    · simp
    · rw [sign_pos (mixedDifference_pos hf x ha hb), sign_pos ha, sign_pos hb]; decide
