/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import MathlibExt.InformationTheory.DonskerVaradhanFormula

/-! # Binary relative entropy for separated test probabilities -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.InformationTheory

/-- **Binary divergence across an error threshold.** Suppose $0<\delta<1/2$ and $p,q$ are
probabilities with $p\le\delta$ and $q\ge 1-\delta$. Then the binary divergence in nats
satisfies $d(\delta,1-\delta)\le d(p,q)$, including when $p=0$ or $q=1$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
proof of Theorem 1, equation (2), p. 4 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The comparison is
used for identification errors; it is not stated as a separate lemma. -/
theorem binaryRelativeEntropy_le_of_separated {δ p q : unitInterval} (hδ : 0 < (δ : ℝ))
    (hhalf : (δ : ℝ) < 1 / 2) (hp : p ≤ δ) (hq : unitInterval.symm δ ≤ q) :
    binaryRelativeEntropy δ (unitInterval.symm δ) ≤ binaryRelativeEntropy p q := by
  let x : ℝ := δ
  let u : ℝ := 1 - x
  have hx : 0 < x := hδ
  have hxu : x < u := by dsimp [u, x]; linarith
  have hu := hx.trans hxu
  have hxu1 : x + u = 1 := by dsimp [u]; ring
  have hp' : (p : ℝ) ≤ x := hp
  have hq' : u ≤ (q : ℝ) := hq
  let L := Real.log (u/x)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hx).mpr hxu.le)
  have h0 : unitInterval.symm δ = 0 → δ = 0 := by
    intro h; have e := congrArg Subtype.val h; change u = 0 at e; linarith
  have h1 : unitInterval.symm δ = 1 → δ = 1 := by
    intro h; have e := congrArg Subtype.val h; change u = 1 at e; linarith
  rw [binaryRelativeEntropy_eq_ofReal _ _ h0 h1]
  let f (b : Bool) : ℝ := if b then -L else L
  have bound := DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := bernoulliMeasure true false p) (ν := bernoulliMeasure true false q)
    (measurable_of_countable f) (C := L) (fun b ↦ by cases b <;> simp [f, abs_of_nonneg hL])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) bound
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  have el : Real.exp L = u / x := Real.exp_log (div_pos hu hx)
  have enl : Real.exp (-L) = x / u := by rw [Real.exp_neg, el, inv_div]
  have av : (q : ℝ) * (x/u) + (1-(q : ℝ)) * (u/x) ≤ 1 := by
    have hrat : x/u ≤ u/x := (div_le_one hu).2 hxu.le |>.trans ((one_le_div hx).2 hxu.le)
    have hbase : u * (x/u) + (1-u) * (u/x) = 1 := by
      have : 1-u = x := by linarith
      rw [this]; field_simp; nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hrat)]
  have pos : 0 < (q : ℝ) * (x/u) + (1-(q : ℝ)) * (u/x) :=
    add_pos_of_pos_of_nonneg (mul_pos (hu.trans_le hq') (div_pos hx hu))
      (mul_nonneg (sub_nonneg.mpr q.2.2) (div_pos hu hx).le)
  change x * Real.log (x/u) + u * Real.log (u/(1-u)) ≤
    (p : ℝ) * -L + (1-(p : ℝ)) * L - Real.log ((q : ℝ)*Real.exp (-L) + (1-(q : ℝ))*Real.exp L)
  rw [show 1-u=x by linarith, show Real.log (x/u) = -L by rw [← inv_div, Real.log_inv], enl, el]
  nlinarith [Real.log_nonpos pos.le av, mul_nonneg (sub_nonneg.mpr hp') hL]

end MathlibExt.InformationTheory
