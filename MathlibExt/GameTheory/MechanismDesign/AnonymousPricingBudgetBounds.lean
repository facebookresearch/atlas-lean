/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lower size and drop bounds for the potential budget `R`

`R(p) = p log(p² / (p² - 1))` is the right-hand side of constraint (C2) of Program (P1) in Jin,
Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*, arXiv:1811.00763v1. For
prices `p > 1` this file proves:

* `inv_le_R`: `1 / p ≤ R p`, the lower size bound of Lemma 3(3) of that paper;
* `sub_div_sq_le_R_sub`: `(b - a) / b² ≤ R a - R b` for `1 < a ≤ b`, a lower bound on the drop of
  `R` over `[a, b]`.

The proofs here use `log_ratio_ge` (`1 / p² ≤ log (p² / (p² - 1))`) and `alaeiDeriv_le`
(`R'(p) ≤ -1 / (p² - 1)`) from `ExAnteRelaxation.AlaeiFunctions`. The upper size bound
`R p ≤ p / (p² - 1)` is `alaeiV_le` there and is not restated here. Lemma 3(3) states
`1 / p² ≤ |R'(p)|`; the drop bound follows from the stronger `R'(p) ≤ -1 / (p² - 1)` by the mean
value theorem. The paper uses the derivative bound with the convexity of `R` in the proofs of
Lemma 13 (Appendix E.1) and Lemma 20 (Analysis III).
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- **Lower size bound for `R`.** For every price `p > 1`, `1 / p ≤ R p`.

The hypothesis `1 < p` is needed: at `p = 1` the convention `log 0 = 0` gives `R 1 = 0 < 1`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 3(3) (proof in Appendix B.2). -/
theorem inv_le_R {p : ℝ} (hp : 1 < p) : 1 / p ≤ R p := by
  have h := ExAnteRelaxation.log_ratio_ge hp
  have hp0 : 0 < p := by linarith
  have e : 1 / p = p * (1 / p ^ 2) := by field_simp
  rw [e, R]
  exact mul_le_mul_of_nonneg_left h hp0.le

/-- **Lower bound on the drop of `R`.** For prices `1 < a ≤ b`, `(b - a) / b² ≤ R a - R b`. Both
sides are `0` when `a = b`.

The proof uses `R'(x) ≤ -1 / (x² - 1) ≤ -1 / b²` on `[a, b]` and the mean value theorem. The
hypothesis `1 < a` cannot be dropped: if `a = 1 < b`, then `R 1 = 0` by `log 0 = 0`, so the right
side is `-R b < 0`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 3(3), states `1 / p² ≤ |R'(p)|`;
the drop bound here follows by the mean value theorem. -/
theorem sub_div_sq_le_R_sub {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) / b ^ 2 ≤ R a - R b := by
  have hb : 1 < b := ha.trans_le hab
  have hb2 : 0 < b ^ 2 := by positivity
  have hd {x : ℝ} (hx : 1 < x) :
      HasDerivAt (fun x => R x + x / b ^ 2) (RDeriv x + 1 / b ^ 2) x :=
    ((hasDerivAt_R' hx).add ((hasDerivAt_id x).div_const (b ^ 2))).congr_deriv (by simp)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hd (ha.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      have hxi := interior_subset hx
      have hx1 : 1 < x := ha.trans_le hxi.1
      rw [(hd hx1).deriv]
      have h1 := ExAnteRelaxation.alaeiDeriv_le hx1
      have h2 : 1 / b ^ 2 ≤ 1 / (x ^ 2 - 1) :=
        one_div_le_one_div_of_le (by nlinarith) (by nlinarith [hxi.2, hx1])
      linarith)
  have := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  have e : (b - a) / b ^ 2 = b / b ^ 2 - a / b ^ 2 := by ring
  linarith

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
