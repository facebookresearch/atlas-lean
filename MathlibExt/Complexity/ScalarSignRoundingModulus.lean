/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Analysis
open Real Set

private lemma defect_le (x a : ℝ) (ha : |a| = 1) :
    |x ^ 2 - 1| ≤ |x - a| * (|x - a| + 2) := by
  have hsq : a ^ 2 = 1 := by rw [← sq_abs, ha]; norm_num
  have hplus : |x + a| ≤ |x - a| + 2 := by
    calc |x + a| = |(x - a) + 2 * a| := by ring_nf
         _ ≤ |x - a| + |2 * a| := abs_add_le ..
         _ = _ := by rw [abs_mul, ha]; norm_num
  rw [show x ^ 2 - 1 = (x - a) * (x + a) by nlinarith only [hsq], abs_mul]
  exact mul_le_mul_of_nonneg_left hplus (abs_nonneg _)

/-- **The distance to a sign has an exact lower envelope at fixed quadratic defect.**
For $t\ge0$, among all real $x$ and signs $a$ with $|x^2-1|\ge t$, the minimum of
$|x-a|$ is $\sqrt{1+t}-1$. With $0\le\delta\le1/1600$, a defect strictly larger than
$39\sqrt\delta$ therefore forces squared error at least $169\delta$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.5, p. 271, which asks for the lower bound 169δ under its
strict squared-score defect and 0≤δ≤1/1600. The attained minimum distance for a closed defect
threshold and the stronger exact modulus behind the stated estimate are proved here. -/
theorem scalar_sign_rounding_modulus (t : ℝ) (ht : 0 ≤ t) :
    IsLeast {d : ℝ | ∃ x a : ℝ, |a| = 1 ∧ t ≤ |x ^ 2 - 1| ∧ d = |x - a|}
      (sqrt (1 + t) - 1) ∧
      (∀ δ x a : ℝ, δ ∈ Icc (0 : ℝ) (1 / 1600) → |a| = 1 →
        39 * sqrt δ < |x ^ 2 - 1| → 169 * δ ≤ |a - x| ^ 2) := by
  have rt := sq_sqrt (show 0 ≤ 1 + t by linarith)
  have one : 1 ≤ sqrt (1 + t) := by nlinarith only [rt, ht, sqrt_nonneg (1+t)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨sqrt (1+t), 1, abs_one, ?_, (abs_of_nonneg (sub_nonneg.mpr one)).symm⟩
    rw [rt, add_sub_cancel_left, abs_of_nonneg ht]
  · rintro _ ⟨x, a, ha, h, rfl⟩
    nlinarith only [rt, h.trans (defect_le x a ha), abs_nonneg (x-a), one]
  · intro δ x a hδ ha err
    have r := sq_sqrt hδ.1
    have r0 := sqrt_nonneg δ
    have r1 : sqrt δ ≤ 1 / 40 := by nlinarith only [r,hδ.2,r0]
    have gap : 13 * sqrt δ ≤ |x-a| := by
      by_contra! small
      have step := mul_self_lt_mul_self (abs_nonneg _) small
      have prod := mul_nonneg r0 (sub_nonneg.mpr r1)
      nlinarith only [step,small,prod,r0,err,defect_le x a ha]
    rw [abs_sub_comm]
    nlinarith only [r, mul_self_le_mul_self (by positivity) gap]

end MathlibExt.Analysis
