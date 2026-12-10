/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Laws
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

@[expose] public section

/-!
# The quantile construction of a triangular law agrees with `TriangularValueLaw`

The triangular law `TRI(v, q)` of Alaei, Hartline, Niazadeh, Pountourakis and Yuan (Games and
Economic Behavior 118, 2019), as used by Jin, Lu, Tang and Xiao (*Tight revenue gaps among
simple mechanisms*, §2.1), is built in `Laws.lean` by the quantile construction: `triLaw v q`
is the image of the uniform law on `(0, 1]` under `u ↦ min v (c (u⁻¹ - 1))`, `c = vq/(1-q)`.
For `0 < v` and `0 < q < 1` it coincides with the Stieltjes construction
`SingleItemPricing.triLaw ⟨v, c, _, _⟩`: both have upper tail `p ↦ Pr[b ≥ p]` equal to `1`
for `p ≤ 0`, `c / (c + p)` on `(0, v]` and `0` above `v`.

The function `triLaw` is an auxiliary totalized formula: for parameters outside that range
(`q = 0`, `q = 1`, where `c` is a division by zero, and `v = 0`) it returns the point mass at
`min v 0`. This says nothing about the paper's `TRI(v, 1)`, which is the point mass at `v`;
every use here has `0 < v` and `0 < q < 1`.
-/

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

/-- The library parameter of `TRI(v, q)` for `0 < v` and `0 < q < 1`. -/
noncomputable def triParam {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    SingleItemPricing.TriParam :=
  ⟨v, v * q / (1 - q), hv, div_pos (mul_pos hv hq0) (by linarith)⟩

/-- For c > 0 and v > 0, the capped law accepts the price p with probability 0 if v < p and
c/(max p 0 + c) otherwise. -/
theorem acceptProb_cappedLaw_eq {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (p : ℝ) :
    acceptProb (cappedLaw c v) p = if v < p then 0 else c / (max p 0 + c) := by
  split_ifs with h
  · exact acceptProb_cappedLaw_of_lt h
  · push Not at h
    rcases le_or_gt p 0 with hp | hp
    · rw [acceptProb_cappedLaw_of_nonpos hc hv.le hp, max_eq_right hp, zero_add, div_self hc.ne']
    · rw [acceptProb_cappedLaw hc hp h, max_eq_left hp.le, add_comm]

/-- **The capped law is the library triangular law.** -/
theorem cappedLaw_eq_triLaw (θ : SingleItemPricing.TriParam) :
    cappedLaw θ.r θ.v = SingleItemPricing.triLaw θ := by
  refine Measure.ext_of_Ici _ _ fun p => ?_
  have h1 := acceptProb_cappedLaw_eq θ.r_pos θ.v_pos p
  rw [← SingleItemPricing.acceptProb_triLaw θ p] at h1
  unfold acceptProb at h1
  rw [measureReal_def, measureReal_def] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- **The quantile construction of `TRI(v, q)` is the Stieltjes construction with scale
`vq/(1-q)`**, for `0 < v` and `0 < q < 1`. -/
theorem triLaw_eq_library {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    triLaw v q = SingleItemPricing.triLaw (triParam hv hq0 hq1) :=
  cappedLaw_eq_triLaw (triParam hv hq0 hq1)

/-- For 0 < v and 0 < q < 1, the scale r = vq/(1 − q) of triParam satisfies r/(v + r) = q. -/
theorem triParam_atom {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    (triParam hv hq0 hq1).r / ((triParam hv hq0 hq1).v + (triParam hv hq0 hq1).r) = q := by
  simp only [triParam]
  have : 1 - q ≠ 0 := by linarith
  field_simp
  ring

lemma cappedLaw_zero (v : ℝ) : cappedLaw 0 v = Measure.dirac (min v 0) := by
  unfold cappedLaw
  simp only [zero_mul]
  rw [Measure.map_const, measure_univ, one_smul]

/-- The auxiliary formula at `q = 0`: the point mass at `min v 0` (at `0` when `v ≥ 0`). -/
theorem triLaw_q_zero (v : ℝ) : triLaw v 0 = Measure.dirac (min v 0) := by
  rw [triLaw, mul_zero, zero_div, cappedLaw_zero]

/-- The auxiliary formula at `q = 1`: division by zero gives `c = 0` and the point mass at
`min v 0`. (The paper's `TRI(v, 1)` is the point mass at `v`; it is not this value.) -/
theorem triLaw_q_one (v : ℝ) : triLaw v 1 = Measure.dirac (min v 0) := by
  rw [triLaw, sub_self, div_zero, cappedLaw_zero]

/-- The auxiliary formula at `v = 0`: the point mass at `0`. -/
theorem triLaw_v_zero (q : ℝ) : triLaw 0 q = Measure.dirac 0 := by
  rw [triLaw, zero_mul, zero_div, cappedLaw_zero, min_self]

/-- Negative and zero prices are accepted surely by `TRI(v, q)`, `0 < v`, `0 < q < 1`. -/
theorem refuseProb_triLaw_of_nonpos {v q p : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : p ≤ 0) : refuseProb (triLaw v q) p = 0 := by
  rw [refuseProb_triLaw hv hq0 hq1, triRefuse, ite_eq_left hp]

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
