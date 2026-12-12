/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Exp

namespace InformationTheory

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

private lemma upper_tilt {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P]
    {X : A → ℝ} (hm : Measurable X) {a b : ℝ} (hab : a < b) (hb : 0 < P.real {x | b < X x})
    (hi : ∀ t : ℝ, Integrable (fun x => exp (t*X x)) P) :
    Tendsto (fun t => (P.tilted (fun x => t*X x)).real {x | X x ≤ a}) atTop (𝓝 0) := by
  let S := {x | X x ≤ a}
  let T := {x | b < X x}
  have hs : MeasurableSet S := measurableSet_le hm measurable_const
  have ht : MeasurableSet T := measurableSet_lt measurable_const hm
  have bound (t : ℝ) (h : 0 ≤ t) :
      (P.tilted (fun x => t*X x)).real S ≤ exp ((a-b)*t) / P.real T := by
    let Z := ∫ x, exp (t*X x) ∂P
    have z0 : 0 < Z := integral_exp_pos (hi t)
    have hu : (∫ x in S, exp (t*X x) ∂P) ≤ exp (t*a) := calc
      _ ≤ ∫ _ in S, exp (t*a) ∂P :=
        setIntegral_mono_on (hi t).integrableOn integrableOn_const hs fun x hx =>
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx h)
      _ ≤ _ := by rw [setIntegral_const, smul_eq_mul];
                  exact mul_le_of_le_one_left (exp_pos _).le measureReal_le_one
    have hl : P.real T * exp (t*b) ≤ Z := calc
      _ = ∫ _ in T, exp (t*b) ∂P := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ x in T, exp (t*X x) ∂P :=
        setIntegral_mono_on integrableOn_const (hi t).integrableOn ht fun x hx =>
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) h)
      _ ≤ _ := setIntegral_le_integral (hi t) (ae_of_all _ fun _ => (exp_pos _).le)
    rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_div,
      ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _ => (exp_pos _).le)) z0.le)]
    change _ / Z ≤ _
    calc _ ≤ exp (t*a) / (P.real T*exp (t*b)) := div_le_div₀ (exp_pos _).le hu
          (mul_pos hb (exp_pos _)) hl
         _ = _ := by rw [show (a-b)*t = t*a-t*b by ring, exp_sub]; ring
  have lim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hab))).div_const (P.real T)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div,Function.comp_def] using lim)
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using bound t ht

/-- **Exponential tilts favor the extreme scores.** Let $X$ be a measurable real-valued score on a
probability space with law $P$ on the sample space. Suppose $Z(t)=\mathbb{E}_P[e^{tX}]$ is finite
for every real $t$, and let $P_t$ have density $e^{tX}/Z(t)$ with respect to $P$.
For real $a<b$, if $P(X>b)>0$, then $P_t(X\le a)\to 0$ as $t\to+\infty$.
If $P(X<a)>0$, then $P_t(X\ge b)\to 0$ as $t\to-\infty$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Theorem 15.8(d), pp. 298–299 (the two tail limits for the law of a real
random variable). <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem tilted_score_concentration {A : Type*} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] (X : A → ℝ) (hm : Measurable X)
    (hi : ∀ t : ℝ, Integrable (fun x => exp (t*X x)) P) {a b : ℝ} (hab : a < b) :
    (0 < P.real {x | b < X x} →
      Tendsto (fun t => (P.tilted (fun x => t*X x)).real {x | X x ≤ a}) atTop (𝓝 0)) ∧
    (0 < P.real {x | X x < a} →
      Tendsto (fun t => (P.tilted (fun x => t*X x)).real {x | b ≤ X x}) atBot (𝓝 0)) := by
  refine ⟨fun hb => upper_tilt P hm hab hb hi, fun ha => ?_⟩
  have h := upper_tilt P (X := fun x => -X x) hm.neg (neg_lt_neg hab)
    (by simpa using ha) (fun t => by simpa using hi (-t))
  simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop

end InformationTheory
