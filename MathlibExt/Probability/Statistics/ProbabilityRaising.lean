/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Probability raising for two events

Let `P` be a probability measure and `A`, `B` measurable events. If `0 < P(A) < 1`, the
conditional difference `P(B | A) - P(B | Aᶜ)` has the sign of `P(A ∩ B) - P(A)P(B)`.
If also `0 < P(B) < 1`, then `A` raises the probability of `B` exactly when `B` raises
that of `A`. The one-way real-measure identity itself needs no hypothesis on `B`.

With positive probability in both `B ∖ A` and `A ∖ B`, both marginals must lie strictly
between zero and one, and both ordinary conditional ratios are finite. On that domain, if
`P(A ∩ B) > P(A)P(B)`, the forward ratio exceeds the reverse ratio exactly when `P(A) > P(B)`.
This orders frequencies, not occurrence times or causal effects.

Source: L. Olde Loohuis et al., *Inferring Tree Causal Models of Cancer Progression with
Probability Raising* (2014), propositions 1–3 and File S1, pp. 19–20,
<https://doi.org/10.1371/journal.pone.0108358>.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory.ProbabilityRaising

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}

private theorem condReal_apply (hA : MeasurableSet A) :
    (P[|A]).real B = P.real (A ∩ B) / P.real A := by
  simp only [Measure.real, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

variable [IsProbabilityMeasure P]

private theorem condReal_compl_apply (hA : MeasurableSet A) :
    (P[|Aᶜ]).real B = (P.real B - P.real (A ∩ B)) / (1 - P.real A) := by
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := B) hA
  rw [inter_comm B A] at hsplit
  rw [condReal_apply hA.compl, measureReal_compl hA, probReal_univ, inter_comm Aᶜ B]
  exact congrArg (· / (1 - P.real A)) (eq_sub_of_add_eq' hsplit)

/-- For a probability measure `P` and a measurable event `A` with `0 < P(A) < 1`, the
conditional difference for `B` is `(P(A ∩ B) - P(A)P(B)) / (P(A)(1 - P(A)))`. No interior
support assumption on `B` is needed. -/
theorem condReal_sub_condReal_compl (hA : MeasurableSet A)
    (hx : 0 < P.real A) (hx' : P.real A < 1) :
    (P[|A]).real B - (P[|Aᶜ]).real B =
      (P.real (A ∩ B) - P.real A * P.real B) / (P.real A * (1 - P.real A)) := by
  rw [condReal_apply hA, condReal_compl_apply hA]
  field_simp [hx.ne', (sub_pos.mpr hx').ne']
  ring

/-- Under a probability measure, a measurable event `A` of probability strictly between zero
and one raises the conditional probability of `B` exactly when the joint probability exceeds
the product of the marginals. -/
theorem condReal_compl_lt_iff (hA : MeasurableSet A) (hx : 0 < P.real A) (hx' : P.real A < 1) :
    (P[|Aᶜ]).real B < (P[|A]).real B ↔ P.real A * P.real B < P.real (A ∩ B) := by
  rw [← sub_pos, condReal_sub_condReal_compl hA hx hx',
    div_pos_iff_of_pos_right (mul_pos hx (sub_pos.mpr hx')), sub_pos]

/-- For two measurable events of probabilities strictly between zero and one under a
probability measure, raising the other's conditional probability is symmetric. This holds
even when one event is contained in the other. -/
theorem condReal_compl_lt_iff_swap (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hx : 0 < P.real A) (hx' : P.real A < 1) (hy : 0 < P.real B) (hy' : P.real B < 1) :
    (P[|Aᶜ]).real B < (P[|A]).real B ↔ (P[|Bᶜ]).real A < (P[|B]).real A := by
  rw [condReal_compl_lt_iff hA hx hx', condReal_compl_lt_iff hB hy hy',
    inter_comm A B, mul_comm (P.real A)]

/-- For a probability measure and measurable `A` with `P(A) < 1`, the conditional probability
of `B` given `Aᶜ` is positive exactly when `P(A ∩ B) < P(B)`. -/
theorem condReal_compl_pos_iff (hA : MeasurableSet A) (hx' : P.real A < 1) :
    0 < (P[|Aᶜ]).real B ↔ P.real (A ∩ B) < P.real B := by
  rw [condReal_compl_apply hA, div_pos_iff_of_pos_right (sub_pos.mpr hx'), sub_pos]

/-- The real quotient `P(B | A) / P(B | Aᶜ)` of conditional measures. For measurable events
under a probability law this is the ordinary finite probability-raising ratio when `P(A) > 0`
and `P(A ∩ B) < P(B)`: the latter ensures positive probability outside `A`, hence `P(A) < 1`.
Lean's totalized quotient at zero is not a finite statistical ratio. -/
@[expose] noncomputable def raisingRatio (P : Measure Ω) (A B : Set Ω) : ℝ :=
  (P[|A]).real B / (P[|Aᶜ]).real B

private theorem ratio_eq (hA : MeasurableSet A) (hx : 0 < P.real A)
    (hty : P.real (A ∩ B) < P.real B) :
    raisingRatio P A B = P.real (A ∩ B) * (1 - P.real A) /
      (P.real A * (P.real B - P.real (A ∩ B))) := by
  have h : P.real A + P.real (A ∩ B) < P.real (A ∪ B) + P.real (A ∩ B) := by
    rw [measureReal_union_add_inter' hA]
    exact add_lt_add_right hty _
  have hx' : P.real A < 1 := (lt_of_add_lt_add_right h).trans_le measureReal_le_one
  apply (div_eq_iff ((condReal_compl_pos_iff hA hx').2 hty).ne').2
  rw [condReal_apply hA, condReal_compl_apply hA]
  field_simp [hx.ne', (sub_pos.mpr hx').ne', (sub_pos.mpr hty).ne']

/-- Let `A,B` be measurable events under a probability law with marginals `x,y` and joint
probability `t`. If `t < min x y`, both discordant cells have positive mass, so `0 < x,y < 1`.
The difference between the forward and reverse finite ratios, multiplied by `xy(y-t)(x-t)`,
is `t(x-y)(t-xy)`, with no sign assumption on the association. -/
theorem mul_ratio_sub_ratio_swap (hA : MeasurableSet A) (hB : MeasurableSet B)
    (htx : P.real (A ∩ B) < P.real A) (hty : P.real (A ∩ B) < P.real B) :
    let x := P.real A
    let y := P.real B
    let t := P.real (A ∩ B)
    x * y * (y - t) * (x - t) * (raisingRatio P A B - raisingRatio P B A) =
      t * (x - y) * (t - x * y) := by
  have hx := measureReal_nonneg.trans_lt htx
  have hy := measureReal_nonneg.trans_lt hty
  dsimp only
  rw [ratio_eq hA hx hty, ratio_eq hB hy (by rwa [inter_comm B A]), inter_comm B A]
  field_simp [hx.ne', hy.ne', (sub_pos.mpr htx).ne', (sub_pos.mpr hty).ne']
  ring

/-- For two measurable events under a probability law, suppose each has positive mass outside
the other and the joint probability exceeds the product of the marginals. The outside masses
force both marginals to lie strictly between zero and one. The forward finite ratio exceeds
the reverse ratio exactly when `A` is more probable than `B`; this orders frequencies, not times. -/
theorem ratio_swap_lt_iff (hA : MeasurableSet A) (hB : MeasurableSet B)
    (htx : P.real (A ∩ B) < P.real A) (hty : P.real (A ∩ B) < P.real B)
    (hpos : P.real A * P.real B < P.real (A ∩ B)) :
    raisingRatio P B A < raisingRatio P A B ↔ P.real B < P.real A := by
  have h := mul_ratio_sub_ratio_swap hA hB htx hty
  have hx := measureReal_nonneg.trans_lt htx
  have hy := measureReal_nonneg.trans_lt hty
  have hscale := mul_pos (mul_pos (mul_pos hx hy) (sub_pos.mpr hty)) (sub_pos.mpr htx)
  have ht := (mul_pos hx hy).trans hpos
  rw [← sub_pos, ← mul_pos_iff_of_pos_left hscale, h,
    mul_pos_iff_of_pos_right (sub_pos.mpr hpos), mul_pos_iff_of_pos_left ht, sub_pos]

end ProbabilityTheory.ProbabilityRaising
