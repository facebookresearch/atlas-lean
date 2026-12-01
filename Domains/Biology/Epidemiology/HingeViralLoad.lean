/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hinge model of log viral load and the test-detectable window

The within-host model of SARS-CoV-2 viral load of D. B. Larremore, B. Wilder, E. Lester,
S. Shehata, J. M. Burke, J. A. Hay, M. Tambe, M. J. Mina and R. Parker, *Test sensitivity is
secondary to frequency and turnaround time for COVID-19 screening*, Science Advances 7 (2021),
eabd5393 (doi:10.1126/sciadv.abd5393), Materials and Methods, “Viral loads”, “Infectiousness”
and “Testing, isolation, and sample-to-answer turnaround times”, and Fig. 7.

## Model

Time `t` is in days since exposure, and `v t = log₁₀ V(t)` is the log viral load, with `V(t)` in
copies per ml. In the hinge model it is the continuous piecewise-linear function through the
control points `(t₀, 3)`, `(tp, vp)` and `(tf, 6)`, where `t₀ < tp < tf` and `vp > 6`: it rises
linearly from `3` at `t₀`, when the viral load first reaches `10³`, to the peak `vp` at `tp`, and
then decays linearly, through the culture threshold `6` at `tf` and below it, until recovery at
`v = 3`, at the time `tp + (vp - 3) * (tf - tp) / (vp - 6)`. `logViralLoad` continues both linear
pieces to all of `ℝ`. The continuations lie below `3` (`logViralLoad_lt_three_of_lt`,
`logViralLoad_lt_three_of_gt`), so below every limit of detection `10 ^ ℓ` with `ℓ ≥ 3` and below
the culture threshold: they add no time to any window below, and nothing to the infectiousness.

For a test with limit of detection `10 ^ ℓ`, `3 ≤ ℓ < vp`, two sets of times are described. The
detectable window `{t ≥ t₀ | v t ≥ ℓ}`, the times at which the viral load is at least the limit,
is the closed interval `[aℓ, bℓ]`, with `aℓ = t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)` and
`bℓ = tp + (vp - ℓ) * (tf - tp) / (vp - 6)`. The source counts a test as positive when the viral
load exceeds the limit, `V(t) > 10 ^ ℓ`, and the times `{t ≥ t₀ | v t > ℓ}` at which it does form
the open interval `(aℓ, bℓ)`. A person is infectious while `v t > 6`, and in the source's main
analysis the infectiousness is proportional to `(v t - 6)₊ = max (v t - 6) 0`, the
log-proportional infectiousness.

In the source's simulations the control points are random: `t₀ ∼ U[2.5, 3.5]`, `vp ∼ U[7, 11]` and
`tp - t₀ ∼ 0.5 + Gamma(1.5)`, at most `3`; `tf - tp ∼ U[4, 9]` for an asymptomatic infection,
while a symptomatic one has its symptom onset `ts` with `ts - tp ∼ U[0, 3]` and
`tf - ts ∼ U[4, 9]`. These laws are the setting of the model, not hypotheses of the results, which
hold for all control points with `t₀ < tp < tf` and `vp > 6`. The infectiousness proportional to
`V(t) * 10⁻⁶` above `10⁶`, or constant above it, of the source's sensitivity analyses is not
modelled here.

## Main definitions

* `logViralLoad t₀ tp vp tf`: the hinge model `v` of log viral load.

## Main results

* `detectable_window`: for `3 ≤ ℓ < vp`, `{t | t₀ ≤ t ∧ ℓ ≤ v t} = [aℓ, bℓ]` and
  `{t | t₀ ≤ t ∧ ℓ < v t} = (aℓ, bℓ)`.
* `infectious_window`: the infectious window `{t | 6 < v t}` is `(a₆, tf)`, with
  `a₆ = t₀ + 3 * (tp - t₀) / (vp - 3)`; for `3 ≤ ℓ < vp` it is contained in either window of the
  test if and only if `ℓ ≤ 6`; and `a₆ - aℓ = (6 - ℓ) * (tp - t₀) / (vp - 3)`.
* `integral_infectiousness`: `t ↦ (v t - 6)₊` is integrable over `ℝ`, and its integral is
  `(vp - 6) / 2 * ((vp - 6) * (tp - t₀) / (vp - 3) + (tf - tp))`, the area of a triangle of height
  `vp - 6` over the infectious window.
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Biology.Epidemiology.HingeViralLoad

/-- **Hinge model of log viral load.** With the control points `(t₀, 3)`, `(tp, vp)` and
`(tf, 6)`, the log viral load `logViralLoad t₀ tp vp tf t` at `t` days after exposure is
`3 + (vp - 3) * (t - t₀) / (tp - t₀)` for `t ≤ tp` and `vp - (vp - 6) * (t - tp) / (tf - tp)` for
`t > tp`, read for all real arguments, with `x / 0 = 0`.

When `t₀ < tp < tf` and `vp > 6`, it is the continuous (`continuous_logViralLoad`) piecewise-linear
function through the three control points (`logViralLoad_at_t₀`, `logViralLoad_at_tp`,
`logViralLoad_at_tf`) that increases strictly up to the peak at `tp` (`strictMonoOn_logViralLoad`)
and decreases strictly afterwards (`strictAntiOn_logViralLoad`), below `6` after `tf` and below `3`
after the recovery time `tp + (vp - 3) * (tf - tp) / (vp - 6)`; it is below `3` before `t₀` too
(`logViralLoad_lt_three_of_lt`, `logViralLoad_lt_three_of_gt`). From `t₀`, when the viral load
first reaches `10³`, to recovery, it is the log viral load `log₁₀ V(t)`, with `V(t)` in copies
per ml, of an infected person; outside that span it continues the two linear pieces.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral loads”,
and Fig. 7. -/
noncomputable def logViralLoad (t₀ tp vp tf t : ℝ) : ℝ :=
  if t ≤ tp then 3 + (vp - 3) * (t - t₀) / (tp - t₀) else vp - (vp - 6) * (t - tp) / (tf - tp)

variable {t₀ tp vp tf t ℓ : ℝ}

theorem logViralLoad_of_le (ht : t ≤ tp) :
    logViralLoad t₀ tp vp tf t = 3 + (vp - 3) * (t - t₀) / (tp - t₀) :=
  ite_eq_left ht

theorem logViralLoad_of_lt (ht : tp < t) :
    logViralLoad t₀ tp vp tf t = vp - (vp - 6) * (t - tp) / (tf - tp) :=
  ite_eq_right ht.not_ge

-- Both pieces take the value `vp` at the peak, so the falling piece also holds at `t = tp`.
theorem logViralLoad_of_ge (h₀ : t₀ < tp) (ht : tp ≤ t) :
    logViralLoad t₀ tp vp tf t = vp - (vp - 6) * (t - tp) / (tf - tp) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [logViralLoad_of_le le_rfl, mul_div_assoc, div_self (sub_ne_zero.2 h₀.ne')]
    ring
  · exact logViralLoad_of_lt ht

theorem logViralLoad_at_t₀ (h₀ : t₀ ≤ tp) : logViralLoad t₀ tp vp tf t₀ = 3 := by
  rw [logViralLoad_of_le h₀, sub_self, mul_zero, zero_div, add_zero]

theorem logViralLoad_at_tp (h₀ : t₀ < tp) : logViralLoad t₀ tp vp tf tp = vp := by
  rw [logViralLoad_of_ge h₀ le_rfl, sub_self, mul_zero, zero_div, sub_zero]

theorem logViralLoad_at_tf (hf : tp < tf) : logViralLoad t₀ tp vp tf tf = 6 := by
  rw [logViralLoad_of_lt hf, mul_div_assoc, div_self (sub_ne_zero.2 hf.ne')]
  ring

theorem continuous_logViralLoad (h₀ : t₀ < tp) : Continuous (logViralLoad t₀ tp vp tf) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro t ht
  rw [show t = tp from ht, mul_div_assoc, div_self (sub_ne_zero.2 h₀.ne')]
  ring

-- On the rising piece, `v t - ℓ` is a positive multiple of `t - aℓ`.
private theorem rise_sub (h₀ : t₀ < tp) (hvp : 3 < vp) (t ℓ : ℝ) :
    3 + (vp - 3) * (t - t₀) / (tp - t₀) - ℓ =
      (vp - 3) / (tp - t₀) * (t - (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3))) := by
  have h1 : tp - t₀ ≠ 0 := sub_ne_zero.2 h₀.ne'
  have h2 : vp - 3 ≠ 0 := sub_ne_zero.2 hvp.ne'
  field_simp
  ring

-- On the falling piece, `v t - ℓ` is a positive multiple of `bℓ - t`.
private theorem fall_sub (hf : tp < tf) (hvp : 6 < vp) (t ℓ : ℝ) :
    vp - (vp - 6) * (t - tp) / (tf - tp) - ℓ =
      (vp - 6) / (tf - tp) * (tp + (vp - ℓ) * (tf - tp) / (vp - 6) - t) := by
  have h1 : tf - tp ≠ 0 := sub_ne_zero.2 hf.ne'
  have h2 : vp - 6 ≠ 0 := sub_ne_zero.2 hvp.ne'
  field_simp
  ring

theorem strictMonoOn_logViralLoad (h₀ : t₀ < tp) (hvp : 3 < vp) :
    StrictMonoOn (logViralLoad t₀ tp vp tf) (Iic tp) := by
  intro s hs t ht hst
  rw [logViralLoad_of_le hs, logViralLoad_of_le ht, ← sub_pos]
  have : 3 + (vp - 3) * (t - t₀) / (tp - t₀) - (3 + (vp - 3) * (s - t₀) / (tp - t₀)) =
      (vp - 3) / (tp - t₀) * (t - s) := by
    field_simp [sub_ne_zero.2 h₀.ne']
    ring
  rw [this]
  exact mul_pos (div_pos (by linarith) (by linarith)) (by linarith)

theorem strictAntiOn_logViralLoad (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) :
    StrictAntiOn (logViralLoad t₀ tp vp tf) (Ici tp) := by
  intro s hs t ht hst
  rw [logViralLoad_of_ge h₀ hs, logViralLoad_of_ge h₀ ht, ← sub_pos]
  have : vp - (vp - 6) * (s - tp) / (tf - tp) - (vp - (vp - 6) * (t - tp) / (tf - tp)) =
      (vp - 6) / (tf - tp) * (t - s) := by
    field_simp [sub_ne_zero.2 hf.ne']
    ring
  rw [this]
  exact mul_pos (div_pos (by linarith) (by linarith)) (by linarith)

theorem logViralLoad_lt_three_of_lt (h₀ : t₀ < tp) (hvp : 3 < vp) (ht : t < t₀) :
    logViralLoad t₀ tp vp tf t < 3 := by
  rw [logViralLoad_of_le (ht.le.trans h₀.le), ← sub_neg, rise_sub h₀ hvp, sub_self, zero_mul,
    zero_div, add_zero]
  exact mul_neg_of_pos_of_neg (div_pos (by linarith) (by linarith)) (by linarith)

theorem logViralLoad_lt_three_of_gt (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp)
    (ht : tp + (vp - 3) * (tf - tp) / (vp - 6) < t) : logViralLoad t₀ tp vp tf t < 3 := by
  have hr : 0 ≤ (vp - 3) * (tf - tp) / (vp - 6) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [logViralLoad_of_ge h₀ (by linarith), ← sub_neg, fall_sub hf hvp]
  exact mul_neg_of_pos_of_neg (div_pos (by linarith) (by linarith)) (by linarith)

-- The endpoints of the windows: `t₀ ≤ aℓ < tp < bℓ` for `3 ≤ ℓ < vp`.
private theorem window_bounds (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) (hℓ : 3 ≤ ℓ)
    (hℓvp : ℓ < vp) :
    t₀ ≤ t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3) ∧ t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3) < tp ∧
      tp < tp + (vp - ℓ) * (tf - tp) / (vp - 6) := by
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (by linarith))
    (by linarith)), ?_, lt_add_of_pos_right _ (div_pos (mul_pos (by linarith) (by linarith))
    (by linarith))⟩
  have : tp - (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)) = (vp - ℓ) * (tp - t₀) / (vp - 3) := by
    field_simp [sub_ne_zero.2 (show vp ≠ 3 by linarith)]
    ring
  have h : 0 < (vp - ℓ) * (tp - t₀) / (vp - 3) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

theorem setOf_le_logViralLoad (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) (hℓ : 3 ≤ ℓ)
    (hℓvp : ℓ < vp) :
    {t | ℓ ≤ logViralLoad t₀ tp vp tf t} =
      Icc (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)) (tp + (vp - ℓ) * (tf - tp) / (vp - 6)) := by
  obtain ⟨-, ha, hb⟩ := window_bounds h₀ hf hvp hℓ hℓvp
  have k₁ : 0 < (vp - 3) / (tp - t₀) := div_pos (by linarith) (by linarith)
  have k₂ : 0 < (vp - 6) / (tf - tp) := div_pos (by linarith) (by linarith)
  ext t
  simp only [mem_ofPred_eq, mem_Icc]
  rcases le_total t tp with ht | ht
  · rw [logViralLoad_of_le ht, ← sub_nonneg, rise_sub h₀ (by linarith),
      mul_nonneg_iff_of_pos_left k₁, sub_nonneg]
    exact ⟨fun h => ⟨h, ht.trans hb.le⟩, fun h => h.1⟩
  · rw [logViralLoad_of_ge h₀ ht, ← sub_nonneg, fall_sub hf hvp, mul_nonneg_iff_of_pos_left k₂,
      sub_nonneg]
    exact ⟨fun h => ⟨ha.le.trans ht, h⟩, fun h => h.2⟩

theorem setOf_lt_logViralLoad (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) (hℓ : 3 ≤ ℓ)
    (hℓvp : ℓ < vp) :
    {t | ℓ < logViralLoad t₀ tp vp tf t} =
      Ioo (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)) (tp + (vp - ℓ) * (tf - tp) / (vp - 6)) := by
  obtain ⟨-, ha, hb⟩ := window_bounds h₀ hf hvp hℓ hℓvp
  have k₁ : 0 < (vp - 3) / (tp - t₀) := div_pos (by linarith) (by linarith)
  have k₂ : 0 < (vp - 6) / (tf - tp) := div_pos (by linarith) (by linarith)
  ext t
  simp only [mem_ofPred_eq, mem_Ioo]
  rcases le_total t tp with ht | ht
  · rw [logViralLoad_of_le ht, ← sub_pos, rise_sub h₀ (by linarith), mul_pos_iff_of_pos_left k₁,
      sub_pos]
    exact ⟨fun h => ⟨h, ht.trans_lt hb⟩, fun h => h.1⟩
  · rw [logViralLoad_of_ge h₀ ht, ← sub_pos, fall_sub hf hvp, mul_pos_iff_of_pos_left k₂,
      sub_pos]
    exact ⟨fun h => ⟨ha.trans_le ht, h⟩, fun h => h.2⟩

/-- **Detectable window of the hinge model of log viral load.** Let `v = logViralLoad t₀ tp vp tf`
be the hinge model of log viral load through the control points `(t₀, 3)`, `(tp, vp)` and
`(tf, 6)`, with `t₀ < tp < tf` and `vp > 6`, and let `3 ≤ ℓ < vp`. For a test with limit of
detection `10 ^ ℓ`, the detectable window `{t ≥ t₀ | v t ≥ ℓ}` is the closed interval
`[aℓ, bℓ]`, where

* `aℓ = t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)` and
* `bℓ = tp + (vp - ℓ) * (tf - tp) / (vp - 6)`,

and the set `{t ≥ t₀ | v t > ℓ}` of the times at which the viral load exceeds the limit of
detection, the source's rule for a positive test, is the open interval `(aℓ, bℓ)`.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral loads”
and “Testing, isolation, and sample-to-answer turnaround times”. -/
theorem detectable_window (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) (hℓ : 3 ≤ ℓ)
    (hℓvp : ℓ < vp) :
    {t | t₀ ≤ t ∧ ℓ ≤ logViralLoad t₀ tp vp tf t} =
        Icc (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)) (tp + (vp - ℓ) * (tf - tp) / (vp - 6)) ∧
      {t | t₀ ≤ t ∧ ℓ < logViralLoad t₀ tp vp tf t} =
        Ioo (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)) (tp + (vp - ℓ) * (tf - tp) / (vp - 6)) := by
  obtain ⟨ht₀, -, -⟩ := window_bounds h₀ hf hvp hℓ hℓvp
  refine ⟨?_, ?_⟩
  · rw [← setOf_le_logViralLoad h₀ hf hvp hℓ hℓvp]
    ext t
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h' : t ∈ {t | ℓ ≤ logViralLoad t₀ tp vp tf t} := h
    rw [setOf_le_logViralLoad h₀ hf hvp hℓ hℓvp] at h'
    exact ht₀.trans h'.1
  · rw [← setOf_lt_logViralLoad h₀ hf hvp hℓ hℓvp]
    ext t
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h' : t ∈ {t | ℓ < logViralLoad t₀ tp vp tf t} := h
    rw [setOf_lt_logViralLoad h₀ hf hvp hℓ hℓvp] at h'
    exact ht₀.trans h'.1.le

theorem setOf_six_lt_logViralLoad (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) :
    {t | 6 < logViralLoad t₀ tp vp tf t} = Ioo (t₀ + 3 * (tp - t₀) / (vp - 3)) tf := by
  rw [setOf_lt_logViralLoad h₀ hf hvp (by norm_num) hvp, mul_div_cancel_left₀ _
    (sub_ne_zero.2 hvp.ne'), add_sub_cancel]
  norm_num

private theorem Ioo_subset_Icc_iff_of_lt {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ < b₁) :
    Ioo a₁ b₁ ⊆ Icc a₂ b₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ := by
  rw [← isClosed_Icc.closure_subset_iff, closure_Ioo h.ne, Icc_subset_Icc_iff h.le]

/-- **Infectious window of the hinge model of log viral load, and its detection.** Let
`v = logViralLoad t₀ tp vp tf` be the hinge model of log viral load through the control points
`(t₀, 3)`, `(tp, vp)` and `(tf, 6)`, with `t₀ < tp < tf` and `vp > 6`, and let `3 ≤ ℓ < vp`. A
person is infectious while `v t > 6`, and the infectious window `{t | v t > 6}` is the open
interval `(a₆, tf)`, where `a₆ = t₀ + 3 * (tp - t₀) / (vp - 3)`. It is contained in the
detectable window `{t ≥ t₀ | v t ≥ ℓ}` of a test with limit of detection `10 ^ ℓ`, which is the
interval `[aℓ, bℓ]` with `aℓ = t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)` and
`bℓ = tp + (vp - ℓ) * (tf - tp) / (vp - 6)` (`detectable_window`), if and only if `ℓ ≤ 6`, and it
is contained in the set `{t ≥ t₀ | v t > ℓ} = (aℓ, bℓ)` of the times at which the viral load
exceeds the limit of detection if and only if `ℓ ≤ 6` as well. Moreover
`a₆ - aℓ = (6 - ℓ) * (tp - t₀) / (vp - 3)`: a test with limit of detection at most `10⁶` detects
the infection at every infectious time, and its window opens that many days before infectiousness
begins.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral
loads”, “Infectiousness” and “Testing, isolation, and sample-to-answer turnaround times”. -/
theorem infectious_window (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) (hℓ : 3 ≤ ℓ)
    (hℓvp : ℓ < vp) :
    {t | 6 < logViralLoad t₀ tp vp tf t} = Ioo (t₀ + 3 * (tp - t₀) / (vp - 3)) tf ∧
      ({t | 6 < logViralLoad t₀ tp vp tf t} ⊆ {t | t₀ ≤ t ∧ ℓ ≤ logViralLoad t₀ tp vp tf t} ↔
        ℓ ≤ 6) ∧
      ({t | 6 < logViralLoad t₀ tp vp tf t} ⊆ {t | t₀ ≤ t ∧ ℓ < logViralLoad t₀ tp vp tf t} ↔
        ℓ ≤ 6) ∧
      t₀ + 3 * (tp - t₀) / (vp - 3) - (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)) =
        (6 - ℓ) * (tp - t₀) / (vp - 3) := by
  have hinf := setOf_six_lt_logViralLoad h₀ hf hvp
  obtain ⟨hclosed, hopen⟩ := detectable_window h₀ hf hvp hℓ hℓvp
  obtain ⟨-, ha₆, -⟩ := window_bounds h₀ hf hvp (ℓ := 6) (by norm_num) hvp
  have hlt : t₀ + 3 * (tp - t₀) / (vp - 3) < tf := by
    norm_num at ha₆
    exact ha₆.trans hf
  have c₁ : 0 < (tp - t₀) / (vp - 3) := div_pos (by linarith) (by linarith)
  have c₂ : 0 < (tf - tp) / (vp - 6) := div_pos (by linarith) (by linarith)
  have ea : t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3) - (t₀ + 3 * (tp - t₀) / (vp - 3)) =
      (ℓ - 6) * ((tp - t₀) / (vp - 3)) := by ring
  have eb : tp + (vp - ℓ) * (tf - tp) / (vp - 6) - tf = (6 - ℓ) * ((tf - tp) / (vp - 6)) := by
    field_simp [sub_ne_zero.2 hvp.ne']
    ring
  -- Both endpoint conditions amount to `ℓ ≤ 6`.
  have key : (t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3) ≤ t₀ + 3 * (tp - t₀) / (vp - 3) ∧
      tf ≤ tp + (vp - ℓ) * (tf - tp) / (vp - 6)) ↔ ℓ ≤ 6 := by
    constructor
    · rintro ⟨h, -⟩
      by_contra hℓ6
      have : 0 < (ℓ - 6) * ((tp - t₀) / (vp - 3)) := mul_pos (by linarith) c₁
      linarith
    · intro hℓ6
      have h1 : 0 ≤ (6 - ℓ) * ((tp - t₀) / (vp - 3)) := mul_nonneg (by linarith) c₁.le
      have h2 : 0 ≤ (6 - ℓ) * ((tf - tp) / (vp - 6)) := mul_nonneg (by linarith) c₂.le
      constructor <;> linarith
  refine ⟨hinf, ?_, ?_, by ring⟩
  · rw [hinf, hclosed, Ioo_subset_Icc_iff_of_lt hlt, key]
  · rw [hinf, hopen, Ioo_subset_Ioo_iff hlt, key]

/-- **Total log-proportional infectiousness of the hinge model.** Let
`v = logViralLoad t₀ tp vp tf` be the hinge model of log viral load through the control points
`(t₀, 3)`, `(tp, vp)` and `(tf, 6)`, with `t₀ < tp < tf` and `vp > 6`. The log-proportional
infectiousness `t ↦ (v t - 6)₊ = max (v t - 6) 0` is integrable over `ℝ`, and its integral is the
area of a triangle of height `vp - 6` over the infectious window `(a₆, tf)`,
`a₆ = t₀ + 3 * (tp - t₀) / (vp - 3)`:

`∫ (v t - 6)₊ dt = (vp - 6) / 2 * ((vp - 6) * (tp - t₀) / (vp - 3) + (tf - tp))`.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral loads”
and “Infectiousness”. -/
theorem integral_infectiousness (h₀ : t₀ < tp) (hf : tp < tf) (hvp : 6 < vp) :
    Integrable (fun t => max (logViralLoad t₀ tp vp tf t - 6) 0) ∧
      ∫ t, max (logViralLoad t₀ tp vp tf t - 6) 0 =
        (vp - 6) / 2 * ((vp - 6) * (tp - t₀) / (vp - 3) + (tf - tp)) := by
  set a₆ := t₀ + 3 * (tp - t₀) / (vp - 3) with ha₆_def
  have hwin : {t | 6 < logViralLoad t₀ tp vp tf t} = Ioo a₆ tf :=
    setOf_six_lt_logViralLoad h₀ hf hvp
  have h6 : t₀ + (6 - 3) * (tp - t₀) / (vp - 3) = a₆ := by norm_num [ha₆_def]
  obtain ⟨-, ha₆, -⟩ := window_bounds h₀ hf hvp (ℓ := 6) (by norm_num) hvp
  rw [h6] at ha₆
  have hzero : ∀ t, t ∉ Ioo a₆ tf → max (logViralLoad t₀ tp vp tf t - 6) 0 = 0 := by
    intro t ht
    rw [← hwin] at ht
    simp only [mem_ofPred_eq, not_lt] at ht
    exact max_eq_right (by linarith)
  have hcont : Continuous fun t => max (logViralLoad t₀ tp vp tf t - 6) 0 :=
    ((continuous_logViralLoad h₀).sub continuous_const).max continuous_const
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc
    fun t ht => hzero t fun h => ht (Ioo_subset_Icc_self h)), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a₆ tf)
      fun t ht => hzero t fun h => ht (Ioo_subset_Ioc_self h),
    ← intervalIntegral.integral_of_le (ha₆.trans hf).le,
    ← intervalIntegral.integral_add_adjacent_intervals (b := tp) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  -- On `[a₆, tp]` the integrand is `(vp - 3) / (tp - t₀) * (t - a₆)`, on `[tp, tf]` it is
  -- `(vp - 6) / (tf - tp) * (tf - t)`.
  have e₁ : ∫ t in a₆..tp, max (logViralLoad t₀ tp vp tf t - 6) 0 =
      ∫ t in a₆..tp, (vp - 3) / (tp - t₀) * (t - a₆) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha₆.le] at ht
    have e : logViralLoad t₀ tp vp tf t - 6 = (vp - 3) / (tp - t₀) * (t - a₆) := by
      rw [logViralLoad_of_le ht.2, rise_sub h₀ (by linarith), h6]
    rw [e]
    exact max_eq_left (mul_nonneg (div_pos (by linarith) (by linarith)).le (by linarith [ht.1]))
  have e₂ : ∫ t in tp..tf, max (logViralLoad t₀ tp vp tf t - 6) 0 =
      ∫ t in tp..tf, (vp - 6) / (tf - tp) * (tf - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hf.le] at ht
    have e : logViralLoad t₀ tp vp tf t - 6 = (vp - 6) / (tf - tp) * (tf - t) := by
      rw [logViralLoad_of_ge h₀ ht.1, fall_sub hf hvp,
        mul_div_cancel_left₀ _ (sub_ne_zero.2 hvp.ne')]
      ring
    rw [e]
    exact max_eq_left (mul_nonneg (div_pos (by linarith) (by linarith)).le (by linarith [ht.2]))
  rw [e₁, e₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, ha₆_def]
  have h1 : tp - t₀ ≠ 0 := sub_ne_zero.2 h₀.ne'
  have h2 : vp - 3 ≠ 0 := sub_ne_zero.2 (show vp ≠ 3 by linarith)
  have h3 : tf - tp ≠ 0 := sub_ne_zero.2 hf.ne'
  field_simp
  ring

end Domains.Biology.Epidemiology.HingeViralLoad
