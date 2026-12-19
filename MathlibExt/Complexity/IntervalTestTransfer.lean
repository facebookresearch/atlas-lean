/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Function MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private lemma left {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iio x)=leftLim (cdf μ : ℝ → ℝ) x := by
  have non : 0≤leftLim (cdf μ : ℝ → ℝ) x :=
    ge_of_tendsto ((cdf μ).mono.tendsto_leftLim x) (Eventually.of_forall (cdf_nonneg μ))
  rw [measureReal_def]; conv_lhs => rw [← measure_cdf μ]
  rw [StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot μ),
    sub_zero, ENNReal.toReal_ofReal non]

/-- **Uniform CDF error controls interval tests even when both laws have atoms.**
Suppose two real probability laws differ by at most $e$ on every closed lower ray.
Strict lower rays and either kind of upper ray also have error at most $e$. Every bounded
interval with ordered endpoints has error at most $2e$, for all four choices of whether
to include the two endpoints. This includes singleton tests; no density or continuity
assumption is imposed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.16(a–b), p. 136, which asks for strict-cutoff and interval
bounds in the Berry–Esseen setting. The distribution-free transfer below allows atoms in both
input laws and proves the bounds for all four endpoint conventions. -/
theorem interval_test_transfer (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : ℝ) (h : ∀ x, |μ.real (Iic x) - ν.real (Iic x)| ≤ e) :
    let err := fun B : Set ℝ => |μ.real B - ν.real B|
    (∀ x, err (Iio x) ≤ e ∧ err (Ici x) ≤ e ∧ err (Ioi x) ≤ e) ∧
      ∀ a b : ℝ, a ≤ b → err (Icc a b) ≤ 2*e ∧ err (Ico a b) ≤ 2*e ∧
        err (Ioc a b) ≤ 2*e ∧ err (Ioo a b) ≤ 2*e := by
  intro err
  have lt x : err (Iio x)≤e := by
    dsimp only [err]; rw [left,left]; apply le_of_tendsto
      (((cdf μ).mono.tendsto_leftLim x).sub ((cdf ν).mono.tendsto_leftLim x)).abs
    exact Eventually.of_forall fun t => by simpa only [cdf_eq_real] using h t
  have compl {s : Set ℝ} (meas : MeasurableSet s) : err sᶜ=err s := by
    simp only [err,measureReal_compl meas,probReal_univ]
    rw [show (1-μ.real s)-(1-ν.real s)= -(μ.real s-ν.real s) by ring,abs_neg]
  refine ⟨fun x => ⟨lt x,by simpa only [← compl_Iio,compl measurableSet_Iio] using lt x,
    by simpa only [← compl_Iic,compl measurableSet_Iic] using h x⟩,?_⟩
  have diff {s t : Set ℝ} (sub : s⊆t) (meas : MeasurableSet s) (hs : err s≤e) (ht : err t≤e) :
      err (t \ s)≤2*e := by
    dsimp only [err] at *; rw [measureReal_sdiff sub meas,measureReal_sdiff sub meas]
    rw [show (μ.real t-μ.real s)-(ν.real t-ν.real s)=
      (μ.real t-ν.real t)-(μ.real s-ν.real s) by ring]
    linarith [abs_sub (μ.real t-ν.real t) (μ.real s-ν.real s)]
  intro a b le
  have ne : 0≤e := (abs_nonneg _).trans (h a)
  refine ⟨?_,?_,?_,?_⟩
  · convert diff (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr le)) measurableSet_Iio
      (lt a) (h b) using 2
    ext x; simp
  · convert diff (Iio_subset_Iio le) measurableSet_Iio (lt a) (lt b) using 2
    ext x; simp
  · convert diff (Iic_subset_Iic.mpr le) measurableSet_Iic (h a) (h b) using 2
    ext x; simp
  · rcases le.eq_or_lt with rfl|u
    · simp [err,ne]
    · convert diff (Iic_subset_Iio.mpr u) measurableSet_Iic (h a) (lt b) using 2
      ext x; simp

end MathlibExt.Complexity
