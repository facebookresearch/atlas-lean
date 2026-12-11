/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Testing against integrable functions need not detect global convergence in measure

The counting measure of every tail of the natural numbers is infinite, although the integral
of any integrable function on that tail tends to zero. For nonnegative sequences the same
integral tests do control convergence in measure on sets of finite measure.
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory

/-- **Vanishing against every integrable test does not imply convergence in measure.**
On the natural numbers with counting measure there is a sequence of measurable real functions
$f_n$ such that for every integrable real $g$, all products $f_n g$ are integrable and their
integrals tend to zero, yet $f_n$ does not converge to zero in measure.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, §10.2, Exercise 10.8, p. 88, https://bass.math.uconn.edu/. The hint on p. 433 answers
negatively with alternating signs on dyadic intervals. The counting-measure witness here is a
different construction. -/
theorem exists_vanishing_integral_tests_not_tendstoInMeasure :
    ∃ f : ℕ → ℕ → ℝ, (∀ n, Measurable (f n)) ∧
      (∀ g : ℕ → ℝ, Integrable g Measure.count →
        (∀ n, Integrable (fun k ↦ f n k * g k) Measure.count) ∧
        Tendsto (fun n ↦ ∫ k, f n k * g k ∂Measure.count) atTop (𝓝 0)) ∧
      ¬TendstoInMeasure Measure.count f atTop 0 := by
  let f (n : ℕ) := (Ici n).indicator (fun _ ↦ (1 : ℝ))
  refine ⟨f, fun _ ↦ Measurable.of_discrete, ?_, ?_⟩
  · intro g hg
    have he (n : ℕ) (k : ℕ) : f n k * g k = (Ici n).indicator g k := by
      by_cases hk : k ∈ Ici n <;> simp [f, hk]
    simp_rw [he]
    refine ⟨fun n ↦ hg.indicator measurableSet_Ici, ?_⟩
    simp_rw [integral_indicator measurableSet_Ici]
    have hempty : (⋂ n : ℕ, Ici n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      exact (Nat.not_succ_le_self k) (mem_iInter.mp hk (k + 1))
    simpa [hempty] using tendsto_setIntegral_of_antitone (μ := Measure.count)
      (f := g) (s := fun n : ℕ ↦ Ici n) (fun _ ↦ measurableSet_Ici)
      (fun _ _ h ↦ Ici_subset_Ici.mpr h) ⟨0, hg.integrableOn⟩
  · intro h
    have ht := tendstoInMeasure_iff_dist.mp h 1 zero_lt_one
    have he (n : ℕ) : {k | 1 ≤ dist (f n k) (0 : ℝ)} = Ici n := by
      ext k
      by_cases hk : k ∈ Ici n <;> simp [f, hk]
    have hm (n : ℕ) : Measure.count (Ici n) = ∞ := Measure.count_apply_infinite (Ici_infinite n)
    simp only [Pi.zero_apply, he, hm] at ht
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- **Nonnegative functions with vanishing integral tests converge locally in measure.**
Let $f_n$ be almost everywhere nonnegative on a measure space. Suppose that for each integrable
real test $g$ the products $f_n g$ are integrable and their integrals tend to zero. On every
measurable set of finite measure, $f_n$ converges to zero in the restricted measure. No
finiteness of the whole space is required.

Source: derived here. The question about convergence in the whole measure space is posed as
an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §10.2,
Exercise 10.8, p. 88, https://bass.math.uconn.edu/. -/
theorem tendstoInMeasure_restrict_of_nonneg_integral_tests {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (h : ∀ g : X → ℝ, Integrable g μ → (∀ n, Integrable (fun x ↦ f n x * g x) μ) ∧
      Tendsto (fun n ↦ ∫ x, f n x * g x ∂μ) atTop (𝓝 0))
    {s : Set X} (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
    TendstoInMeasure (μ.restrict s) f atTop 0 := by
  let g := s.indicator (fun _ ↦ (1 : ℝ))
  have hg : Integrable g μ := (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  obtain ⟨hi, ht⟩ := h g hg
  have he (n : ℕ) (x : X) : f n x * g x = s.indicator (f n) x := by
    by_cases hx : x ∈ s <;> simp [g, hx]
  simp_rw [he] at hi ht
  simp_rw [integral_indicator hs] at ht
  have h1 (n : ℕ) := (integrable_indicator_iff hs).mp (hi n)
  have hnorm (n : ℕ) : eLpNorm (f n) 1 (μ.restrict s) = ENNReal.ofReal (∫ x in s, f n x ∂μ) := by
    have hpos := ae_restrict_of_ae (μ := μ) (s := s) (hn n)
    rw [eLpNorm_one_eq_lintegral_eNorm (h1 n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (h1 n) hpos]
    exact lintegral_congr_ae (hpos.mono fun x hx ↦ Real.eNorm_of_nonneg hx)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  simpa only [sub_zero, hnorm, Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)

end MeasureTheory
