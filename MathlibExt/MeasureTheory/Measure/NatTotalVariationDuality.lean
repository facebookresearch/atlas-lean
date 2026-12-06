/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total-variation duality on the naturals

The full total-variation norm of the difference of two probability measures on `ℕ` is the
supremum of the absolute differences of their integrals against real functions bounded by one.
A test function taking the values `-1` and `1` on the two sides of a Hahn decomposition attains it.
-/

open MeasureTheory Set

private theorem integrable_of_abs_le_one (μ : Measure ℕ) [IsFiniteMeasure μ]
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
    (ae_of_all μ fun n => by simpa only [Real.norm_eq_abs] using hf n)

private theorem abs_integral_sub_le_of_le {μ ν : Measure ℕ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≤ ν) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |(∫ x, f x ∂ν) - ∫ x, f x ∂μ| ≤ ν.real univ - μ.real univ := by
  let : IsFiniteMeasure (ν - μ) := isFiniteMeasure_of_le ν Measure.sub_le
  have hdiff : (∫ x, f x ∂ν) - ∫ x, f x ∂μ = ∫ x, f x ∂(ν - μ) := by
    have hadd := integral_add_measure (integrable_of_abs_le_one (ν - μ) hf)
      (integrable_of_abs_le_one μ hf)
    rw [Measure.sub_add_cancel_of_le hμν] at hadd
    exact sub_eq_iff_eq_add.mpr hadd
  have hmass : (ν - μ).real univ = ν.real univ - μ.real univ := by
    simp only [Measure.real, Measure.sub_apply MeasurableSet.univ hμν,
      ENNReal.toReal_sub_of_le (hμν univ) (measure_ne_top ν univ)]
  rw [hdiff, ← hmass, ← Real.norm_eq_abs]
  simpa only [one_mul] using
    (norm_integral_le_of_norm_le_const (μ := ν - μ) (f := f) (C := 1)
      (ae_of_all _ fun n => by simpa only [Real.norm_eq_abs] using hf n))

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

/-- **The two forms of the total-variation norm agree** (Arratia, Goldstein and Gordon 1989,
p.11): for probability measures `μ`, `ν` on `ℕ`, the supremum of `|∫ h dμ - ∫ h dν|` over
`h : ℕ → ℝ` with `|h(w)| ≤ 1` for every `w` equals `tvDist μ ν`, which for probability measures
is `2 sup_A |μ(A) - ν(A)|` (`MeasurePinsker.tvDist_eq_two_mul_totalVariationDist`).

Source: Arratia, Goldstein and Gordon (1989), p.11. -/
public theorem sSup_integral_eq_tvDist (μ ν : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    sSup ((fun h : ℕ → ℝ => |∫ w, h w ∂μ - ∫ w, h w ∂ν|) '' {h | ∀ w, |h w| ≤ 1}) =
      MeasureTheory.tvDist μ ν := by
  classical
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hupper : ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ MeasureTheory.tvDist μ ν := by
    intro f hf
    have hneg := abs_integral_sub_le_of_le hs.le_on hf
    have hpos := abs_integral_sub_le_of_le hs.ge_on_compl hf
    simp only [measureReal_restrict_apply_univ] at hneg hpos
    rw [hs.tvDist_eq, ← integral_add_compl hs.measurableSet (integrable_of_abs_le_one μ hf),
      ← integral_add_compl hs.measurableSet (integrable_of_abs_le_one ν hf)]
    calc
      _ = |((∫ x in s, f x ∂μ) - ∫ x in s, f x ∂ν) +
            ((∫ x in sᶜ, f x ∂μ) - ∫ x in sᶜ, f x ∂ν)| := by
              congr 1
              abel
      _ ≤ |(∫ x in s, f x ∂μ) - ∫ x in s, f x ∂ν| +
            |(∫ x in sᶜ, f x ∂μ) - ∫ x in sᶜ, f x ∂ν| := abs_add_le _ _
      _ ≤ _ := add_le_add ((abs_sub_comm _ _).trans_le hneg) hpos
  -- On the side where `ν` dominates take `-1`, and on the other side take `1`.
  let f : ℕ → ℝ := s.piecewise (fun _ => -1) (fun _ => 1)
  have hf : ∀ n, |f n| ≤ 1 := by
    intro n
    by_cases hn : n ∈ s <;> simp [f, hn]
  have hint (ρ : Measure ℕ) [IsFiniteMeasure ρ] :
      (∫ x, f x ∂ρ) = -ρ.real s + ρ.real sᶜ := by
    rw [integral_piecewise hs.measurableSet (integrable_const _) (integrable_const _)]
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_neg, mul_one]
  have hattain : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| = MeasureTheory.tvDist μ ν := by
    have hdiff : (∫ x, f x ∂μ) - ∫ x, f x ∂ν = MeasureTheory.tvDist μ ν := by
      rw [hint μ, hint ν, hs.tvDist_eq]
      ring
    rw [hdiff, abs_of_nonneg tvDist_nonneg]
  have hmem : MeasureTheory.tvDist μ ν ∈
      (fun h : ℕ → ℝ => |∫ w, h w ∂μ - ∫ w, h w ∂ν|) '' {h | ∀ w, |h w| ≤ 1} :=
    ⟨f, hf, hattain⟩
  have hub : MeasureTheory.tvDist μ ν ∈ upperBounds
      ((fun h : ℕ → ℝ => |∫ w, h w ∂μ - ∫ w, h w ∂ν|) '' {h | ∀ w, |h w| ≤ 1}) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hupper g hg
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
