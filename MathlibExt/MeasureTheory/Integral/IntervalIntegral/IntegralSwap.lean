/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Swapping an interval integral with the integral against a finite measure

For a finite measure `ρ` on `ℝ` carried by a compact set and a jointly continuous `g`, the
integral against `ρ` of `u ↦ ∫ τ in s..t, g u τ` equals the interval integral of
`τ ↦ ∫ g u τ dρ(u)`.

## Main results

* `MeasureTheory.integral_intervalIntegral_swap_of_continuous`: the statement above.

## Implementation notes

`g` is bounded on the product of the compact carrier and `[s, t]`, which carries
`ρ × volume` restricted to `(s, t]` up to a null set, so Fubini's theorem
(`MeasureTheory.integral_integral_swap`) applies.
-/

@[expose] public section

open Set

namespace MeasureTheory

private theorem integral_intervalIntegral_swap_of_le {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {s t : ℝ} (hst : s ≤ t) :
    ∫ u, (∫ τ in s..t, g u τ) ∂ρ = ∫ τ in s..t, ∫ u, g u τ ∂ρ := by
  simp only [intervalIntegral.integral_of_le hst]
  apply integral_integral_swap
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc : IsCompact (K ×ˢ Icc s t)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  have hnull : (ρ.prod (volume.restrict (Ioc s t))) (K ×ˢ Icc s t)ᶜ = 0 := by
    have hsub : (K ×ˢ Icc s t)ᶜ ⊆ Kᶜ ×ˢ univ ∪ univ ×ˢ (Icc s t)ᶜ := by
      intro q hq
      by_cases h1 : q.1 ∈ K
      · exact Or.inr ⟨mem_univ _, fun h2 => hq ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, mem_univ _⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hρ, zero_mul]
    · rw [Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc]
      have : (Icc s t)ᶜ ∩ Ioc s t = ∅ := by
        ext τ
        simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioc, mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, h2, h3⟩
        exact h1 ⟨h2.le, h3⟩
      rw [this, measure_empty, mul_zero]
  filter_upwards [mem_ae_iff.2 hnull] with q hq
  simpa [Real.norm_eq_abs] using hC q hq

/-- **Swapping an interval integral with the integral against a finite measure.** Let `ρ` be a
finite measure on `ℝ` with `ρ Kᶜ = 0` for a compact set `K`, and let `g : ℝ → ℝ → ℝ` be jointly
continuous. Then for all `s t : ℝ`,
`∫ (∫ τ in s..t, g u τ) dρ(u) = ∫ τ in s..t, (∫ g u τ dρ(u))`.

Source: standard (Fubini's theorem for a bounded continuous integrand; W. Rudin, Real and
Complex Analysis, 3rd ed., Theorem 8.8). -/
theorem integral_intervalIntegral_swap_of_continuous {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (s t : ℝ) :
    ∫ u, (∫ τ in s..t, g u τ) ∂ρ = ∫ τ in s..t, ∫ u, g u τ ∂ρ := by
  rcases le_total s t with hst | hts
  · exact integral_intervalIntegral_swap_of_le hK hρ hg hst
  · simp only [intervalIntegral.integral_symm t s]
    rw [integral_neg, integral_intervalIntegral_swap_of_le hK hρ hg hts]

end MeasureTheory
