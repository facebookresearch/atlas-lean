/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.MarkovChainFunctionCK
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Abel

/-!
# The discrete Dynkin martingale

Subtracting the accumulated one-step drift from a bounded observable of a Markov
chain gives a martingale. This finite-sum normalization starts at zero.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

namespace MathlibExt.Probability.MarkovChainDynkin

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
variable {μ : Measure Ω}
variable {X : ℕ → Ω → S} {ℱ : Filtration ℕ m} {κ : Kernel S S} [IsMarkovKernel κ]

namespace IsMarkovChain

/-- **Discrete Dynkin martingale for a bounded observable.** Let `X` be a Markov chain
with kernel `κ` relative to `ℱ`, and let `f` be a bounded measurable real observable.
Write `Kf(x) = ∫ y, f y ∂(κ x)`. Then the process
`Mₙ = f(Xₙ) - f(X₀) - ∑ k < n, (Kf(Xₖ) - f(Xₖ))` is a martingale for `ℱ`.

The process is adapted, and each `Mₙ` is integrable by measurability, boundedness
of `f` and `Kf`, and finiteness of the sum. Its increment `f(Xₙ₊₁) - Kf(Xₙ)` has conditional
mean zero by the one-step function form of Chapman–Kolmogorov. Apply the
martingale criterion for zero conditional increments.

Source: R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019,
§5.2, Theorem 5.2.3 (the one-step conditional expectation); the compensation
calculation is given above. -/
theorem martingale_dynkin (hX : IsMarkovChain X ℱ κ μ) {f : S → ℝ}
    (hf : StronglyMeasurable f) (hfb : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) :
    Martingale (fun n ω ↦ f (X n ω) - f (X 0 ω) -
      ∑ k ∈ Finset.range n, ((∫ y, f y ∂(κ (X k ω))) - f (X k ω))) ℱ μ := by
  -- Applying the transition identity to the full state space makes the constant one
  -- integrable, so the ambient measure is finite without a probability assumption.
  have : IsFiniteMeasure μ := by
    have hone : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ 0] =ᵐ[μ] fun _ ↦ 1 := by
      simpa only [Set.indicator_univ, Function.comp_def, measure_univ, ENNReal.toReal_one]
        using hX.markov_prop 0 Set.univ MeasurableSet.univ
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp (integrable_condExp.congr hone)
  let F : ℕ → Ω → ℝ := fun n ↦ f ∘ X n
  let G : ℕ → Ω → ℝ := fun n ω ↦ ∫ y, f y ∂(κ (X n ω))
  let M : ℕ → Ω → ℝ := fun n ω ↦ F n ω - F 0 ω - ∑ k ∈ Finset.range n, (G k ω - F k ω)
  change Martingale M ℱ μ
  have hF (n : ℕ) : StronglyMeasurable[ℱ n] (F n) := hf.comp_measurable (hX.adapted n)
  have hG (n : ℕ) : StronglyMeasurable[ℱ n] (G n) :=
    (hf.integral_kernel (κ := κ)).comp_measurable (hX.adapted n)
  obtain ⟨C, hC⟩ := hfb
  have hFi (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_bound ((hF n).mono (ℱ.le n)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ hC (X n ω))
  have hGi (n : ℕ) : Integrable (G n) μ :=
    Integrable.of_bound ((hG n).mono (ℱ.le n)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [G] using norm_integral_le_of_norm_le_const (μ := κ (X n ω))
          (Filter.Eventually.of_forall hC))
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    have h0 := (hF 0).mono (ℱ.mono (Nat.zero_le n))
    have hsum : StronglyMeasurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, (G k ω - F k ω)) := by
      simpa only [← Pi.sub_apply, ← Finset.sum_apply] using
        (Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦
          ((hG k).sub (hF k)).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hk))))
    exact ((hF n).sub h0).sub hsum
  · intro n
    exact ((hFi n).sub (hFi 0)).sub
      (integrable_finsetSum _ fun k _ ↦ (hGi k).sub (hFi k))
  · intro n
    -- The previous compensating terms cancel, leaving just the one-step prediction error.
    have hstep : M (n + 1) - M n = F (n + 1) - G n := by
      ext ω
      simp only [M, Pi.sub_apply, Finset.sum_range_succ]
      abel
    rw [hstep]
    have hnext : μ[F (n + 1) | ℱ n] =ᵐ[μ] G n := by
      by_cases hμ : μ = 0
      · simp [hμ, Filter.EventuallyEq]
      have : NeZero μ := ⟨hμ⟩
      -- Normalize only to use the one-step formula; nonzero finite scaling preserves
      -- conditional expectations by their defining set integrals.
      let c := (μ Set.univ)⁻¹
      let ν := c • μ
      have : IsProbabilityMeasure ν := isProbabilityMeasureSMul
      have hc₀ : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
      have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (NeZero.ne (μ Set.univ))
      have hae : ae ν = ae μ := Measure.ae_ennreal_smul_measure_eq hc₀ μ
      have hscale (j : ℕ) {g : Ω → ℝ} (hg : Integrable g μ) :
          ν[g | ℱ j] =ᵐ[μ] μ[g | ℱ j] := by
        rw [← hae]
        have hInt := (integrable_smul_measure (μ := μ) hc₀ hc_top).2 hg
        refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le j) hInt ?_ ?_
          stronglyMeasurable_condExp.aestronglyMeasurable).symm
        · intro s _ _
          exact ((integrable_smul_measure hc₀ hc_top).2 integrable_condExp).integrableOn
        · intro s hs _
          simp only [Measure.restrict_smul, integral_smul_measure,
            setIntegral_condExp (ℱ.le j) hg hs]
      have hν : IsMarkovChain X ℱ κ ν := by
        refine ⟨hX.adapted, ?_⟩
        intro j B hB
        have hI : Integrable ((B.indicator (fun _ ↦ (1 : ℝ))) ∘ X (j + 1)) μ := by
          change Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X (j + 1) ω)) μ
          simp_rw [← Set.indicator_comp_right]
          exact (integrable_const 1).indicator (hX.adapted.measurable hB)
        rw [hae]
        exact (hscale j hI).trans (hX.markov_prop j B hB)
      have h := MarkovChainFunctionCK.IsMarkovChain.condExp_one_step_eq_integral hν n hf ⟨C, hC⟩
      rw [hae] at h
      exact (hscale n (hFi (n + 1))).symm.trans h
    have hsub := condExp_sub (hFi (n + 1)) (hGi n) (ℱ n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hG n) (hGi n)] at hsub
    filter_upwards [hsub, hnext] with ω ha hb
    simpa only [Pi.sub_apply, hb, sub_self, Pi.zero_apply] using ha

end IsMarkovChain

end MathlibExt.Probability.MarkovChainDynkin
