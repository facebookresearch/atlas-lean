/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage

/-!
# Filter-projection limit of the spike-triggered average

The filter projection converges to the nonzero response-normalized gain and preserves its sign.

Sources: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/

namespace DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset Function
open WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted

example {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → (Fin n → ℝ) × ℝ)
    (hmeas : ∀ i, Measurable (Z i)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hell : IsElliptical (P.map fun ω => (Z 0 ω).1))
    (hsq : ∀ i j, Integrable (fun ω => (Z 0 ω).1 i * (Z 0 ω).1 j) P)
    (hy : ∀ ω, 0 ≤ (Z 0 ω).2) (hyint : Integrable (fun ω => (Z 0 ω).2) P)
    (hyx : Integrable (fun ω => (Z 0 ω).2 * ‖(Z 0 ω).1‖) P)
    (k : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s)
    (hgint : Integrable (fun ω => g (k ⬝ᵥ (Z 0 ω).1)) P)
    (hgs : Integrable (fun ω => g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1)) P)
    (hLN : ∀ φ : (Fin n → ℝ) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      ∫ ω, (Z 0 ω).2 * φ (Z 0 ω).1 ∂P = ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * φ (Z 0 ω).1 ∂P)
    (hgpos : 0 < ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) ∂P)
    (hkSk : 0 < k ⬝ᵥ covMatrix (P.map fun ω => (Z 0 ω).1) *ᵥ k)
    (hgain : ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1) ∂P ≠ 0) :
    let gain := ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1) ∂P
    let mean := ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) ∂P
    ∀ᵐ ω ∂P, Tendsto (fun N => k ⬝ᵥ spikeTriggeredAverage Z N ω) atTop
      (𝓝 (gain / mean)) ∧ gain / mean ≠ 0 ∧
      (0 < gain / mean ↔ 0 < gain) ∧ (gain / mean < 0 ↔ gain < 0) := by
  dsimp only
  have h := tendsto_spikeTriggeredAverage P Z hmeas hindep hident hell hsq hy hyint hyx
    k g hg hg0 hgint hgs hLN hgpos hkSk hgain
  have hcancel (a b c : ℝ) (hc : c ≠ 0) : (a / (b * c)) * c = a / b := by
    rw [div_eq_mul_inv, _root_.mul_inv_rev, div_eq_mul_inv, mul_comm c⁻¹ b⁻¹,
      mul_assoc, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  filter_upwards [h] with ω hω
  refine ⟨?_, div_ne_zero hgain hgpos.ne', ?_, ?_⟩
  · have hp := ((continuous_const.dotProduct continuous_id :
        Continuous (fun x : Fin n → ℝ => k ⬝ᵥ x)).tendsto _).comp hω
    simpa only [Function.comp_def, dotProduct_smul, smul_eq_mul,
      hcancel _ _ _ hkSk.ne'] using hp
  · exact div_pos_iff_of_pos_right hgpos
  · rw [div_lt_iff₀ hgpos, zero_mul]

end DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage
