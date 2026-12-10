/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LocalFalseDiscoveryRate

/-!
# Local false sign rate corollaries

## Main results

`DomainsTest.Biology.LocalFalseDiscoveryRate.mean_bounds` derives bounds for nonempty finite
selections under the scale-grid, standard-error, simplex, and posterior-probability hypotheses.
`DomainsTest.Biology.LocalFalseDiscoveryRate.two_effects_opposite_signs` tests a two-effect
selection whose strict posterior preferences require opposite declarations: it identifies the
attaining signs and proves that either constant declaration is strictly worse.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). The upper bound
and mean optimality are not stated there.
-/

public section

namespace DomainsTest.Biology.LocalFalseDiscoveryRate

open MeasureTheory WantedExt.Biology.LocalFalseDiscoveryRateWanted
open scoped NNReal ENNReal

/-- `DomainsTest.Biology.LocalFalseDiscoveryRate.mean_bounds` averages both local bounds over
any nonempty selection under the hypotheses of
`WantedExt.Biology.LocalFalseDiscoveryRateWanted.local_false_discovery_sign_rates`. -/
theorem mean_bounds
    (J K : ℕ)
    (σ : Fin (K + 1) → ℝ≥0) (hσ₀ : σ 0 = 0) (hσ : StrictMono σ)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j)
    (πHat : Fin (K + 1) → ℝ)
    (hπHat : πHat ∈ WantedExt.Biology.AdaptiveShrinkageWanted.simplex K)
    (x : Fin J → ℝ)
    (hprob : ∀ j, IsProbabilityMeasure
      (WantedExt.Biology.AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j)))
    (Γ : Finset (Fin J)) (hΓ : Γ.Nonempty) :
    (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, lfdr K σ πHat (s j) (x j) ≤
      meanLFSR J K σ s x πHat Γ ∧
    meanLFSR J K σ s x πHat Γ ≤
      1 / 2 + 1 / 2 * ((Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, lfdr K σ πHat (s j) (x j)) := by
  have h := (local_false_discovery_sign_rates J K σ hσ₀ hσ s hs πHat hπHat x hprob).1
  have hcard : (Γ.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hΓ
  have hnonneg : 0 ≤ (Γ.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg Γ.card)
  constructor
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (h j).1) hnonneg
  · calc
      meanLFSR J K σ s x πHat Γ ≤
          (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, (1 / 2 + 1 / 2 * lfdr K σ πHat (s j) (x j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (h j).2) hnonneg
      _ = 1 / 2 + 1 / 2 *
          ((Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, lfdr K σ πHat (s j) (x j)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
        ring

/-- `DomainsTest.Biology.LocalFalseDiscoveryRate.two_effects_opposite_signs` shows that strict
opposite posterior preferences on two effects force every attaining declaration to be positive
for the first and negative for the second, and make both constant declarations suboptimal. -/
theorem two_effects_opposite_signs
    (K : ℕ)
    (σ : Fin (K + 1) → ℝ≥0) (hσ₀ : σ 0 = 0) (hσ : StrictMono σ)
    (s : Fin 2 → ℝ≥0) (hs : ∀ j, 0 < s j)
    (πHat : Fin (K + 1) → ℝ)
    (hπHat : πHat ∈ WantedExt.Biology.AdaptiveShrinkageWanted.simplex K)
    (x : Fin 2 → ℝ)
    (hprob : ∀ j, IsProbabilityMeasure
      (WantedExt.Biology.AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j)))
    (h₀ : signErrorProb K σ πHat (s 0) (x 0) true <
      signErrorProb K σ πHat (s 0) (x 0) false)
    (h₁ : signErrorProb K σ πHat (s 1) (x 1) false <
      signErrorProb K σ πHat (s 1) (x 1) true) :
    meanLFSR 2 K σ s x πHat Finset.univ =
        1 / 2 * (signErrorProb K σ πHat (s 0) (x 0) true +
          signErrorProb K σ πHat (s 1) (x 1) false) ∧
    meanLFSR 2 K σ s x πHat Finset.univ <
        1 / 2 * ∑ j : Fin 2, signErrorProb K σ πHat (s j) (x j) true ∧
    meanLFSR 2 K σ s x πHat Finset.univ <
        1 / 2 * ∑ j : Fin 2, signErrorProb K σ πHat (s j) (x j) false ∧
    (∀ δ : Fin 2 → Bool,
      meanLFSR 2 K σ s x πHat Finset.univ =
          1 / 2 * ∑ j, signErrorProb K σ πHat (s j) (x j) (δ j) →
        δ 0 = true ∧ δ 1 = false) ∧
    ∃ δ : Fin 2 → Bool, δ 0 = true ∧ δ 1 = false ∧
      meanLFSR 2 K σ s x πHat Finset.univ =
        1 / 2 * ∑ j, signErrorProb K σ πHat (s j) (x j) (δ j) := by
  have hlocal₀ : lfsr K σ πHat (s 0) (x 0) =
      signErrorProb K σ πHat (s 0) (x 0) true := by
    exact min_eq_right (by
      simpa only [signErrorProb, Bool.false_eq_true, ↓reduceIte] using h₀.le)
  have hlocal₁ : lfsr K σ πHat (s 1) (x 1) =
      signErrorProb K σ πHat (s 1) (x 1) false := by
    exact min_eq_left (by
      simpa only [signErrorProb, Bool.false_eq_true, ↓reduceIte] using h₁.le)
  have hmean : meanLFSR 2 K σ s x πHat Finset.univ =
      1 / 2 * (signErrorProb K σ πHat (s 0) (x 0) true +
        signErrorProb K σ πHat (s 1) (x 1) false) := by
    simp [meanLFSR, Fin.sum_univ_two, hlocal₀, hlocal₁, one_div]
  have hwrong (δ : Fin 2 → Bool) (hδ : δ 0 = false ∨ δ 1 = true) :
      meanLFSR 2 K σ s x πHat Finset.univ <
        1 / 2 * ∑ j, signErrorProb K σ πHat (s j) (x j) (δ j) := by
    rw [hmean, Fin.sum_univ_two]
    rcases hδ with hδ | hδ
    · rw [hδ]
      cases δ 1 <;> linarith
    · rw [hδ]
      cases δ 0 <;> linarith
  have hsigns (δ : Fin 2 → Bool)
      (hδ : meanLFSR 2 K σ s x πHat Finset.univ =
        1 / 2 * ∑ j, signErrorProb K σ πHat (s j) (x j) (δ j)) :
      δ 0 = true ∧ δ 1 = false := by
    by_contra h
    have hbad : δ 0 = false ∨ δ 1 = true := by
      cases h₀ : δ 0 <;> cases h₁ : δ 1 <;> simp_all
    have := hwrong δ hbad
    linarith
  obtain ⟨δ, hδ⟩ := ((local_false_discovery_sign_rates 2 K σ hσ₀ hσ s hs πHat hπHat x
    hprob).2 Finset.univ ⟨0, Finset.mem_univ 0⟩).2
  have hattain : meanLFSR 2 K σ s x πHat Finset.univ =
      1 / 2 * ∑ j, signErrorProb K σ πHat (s j) (x j) (δ j) := by
    simpa [one_div] using hδ
  exact ⟨hmean, hwrong (fun _ => true) (Or.inr rfl),
    hwrong (fun _ => false) (Or.inl rfl), hsigns, δ, (hsigns δ hattain).1,
    (hsigns δ hattain).2, hattain⟩

end DomainsTest.Biology.LocalFalseDiscoveryRate
