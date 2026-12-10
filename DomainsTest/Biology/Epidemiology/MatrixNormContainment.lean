/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MatrixNormContainment
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summability tests for epidemic containment

Applying the containment theorem in ℓ1, ℓ2, and ℓ∞ gives summable reference and
perturbation norms. The ℓ2 application reverses the perturbation's sign.

Source: M. Coraggio, S. Xie, F. De Lellis, G. Russo and M. di Bernardo,
"Intermittent non-pharmaceutical strategies to mitigate the COVID-19 epidemic in a
network model of Italy via constrained optimization", arXiv:2103.16502 (2021),
Mathematical Preliminaries, Lemma 1; Section II, equations (1b), (2), (3);
Section III, equations (5)–(8) and Proposition 1,
https://doi.org/10.48550/arXiv.2103.16502.
Published in 2021 60th IEEE Conference on Decision and Control (CDC), 3538–3543,
https://doi.org/10.1109/cdc45484.2021.9683420.
-/

namespace DomainsTest.Biology.MatrixNormContainment

open scoped BigOperators ENNReal Matrix
open WithLp (toLp)
open WantedExt.Biology.MatrixNormContainmentWanted

private theorem summable_pair (t₀ : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1)
    (f g : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (h : ∀ t, t₀ ≤ t → f t ≤ c ^ (t - t₀) * f t₀ ∧
      g t ≤ c ^ (t - t₀) * g t₀) :
    Summable (fun n => f (t₀ + n) + g (t₀ + n)) := by
  apply Summable.of_nonneg_of_le (fun n => add_nonneg (hf _) (hg _))
    (f := fun n => c ^ n * (f t₀ + g t₀))
  · intro n
    have hn := h (t₀ + n) (Nat.le_add_right t₀ n)
    simpa only [Nat.add_sub_cancel_left, mul_add] using add_le_add hn.1 hn.2
  · exact (summable_geometric_of_lt_one hc0 hc).mul_right _

private theorem summable_in_three_norms
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (t₀ : ℕ) (c β γ : ℝ)
    (S I R δI : ℕ → ι → ℝ) (α : ℕ → ι → ℝ) (ψ : ι → ℝ)
    (ρ : ℕ → ι → ℝ) (φ : ℕ → Matrix ι ι ℝ)
    (hc : c < 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hψ : ∀ i, 0 ≤ ψ i)
    (hpop : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ S t i ∧ 0 ≤ I t i ∧ 0 ≤ R t i)
    (hα : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ α t i)
    (hremoval : ∀ t, t₀ ≤ t → ∀ i, γ + α t i + ψ i ≤ 1)
    (hρ : ∀ t, t₀ ≤ t → ∀ i, ρ t i ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ t, t₀ ≤ t → ∀ i j, φ t i j ∈ Set.Icc (0 : ℝ) 1) :
    let N : ℕ → ι → ℝ := fun t k =>
      ∑ r, φ t r k * (S t r + I t r + R t r)
    let Ψ : ℕ → Matrix ι ι ℝ := fun t i j =>
      β * S t i * (∑ k, ρ t k * φ t i k * φ t j k / N t k) -
        (α t i + ψ i + γ) * (if i = j then 1 else 0)
    let A : ℕ → Matrix ι ι ℝ := fun t => 1 + Ψ t
    let Γ : ℕ → Matrix ι ι ℝ := fun t i j =>
      -(β * S t i) * ∑ k,
        (ρ t k * φ t i k * φ t j k / N t k) *
          (∑ r, φ t r k * I t r / N t k)
    (∀ t, t₀ ≤ t → ∀ k, 0 < N t k) →
    (∀ t, t₀ ≤ t → I (t + 1) = A t *ᵥ I t) →
    (∀ t, t₀ ≤ t → δI (t + 1) = (A t + Γ t) *ᵥ δI t) →
    (∀ t, t₀ ≤ t →
      inducedLpNorm 1 (A t) ≤ c ∧ inducedLpNorm 2 (A t) ≤ c ∧
        inducedLpNorm ∞ (A t) ≤ c) →
      Summable (fun n => ‖toLp 1 (I (t₀ + n))‖ + ‖toLp 1 (δI (t₀ + n))‖) ∧
      Summable (fun n => ‖toLp 2 (I (t₀ + n))‖ + ‖toLp 2 (δI (t₀ + n))‖) ∧
      Summable (fun n => ‖toLp ∞ (I (t₀ + n))‖ + ‖toLp ∞ (δI (t₀ + n))‖)
    := by
  intro N Ψ A Γ hN hI hδI hcontract
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hcontract t₀ le_rfl).1
  have hneg : ∀ t, t₀ ≤ t →
      (fun i => -δI (t + 1) i) = (A t + Γ t) *ᵥ (fun i => -δI t i) := by
    intro t ht
    change -δI (t + 1) = (A t + Γ t) *ᵥ -δI t
    rw [hδI t ht, Matrix.mulVec_neg]
  have h1 := containment_of_inducedLpNorm_le 1 t₀ c β γ S I R δI α ψ ρ φ
    hc hβ hγ hψ hpop hα hremoval hρ hφ hN hI hδI
    (fun t ht => (hcontract t ht).1)
  have h2 := containment_of_inducedLpNorm_le 2 t₀ c β γ S I R
    (fun t i => -δI t i) α ψ ρ φ hc hβ hγ hψ hpop hα hremoval hρ hφ hN hI hneg
    (fun t ht => (hcontract t ht).2.1)
  have h2' : ∀ t, t₀ ≤ t →
      ‖toLp 2 (I t)‖ ≤ c ^ (t - t₀) * ‖toLp 2 (I t₀)‖ ∧
        ‖toLp 2 (δI t)‖ ≤ c ^ (t - t₀) * ‖toLp 2 (δI t₀)‖ := by
    intro t ht
    simpa only [← Pi.neg_def, WithLp.toLp_neg, norm_neg] using h2 t ht
  have hinf := containment_of_inducedLpNorm_le ∞ t₀ c β γ S I R δI α ψ ρ φ
    hc hβ hγ hψ hpop hα hremoval hρ hφ hN hI hδI
    (fun t ht => (hcontract t ht).2.2)
  exact ⟨summable_pair t₀ c hc0 hc (fun t => ‖toLp 1 (I t)‖)
      (fun t => ‖toLp 1 (δI t)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) h1,
    summable_pair t₀ c hc0 hc (fun t => ‖toLp 2 (I t)‖)
      (fun t => ‖toLp 2 (δI t)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) h2',
    summable_pair t₀ c hc0 hc (fun t => ‖toLp ∞ (I t)‖)
      (fun t => ‖toLp ∞ (δI t)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hinf⟩

end DomainsTest.Biology.MatrixNormContainment
