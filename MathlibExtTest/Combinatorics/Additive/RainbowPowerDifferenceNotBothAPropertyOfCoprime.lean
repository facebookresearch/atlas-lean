/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNotBothAPropertyOfCoprime

/-! # Tests for coprime numbers of a non-dominant color and the `A`-property -/

namespace MathlibExtTest.Combinatorics.Additive.RainbowPowerDifferenceNotBothAPropertyOfCoprime

open MetaMathlibExt

-- If `j₁` has the `A`-property, then the coprime green `j₂` does not.
example (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => c x = e).card : ℝ) - n / n₀)
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (j₁ j₂ : ℕ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hcop : Nat.Coprime j₁ j₂)
    (hc₁ : c j₁ = G) (hc₂ : c j₂ = G)
    (hA₁ : ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₁ ^ k) = B) :
    ¬ ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₂ ^ k) = B := by
  exact fun hA₂ => not_both_aProperty_of_coprime k c hrf n₀ hn₀ hdens R B G hRB hRG hBG
    hdom j₁ j₂ hj₁ hj₂ hcop hc₁ hc₂ ⟨hA₁, hA₂⟩

-- Symmetrically, if `j₂` has the `A`-property, then `j₁` does not.
example (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => c x = e).card : ℝ) - n / n₀)
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (j₁ j₂ : ℕ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hcop : Nat.Coprime j₁ j₂)
    (hc₁ : c j₁ = G) (hc₂ : c j₂ = G)
    (hA₂ : ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₂ ^ k) = B) :
    ¬ ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₁ ^ k) = B := by
  exact fun hA₁ => not_both_aProperty_of_coprime k c hrf n₀ hn₀ hdens R B G hRB hRG hBG
    hdom j₁ j₂ hj₁ hj₂ hcop hc₁ hc₂ ⟨hA₁, hA₂⟩

-- The theorem with concrete exponent, modulus bound, colors and coprime pair.
example (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ 2 →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => c x = e).card : ℝ) - (n : ℝ) / ((5 : ℕ) : ℝ))
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      0 ∈ (Finset.Ico i (i + ℓ)).image c)
    (hc₁ : c 2 = 2) (hc₂ : c 3 = 2) :
    ¬ ((∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * 2 ^ 2) = 1) ∧
      ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * 3 ^ 2) = 1) := by
  exact not_both_aProperty_of_coprime 2 c hrf 5 (by decide) hdens 0 1 2 (by decide)
    (by decide) (by decide) hdom 2 3 (by decide) (by decide) (by decide) hc₁ hc₂

end MathlibExtTest.Combinatorics.Additive.RainbowPowerDifferenceNotBothAPropertyOfCoprime
