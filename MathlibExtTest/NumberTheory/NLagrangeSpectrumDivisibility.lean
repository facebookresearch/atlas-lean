/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- For 4 ∣ 12, the factorization 6 = 2 * 3 retains the maximizing term at
-- scale 3. The 4-divisors then visit exactly the three indices 3, 6, 12.
private theorem maxima_at_six {f : ℕ → EReal} {v : EReal}
    (h6 : f 6 = v) (hmax : ∀ d ∈ (12 : ℕ).divisors, f d ≤ v) :
    (12 : ℕ).divisors.sup f = v ∧ (4 : ℕ).divisors.sup (fun d => f (d * 3)) = v := by
  have hsub : ({3, 6, 12} : Finset ℕ) ⊆ (12 : ℕ).divisors := by decide
  change _ ∧ (4 : ℕ).divisors.sup (f ∘ fun d => d * 3) = v
  rw [← Finset.sup_image, show (4 : ℕ).divisors.image (fun d => d * 3) = {3, 6, 12} by decide]
  constructor
  · exact le_antisymm (Finset.sup_le hmax)
      (h6 ▸ Finset.le_sup (f := f) (by decide : 6 ∈ (12 : ℕ).divisors))
  · exact le_antisymm (Finset.sup_le fun d hd => hmax d (hsub hd))
      (h6 ▸ Finset.le_sup (f := f) (by decide : 6 ∈ ({3, 6, 12} : Finset ℕ)))

-- Independently exhibit the original witnesses at 12, their triples at 4,
-- and their sextuples at 1 when the classical approximabilities at 6 maximize both lists.
example (x y l m : ℝ) (hx : Irrational x) (hy : Irrational y) (hne : x ≠ y)
    (hl : nLagrangeApproximability 1 (6 * x) = l)
    (hm : nMarkoffApproximability 1 (6 * x) (6 * y) = m)
    (hL : ∀ d ∈ (12 : ℕ).divisors, nLagrangeApproximability 1 (d * x) ≤ (l : EReal))
    (hM : ∀ d ∈ (12 : ℕ).divisors, nMarkoffApproximability 1 (d * x) (d * y) ≤ (m : EReal)) :
    (l ∈ nLagrangeSpectrum 12 ∧ l ∈ nLagrangeSpectrum 4 ∧ l ∈ nLagrangeSpectrum 1) ∧
      (m ∈ nMarkoffSpectrum 12 ∧ m ∈ nMarkoffSpectrum 4 ∧ m ∈ nMarkoffSpectrum 1) := by
  have hirr (d : ℕ) (hd : d ≠ 0) {z : ℝ} (hz : Irrational z) :
      Irrational ((d : ℝ) * z) := irrational_natCast_mul_iff.mpr ⟨hd, hz⟩
  have h3x : Irrational (3 * x) := hirr 3 (by decide) hx
  have h3y : Irrational (3 * y) := hirr 3 (by decide) hy
  have h3ne : (3 : ℝ) * x ≠ 3 * y := (mul_right_injective₀ (by norm_num : (3 : ℝ) ≠ 0)).ne hne
  have h6ne : (6 : ℝ) * x ≠ 6 * y := (mul_right_injective₀ (by norm_num : (6 : ℝ) ≠ 0)).ne hne
  have h12 := nApproximability_eq_sup_divisors 12 (by decide) x y hx hy hne
  have h4 := nApproximability_eq_sup_divisors 4 (by decide) _ _ h3x h3y h3ne
  have hmaxL := maxima_at_six (f := fun d => nLagrangeApproximability 1 (d * x)) hl hL
  have hmaxM := maxima_at_six (f := fun d => nMarkoffApproximability 1 (d * x) (d * y)) hm hM
  simp only [mem_nLagrangeSpectrum, mem_nMarkoffSpectrum]
  exact ⟨⟨⟨x, hx, h12.1.trans hmaxL.1⟩,
      ⟨3 * x, h3x, h4.1.trans (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hmaxL.2)⟩,
      ⟨6 * x, hirr 6 (by decide) hx, hl⟩⟩,
    ⟨⟨x, y, hx, hy, hne, h12.2.trans hmaxM.1⟩,
      ⟨3 * x, 3 * y, h3x, h3y, h3ne,
        h4.2.trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hmaxM.2)⟩,
      ⟨6 * x, 6 * y, hirr 6 (by decide) hx, hirr 6 (by decide) hy, h6ne, hm⟩⟩⟩

-- A client gets all four inclusions at these indices without choosing a maximizing divisor.
example :
    (nLagrangeSpectrum 12 ⊆ nLagrangeSpectrum 4 ∧ nMarkoffSpectrum 12 ⊆ nMarkoffSpectrum 4) ∧
      nLagrangeSpectrum 12 ⊆ nLagrangeSpectrum 1 ∧ nMarkoffSpectrum 12 ⊆ nMarkoffSpectrum 1 :=
  nSpectrum_subset_of_dvd 4 12 (by decide) (by decide) (by decide)
