/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceExistsRainbowPowDiffOfCoprimePairs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for coprime pairs and rainbow power differences

A coloring of period five on the positive integers has dominant color `0`, color `1` at
residue `2`, and color `2` at residue `4`. Each color has density at least one fifth, and
the non-dominant colors contain the coprime pairs `(2, 7)` and `(4, 9)`. The existence theorem
therefore applies with `n₀ = 6` for every exponent at least two. The resulting solution has
`z ≥ 2`, and the color assigned to zero is arbitrary.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 1.
-/

namespace MathlibExtTest.Combinatorics.Additive
namespace RainbowPowerDifferenceExistsRainbowPowDiffOfCoprimePairs

private def coloring (zeroColor : Fin 3) (n : ℕ) : Fin 3 :=
  if n = 0 then zeroColor else if n % 5 = 2 then 1 else if n % 5 = 4 then 2 else 0

private theorem count_lower (zeroColor e : Fin 3) (t : ℕ) :
    t ≤ ((Finset.Icc 1 (5 * t)).filter fun n => coloring zeroColor n = e).card := by
  let r : ℕ := if e = 0 then 1 else if e = 1 then 2 else 4
  have hr : 1 ≤ r ∧ r ≤ 5 := by fin_cases e <;> norm_num [r]
  have hcolor (s : ℕ) : coloring zeroColor (5 * s + r) = e := by
    fin_cases e <;> simp [coloring, r, Nat.add_mod]
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range t)
    (t := (Finset.Icc 1 (5 * t)).filter fun n => coloring zeroColor n = e)
    (fun s => 5 * s + r) (by
      intro s hs
      change 5 * s + r ∈
        (Finset.Icc 1 (5 * t)).filter (fun n => coloring zeroColor n = e)
      change s ∈ Finset.range t at hs
      rw [Finset.mem_range] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hcolor s⟩)
    (by
      intro s hs u hu heq
      change 5 * s + r = 5 * u + r at heq
      omega)
  simpa only [Finset.card_range] using hcard

private theorem density (zeroColor : Fin 3) :
    ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => coloring zeroColor x = e).card : ℝ) - n / 6 := by
  intro M N₀
  obtain ⟨t, ht⟩ := exists_nat_gt (max (6 * M) (N₀ : ℝ))
  have hM : 6 * M < (t : ℝ) := (le_max_left _ _).trans_lt ht
  have hN : N₀ ≤ t := by exact_mod_cast ((le_max_right _ _).trans_lt ht).le
  refine ⟨5 * t, by omega, fun e => ?_⟩
  have hcard : (t : ℝ) ≤
      (((Finset.Icc 1 (5 * t)).filter fun x => coloring zeroColor x = e).card : ℝ) := by
    exact_mod_cast count_lower zeroColor e t
  push_cast
  linarith

private theorem next_dominant (zeroColor : Fin 3) (i : ℕ) (hi : 0 < i)
    (hnd : coloring zeroColor i ≠ 0) : coloring zeroColor (i + 1) = 0 := by
  have hi0 : i ≠ 0 := by omega
  by_cases h2 : i % 5 = 2
  · simp [coloring, Nat.add_mod, h2]
  by_cases h4 : i % 5 = 4
  · simp [coloring, Nat.add_mod, h4]
  exact (hnd (by simp [coloring, hi0, h2, h4])).elim

private theorem dominant (zeroColor : Fin 3) :
    ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image (coloring zeroColor)).card = 2 →
      0 ∈ (Finset.Ico i (i + ℓ)).image (coloring zeroColor) := by
  intro i ℓ hi hcard
  have hle := Finset.card_image_le (s := Finset.Ico i (i + ℓ)) (f := coloring zeroColor)
  rw [Nat.card_Ico] at hle
  have hℓ : 2 ≤ ℓ := by omega
  by_cases hiR : coloring zeroColor i = 0
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr (by omega), hiR⟩
  · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_Ico.mpr (by omega),
      next_dominant zeroColor i hi hiR⟩

/-- The period-five coloring has a positive rainbow solution with `z ≥ 2` for every `k ≥ 2`,
regardless of its color at zero. -/
private theorem exists_rainbow_period_five (zeroColor : Fin 3) (k : ℕ) (hk : 2 ≤ k) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 2 ≤ z ∧ x = y + z ^ k ∧
      coloring zeroColor x ≠ coloring zeroColor y ∧
      coloring zeroColor y ≠ coloring zeroColor z ∧
      coloring zeroColor x ≠ coloring zeroColor z := by
  have hB : ∃ i₁ i₂ : ℕ, 0 < i₁ ∧ 0 < i₂ ∧ Nat.Coprime i₁ i₂ ∧
      coloring zeroColor i₁ = 1 ∧ coloring zeroColor i₂ = 1 := by
    exact ⟨2, 7, by decide, by decide, by decide, by simp [coloring], by simp [coloring]⟩
  have hG : ∃ j₁ j₂ : ℕ, 0 < j₁ ∧ 0 < j₂ ∧ Nat.Coprime j₁ j₂ ∧
      coloring zeroColor j₁ = 2 ∧ coloring zeroColor j₂ = 2 := by
    exact ⟨4, 9, by decide, by decide, by decide, by simp [coloring], by simp [coloring]⟩
  obtain ⟨x, y, z, hx, hy, hz, heq, hxy, hyz, hxz⟩ :=
    MetaMathlibExt.exists_rainbow_powDiff_of_coprime_pairs k hk (coloring zeroColor) 6
      (by decide) (density zeroColor) 0 1 2 (by decide) (by decide) (by decide)
      (dominant zeroColor) hB hG
  have hz2 : 2 ≤ z := by
    by_contra! hsmall
    have hz1 : z = 1 := by omega
    have hcz : coloring zeroColor z = 0 := by simp [hz1, coloring]
    have hyR : coloring zeroColor y ≠ 0 := by simpa only [hcz] using hyz
    have hxR : coloring zeroColor x = 0 := by
      rw [heq, hz1, one_pow]
      exact next_dominant zeroColor y hy hyR
    exact hxz (hxR.trans hcz.symm)
  exact ⟨x, y, z, hx, hy, hz2, heq, hxy, hyz, hxz⟩

end RainbowPowerDifferenceExistsRainbowPowDiffOfCoprimePairs
end MathlibExtTest.Combinatorics.Additive
