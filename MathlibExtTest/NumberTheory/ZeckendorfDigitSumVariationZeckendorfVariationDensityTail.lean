/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail

/-!
# Tests for the geometric negative tail of the Zeckendorf variation densities

These tests iterate the tail recurrence, then specialize to shifts zero and one.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2 (definitions read from arXiv:2309.14285v2), Corollary 1
(`jis-2024-24.3.2-cor-1`) and its restatement in Section 5
(`jis-2024-24.3.2-cor-unnumbered-1`).
-/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail

private theorem iterate_tail (r : ℕ) (μ : ℤ → ℝ)
    (hμ : ∀ d : ℤ, Set.HasDensity
      {n : ℕ | ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}
      (μ d)) :
    ∃ D : ℤ, ∀ d ≤ D, ∀ m : ℕ,
      μ (d - (m : ℤ)) = μ d / (Real.goldenRatio ^ 2) ^ m := by
  obtain ⟨D, hD⟩ := MetaMathlibExt.zeckendorf_variation_density_tail r μ hμ
  refine ⟨D, fun d hd m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : d - (m : ℤ) ≤ D := by omega
    simp only [Nat.cast_succ, sub_add_eq_sub_sub]
    rw [hD _ hm, ih, div_div, pow_succ (Real.goldenRatio ^ 2) m]

example (μ : ℤ → ℝ)
    (hμ : ∀ d : ℤ, Set.HasDensity
      {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = d}
      (μ d)) :
    ∃ D : ℤ, ∀ d ≤ D, ∀ m : ℕ,
      μ (d - (m : ℤ)) = μ d / (Real.goldenRatio ^ 2) ^ m :=
  iterate_tail 1 μ hμ

example (μ : ℤ → ℝ)
    (hμ : ∀ d : ℤ, Set.HasDensity
      {n : ℕ | ((Nat.zeckendorf (n + 0)).length : ℤ) - (Nat.zeckendorf n).length = d}
      (μ d)) :
    ∃ D : ℤ, ∀ d ≤ D, μ (d - 3) = μ d / (Real.goldenRatio ^ 2) ^ 3 := by
  obtain ⟨D, hD⟩ := iterate_tail 0 μ hμ
  exact ⟨D, fun d hd => hD d hd 3⟩

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
