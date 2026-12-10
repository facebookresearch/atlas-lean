/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.GoldenRatioEFX
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Tests for EF1, (φ − 1)-EFX and 2/(φ + 2)-GMMS allocations

* The two factors beat `1 / 2`: `1 / 2 < φ - 1` and `1 / 2 < 2 / (φ + 2)`.
* Two agents and two goods, each good worth `1` to each agent: in an allocation given by
  `exists_isEF1_approxEFX_gmms`, each agent receives exactly one good, as an agent with no good
  envies a bundle of two goods by more than the factor `φ - 1` allows.
* Three agents and two goods worth `1` each: the theorem applies with fewer goods than agents, and
  no agent receives both goods.
-/

namespace MathlibExtTest.GameTheory.FairDivision.GoldenRatioEFX

open Finset MathlibExt.GameTheory.FairDivision.Indivisible
open MathlibExt.GameTheory.FairDivision.GoldenRatioEFX
open scoped goldenRatio

-- The factors beat `1 / 2`.
example : 1 / 2 < φ - 1 := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  nlinarith [sq_nonneg (φ - 3 / 2)]

example : 1 / 2 < 2 / (φ + 2) := by
  rw [lt_div_iff₀ (by linarith [Real.goldenRatio_pos])]
  linarith [Real.goldenRatio_lt_two]

-- Every good is worth `1` to every agent.
def u (n m : ℕ) : Fin n → Fin m → ℝ := fun _ _ => 1

theorem u_nonneg (n m : ℕ) : ∀ i g, 0 ≤ u n m i g := fun _ _ => zero_le_one

-- If agent `i` receives no good while another bundle has two goods, `(φ - 1)`-EFX fails.
theorem not_efx_of_two {n m : ℕ} {X : Fin m → Fin n} {i j : Fin n} {a b : Fin m} (hab : a ≠ b)
    (ha : X a = j) (hb : X b = j) (hi : bundle X i = ∅) :
    ¬ ∀ g ∈ bundle X j, (φ - 1) * bundleValue (u n m) i ((bundle X j).erase g) ≤
      value (u n m) X i := by
  intro h
  have hmem : ∀ g, g ∈ bundle X j ↔ X g = j := fun g => by simp [bundle]
  have h1 := h a ((hmem a).2 ha)
  rw [value, hi, bundleValue_empty] at h1
  have hb' : b ∈ (bundle X j).erase a := mem_erase.2 ⟨Ne.symm hab, (hmem b).2 hb⟩
  have h2 : (1 : ℝ) ≤ bundleValue (u n m) i ((bundle X j).erase a) := by
    calc (1 : ℝ) = bundleValue (u n m) i {b} := by simp [bundleValue, u]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.2 hb')
          fun g _ _ => zero_le_one
  nlinarith [Real.one_lt_goldenRatio]

-- Two agents and two goods: each agent receives exactly one good.
example : ∃ X : Fin 2 → Fin 2, IsEF1 (u 2 2) X ∧ X 0 ≠ X 1 := by
  obtain ⟨X, h1, h2, -⟩ := exists_isEF1_approxEFX_gmms (u 2 2) (u_nonneg 2 2)
  refine ⟨X, h1, fun h => ?_⟩
  -- The other agent receives nothing.
  obtain ⟨k, hk⟩ : ∃ k, k ≠ X 0 := (by decide : ∀ x : Fin 2, ∃ k, k ≠ x) (X 0)
  have hempty : bundle X k = ∅ := by
    ext g
    simp only [bundle, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hg
    fin_cases g
    · exact hk hg.symm
    · exact hk (hg.symm.trans h.symm)
  exact not_efx_of_two (i := k) (j := X 0) (by decide) rfl h.symm hempty (h2 k (X 0))

-- Three agents and two goods: no agent receives both goods.
example : ∃ X : Fin 2 → Fin 3, X 0 ≠ X 1 := by
  obtain ⟨X, -, h2, -⟩ := exists_isEF1_approxEFX_gmms (u 3 2) (u_nonneg 3 2)
  refine ⟨X, fun h => ?_⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ X 0 ∧ k ≠ X 1 :=
    (by decide : ∀ x y : Fin 3, ∃ k, k ≠ x ∧ k ≠ y) (X 0) (X 1)
  have hempty : bundle X k = ∅ := by
    ext g
    simp only [bundle, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hg
    fin_cases g
    · exact hk1 hg.symm
    · exact hk2 hg.symm
  exact not_efx_of_two (i := k) (j := X 0) (by decide) rfl h.symm hempty (h2 k (X 0))

end MathlibExtTest.GameTheory.FairDivision.GoldenRatioEFX
