/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.EFXDonatingNashWelfare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for EFX with high Nash welfare by donating items

* For any instance, the partial allocation of `exists_isEFX_subset_nashWelfare` has at least half
  of the maximum Nash welfare, since `2 ^ (1 - 1 / n) ≤ 2`, and its EFX condition unfolds to the
  inequalities `v i (Y j \ {g}) ≤ v i (Y i)` through `partialEFXPredicate`.
* For two agents and `ε = 1/4`, the lower bound gives an instance in which every EFX partial
  allocation `Z` has `(√2 - 1/2) · NW(Z) ≤ NW(B)` for some allocation `B` of all the goods.
* `single`: one agent who values each of two goods at `1`. Giving it both goods is a maximum Nash
  welfare allocation, and every partial allocation with the theorem's bound keeps both goods: with
  one agent the factor `2 ^ (1 - 1 / n)` is `1`. The agent has positive value, so the theorem's
  half bound applies too, and the agent keeps at least one good by it alone.
-/

namespace MathlibExtTest.GameTheory.FairDivision.EFXDonatingNashWelfare

open Finset
open MathlibExt.GameTheory.FairDivision.Indivisible
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.EFXDonatingNashWelfare

variable {ι γ : Type*} [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

-- At least half of the maximum Nash welfare, and the EFX inequalities.
example (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) (X : γ → ι) (hX : IsMaxNashWelfare v X) :
    ∃ Y : PartialAllocation ι γ, (∀ i j, ∀ g ∈ Y.val j,
        bundleValue v i ((Y.val j).erase g) ≤ bundleValue v i (Y.val i)) ∧
      ∀ B : γ → ι, nashWelfare v B ^ ((Fintype.card ι : ℝ)⁻¹) ≤
        2 * (∏ i, bundleValue v i (Y.val i)) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  obtain ⟨Y, -, hefx, -, hbound, -⟩ := exists_isEFX_subset_nashWelfare v hv X hX
  refine ⟨Y, fun i j g hg => ?_, fun B => (hbound B).trans ?_⟩
  · exact Subtype.mk_le_mk.1 ((partialEFXPredicate _ _).property.1 hefx i j g hg)
  · have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (prod_nonneg fun i _ =>
      sum_nonneg fun g _ => hv i g) _)
    calc (2 : ℝ) ^ (1 - (Fintype.card ι : ℝ)⁻¹) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith [inv_nonneg.2 hn.le])
      _ = 2 := Real.rpow_one 2

/-- One agent who values each of two goods at `1`. -/
def single : Fin 1 → Fin 2 → ℝ := fun _ _ => 1

theorem single_nonneg : ∀ i g, 0 ≤ single i g := fun _ _ => zero_le_one

-- Giving both goods to the one agent is a maximum Nash welfare allocation: it is the only one.
theorem isMaxNashWelfare_single : IsMaxNashWelfare single fun _ => 0 := by
  intro B
  have hB : B = fun _ => 0 := funext fun g => Subsingleton.elim _ _
  subst hB
  exact ⟨le_rfl, fun _ => le_rfl⟩

theorem bundleValue_single (S : Finset (Fin 2)) : bundleValue single 0 S = S.card := by
  simp [bundleValue, single]

-- Every partial allocation with the theorem's bound keeps both goods.
theorem eq_univ_of_bound (Y : PartialAllocation (Fin 1) (Fin 2))
    (hbound : ∀ B : Fin 2 → Fin 1, nashWelfare single B ^ ((Fintype.card (Fin 1) : ℝ)⁻¹) ≤
      2 ^ (1 - (Fintype.card (Fin 1) : ℝ)⁻¹) *
        (∏ i, bundleValue single i (Y.val i)) ^ ((Fintype.card (Fin 1) : ℝ)⁻¹)) :
    Y.val 0 = univ := by
  have h := hbound fun _ => 0
  simp only [Fintype.card_fin, Nat.cast_one, inv_one, Real.rpow_one, sub_self, Real.rpow_zero,
    one_mul, Fin.prod_univ_one, nashWelfare, value] at h
  rw [bundleValue_single, bundleValue_single] at h
  have hX : bundle (fun _ : Fin 2 => (0 : Fin 1)) 0 = univ := by
    ext g
    simp [bundle]
  rw [hX, card_univ, Fintype.card_fin] at h
  have h2 : 2 ≤ (Y.val 0).card := by exact_mod_cast h
  exact eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using h2))

-- The theorem applies to the instance.
example : ∃ Y : PartialAllocation (Fin 1) (Fin 2), Y.val 0 = univ := by
  obtain ⟨Y, -, -, -, hbound, -⟩ :=
    exists_isEFX_subset_nashWelfare single single_nonneg _ isMaxNashWelfare_single
  exact ⟨Y, eq_univ_of_bound Y hbound⟩

-- The half bound applies, as the one agent has positive value: it keeps at least one good.
example : ∃ Y : PartialAllocation (Fin 1) (Fin 2), 1 ≤ (Y.val 0).card := by
  obtain ⟨Y, -, -, -, -, hhalf⟩ :=
    exists_isEFX_subset_nashWelfare single single_nonneg _ isMaxNashWelfare_single
  have hval : value single (fun _ => 0) 0 = 2 := by
    simp [value, bundleValue_single, bundle]
  have h := hhalf (fun i => by rw [Subsingleton.elim i 0, hval]; norm_num) 0
  rw [hval, bundleValue_single] at h
  exact ⟨Y, by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Y.val 0).card)⟩

-- The lower bound for two agents and `ε = 1/4`.
example : ∃ (v : Fin 2 → Fin 3 → ℝ) (hv : ∀ i g, 0 ≤ v i g) (B : Fin 3 → Fin 2),
    ∀ Z : PartialAllocation (Fin 2) (Fin 3), (partialEFXPredicate (additiveProfile v hv) Z).val →
      (Real.sqrt 2 - 1 / 2) * (∏ i, bundleValue v i (Z.val i)) ^ ((2 : ℝ)⁻¹) ≤
        nashWelfare v B ^ ((2 : ℝ)⁻¹) := by
  obtain ⟨v, hv, B, h⟩ := exists_isEFX_nashWelfare_le 2 (by norm_num) (1 / 4) (by norm_num)
  refine ⟨v, hv, B, fun Z hZ => ?_⟩
  have := h Z hZ
  have hsqrt : (2 : ℝ) ^ (1 - ((2 : ℕ) : ℝ)⁻¹) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hsqrt] at this
  norm_num at this ⊢
  linarith

end MathlibExtTest.GameTheory.FairDivision.EFXDonatingNashWelfare
