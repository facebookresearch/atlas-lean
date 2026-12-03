/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfNewInformationZone

open MetaMathlibExt

-- For shift 2, the exact sets of zero-based levels in orders 2, 3, 4 and 5 are
-- ∅, {0}, {1, 2} and {3, 4}, respectively. Compute both tower cutoffs on every
-- admissible prefix through digit 6, including the prefixes in the small towers.
example {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    x ∉ zeckNIZ 2 2 ∧
      (x ∈ zeckNIZ 2 3 ↔ zeckAdicPrefixValue 3 x = 0) ∧
      (x ∈ zeckNIZ 2 4 ↔ zeckAdicPrefixValue 4 x = 1 ∨ zeckAdicPrefixValue 4 x = 2) ∧
      (x ∈ zeckNIZ 2 5 ↔ zeckAdicPrefixValue 5 x = 3 ∨ zeckAdicPrefixValue 5 x = 4) := by
  have hn := (mem_zeckAdic_iff.mp hx).2.2
  have h₂₃ := hn 2 (by decide)
  have h₃₄ := hn 3 (by decide)
  have h₄₅ := hn 4 (by decide)
  have h₅₆ := hn 5 (by decide)
  simp only [mem_zeckNIZ_iff_prefix_values,
    show (2 : ℕ) - 1 = 1 by decide, show (3 : ℕ) - 1 = 2 by decide,
    show (4 : ℕ) - 1 = 3 by decide, show (5 : ℕ) - 1 = 4 by decide,
    zeckAdicPrefixValue_succ 4 x, zeckAdicPrefixValue_succ 3 x,
    zeckAdicPrefixValue_succ 2 x, zeckAdicPrefixValue_succ 1 x,
    zeckAdicPrefixValue_succ 0 x, zeckAdicPrefixValue_zero]
  cases h₂ : x 2 <;> cases h₃ : x 3 <;> cases h₄ : x 4 <;> cases h₅ : x 5 <;> cases h₆ : x 6 <;>
    simp [h₂, h₃, h₄, h₅, h₆] at h₂₃ h₃₄ h₄₅ h₅₆ ⊢ <;> decide

-- The public theorem with the least possible ℓ and shift, on the all-zero word.
example : (fun _ : ℕ => false) ∈ zeckNIZ 1 2 := by
  have h := zeckNIZ_levels (ℓ := 2) (r := 1) (x := fun _ => false)
    le_rfl (by decide) (by decide) (mem_zeckAdic_iff.mpr ⟨rfl, rfl, fun _ _ _ => rfl⟩)
  apply h.2.1.mpr
  rw [zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero]
  decide

-- At ℓ = 3, compare the terms in the finite representations 0 = 0 and 2 = F₃.
example : zeckAdicVariation 2 (zeckAdicOfNat 0) = 1 := by
  rw [zeckAdicVariation_ofNat]
  decide +kernel

-- At ℓ = 3, the admissible prefix is all zero but the higher digit F₅ is present.
private lemma zeckAdicOfNat_five (i : ℕ) : zeckAdicOfNat 5 i = (i == 5) := by
  have h : ([5] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
  have e := zeckAdicOfNat_sum_fib h i
  change zeckAdicOfNat 5 i = decide (i ∈ [5]) at e
  rw [e]
  exact Bool.eq_iff_iff.mpr (by simp)

private lemma five_mem_zeckAdic : zeckAdicOfNat 5 ∈ zeckAdic := by
  refine mem_zeckAdic_iff.mpr ⟨by rw [zeckAdicOfNat_five]; decide,
    by rw [zeckAdicOfNat_five]; decide, fun i _ hi => ?_⟩
  simp only [zeckAdicOfNat_five, beq_iff_eq] at hi
  subst i
  rw [zeckAdicOfNat_five]
  decide

private lemma five_mem_niz : zeckAdicOfNat 5 ∈ zeckNIZ 2 3 := by
  rw [mem_zeckNIZ_iff_prefix_values]
  simp only [show 3 - 1 = 2 by decide, zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1,
    zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero, zeckAdicOfNat_five]
  decide

-- 5 + 2 = F₅ + F₃. Check the output digits without the carry-free theorem.
example (i : ℕ) : (zeckOdometer^[2] (zeckAdicOfNat 5)) i = (i == 5 || i == 3) := by
  rw [zeckOdometer_iterate_zeckAdicOfNat]
  have h : ([5, 3] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
  have e := zeckAdicOfNat_sum_fib h i
  change zeckAdicOfNat 7 i = decide (i ∈ [5, 3]) at e
  rw [e]
  by_cases h₅ : i = 5 <;> by_cases h₃ : i = 3 <;> simp [h₅, h₃]

-- The two-term output and one-term input give variation one by direct computation.
example : zeckAdicVariation 2 (zeckAdicOfNat 5) = 1 := by
  rw [zeckAdicVariation_ofNat]
  decide +kernel

example : zeckAdicVariation 2 (zeckAdicOfNat 5) = 1 :=
  zeckNIZ_fib_variation_order (ℓ := 3) (by decide) _ ⟨five_mem_zeckAdic, five_mem_niz⟩
