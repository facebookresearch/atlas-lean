/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases

open MetaMathlibExt

namespace ZeckendorfNewInformationZoneTest

/-- The constant sequence `0` is a Zeckendorf-adic integer. -/
private theorem zero_mem_zeckAdic : (fun _ : ℕ => false) ∈ zeckAdic :=
  mem_zeckAdic_iff.mpr ⟨rfl, rfl, fun _ _ _ => rfl⟩

-- The prefix value of order `4` of the block `x₅x₄x₃x₂ = 1010` is `F₅ + F₃ = 7`.
example : zeckAdicPrefixValue 4 (fun i => decide (i = 3 ∨ i = 5)) = 7 := by
  rw [zeckAdicPrefixValue_succ 3, zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1,
    zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero]
  decide

-- `NIZ₀` is empty because `0 - 1` is read as `0`.
example (r : ℕ) : zeckNIZ r 0 = ∅ := by
  ext x
  rw [Set.mem_empty_iff_false, mem_zeckNIZ_iff_prefix_values, Nat.zero_sub]
  exact iff_false_intro fun h => h.2 h.1

-- For the shift `r = 1`, the point whose only digit `1` is `x₃` (prefix value `F₃ = 2`) lies in
-- `NIZ₄`: `2 + 1 < F₅ = 5`, while `2 + 1 ≥ F₄ = 3` and `2 < F₄` keep it out of `CST₃`.
example : (fun i => decide (i = 3)) ∈ zeckNIZ 1 4 := by
  simp only [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub, zeckAdicPrefixValue_succ 3,
    zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0,
    zeckAdicPrefixValue_zero]
  decide

-- The same point does not lie in `NIZ₃`, since it is not in `CST₃`.
example : (fun i => decide (i = 3)) ∉ zeckNIZ 1 3 := by
  simp only [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub,
    zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0,
    zeckAdicPrefixValue_zero]
  decide

/-- For the shift `r = 1`, the cylinder `C₀₀` of order `2` lies in `NIZ₂`. -/
private theorem cylinder_00_subset :
    zeckAdic ∩ {x | x (2 + 1) = false ∧ x 2 = false ∧
      ∀ i, 2 ≤ i → i ≤ 2 - 1 → x i = (fun _ : ℕ => false) i} ⊆ zeckNIZ 1 2 := by
  rintro x ⟨-, h3, h2, -⟩
  have v1 : zeckAdicPrefixValue 1 x = 0 := by
    rw [zeckAdicPrefixValue_succ, zeckAdicPrefixValue_zero]
    simp [h2]
  have v2 : zeckAdicPrefixValue 2 x = 0 := by
    rw [zeckAdicPrefixValue_succ, v1]
    simp [h3]
  simp only [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub, v1, v2]
  decide

-- For the shift `r = 1`, two applications of the theorem starting from `C₀₀ ⊆ NIZ₂` give
-- `C₀₀₁₀ ⊆ NIZ₄` and then `C₀₀₁₀₁₀ ⊆ NIZ₆`.
example {x : ℕ → Bool} (hx : x ∈ zeckAdic) (h7 : x 7 = false) (h6 : x 6 = false)
    (h5 : x 5 = true) (h4 : x 4 = false) (h3 : x 3 = true) (h2 : x 2 = false) :
    x ∈ zeckNIZ 1 6 := by
  have step := zeckNIZ_cylinder_shift (r := 1) (k := 2) le_rfl le_rfl zero_mem_zeckAdic
    cylinder_00_subset
  let y : ℕ → Bool := fun i => decide (i = 3)
  have hy : y ∈ zeckAdic := by
    refine mem_zeckAdic_iff.mpr ⟨rfl, rfl, fun i _ hi => ?_⟩
    simp only [y, decide_eq_false_iff_not, decide_eq_true_eq] at hi ⊢
    omega
  have hC : zeckAdic ∩ {x | x (4 + 1) = false ∧ x 4 = false ∧
      ∀ i, 2 ≤ i → i ≤ 4 - 1 → x i = y i} ⊆ zeckNIZ 1 4 := by
    rintro z ⟨hz, hz5, hz4, hzy⟩
    exact step ⟨hz, hz5, hz4, hzy 3 (by omega) (by omega), hzy 2 (by omega) (by omega),
      fun i hi hi' => by omega⟩
  refine zeckNIZ_cylinder_shift (r := 1) (k := 4) le_rfl (by omega) hy hC
    ⟨hx, h7, h6, h5, h4, fun i hi hi' => ?_⟩
  interval_cases i
  · exact h2
  · exact h3

-- For the shift `r = 2`, the cylinder `C₀₀₀` of order `3` lies in `NIZ₃` (it is the bottom
-- level `v₃ = 0` of the large tower, and `0 + 2 < F₄ = 3`), so the cylinder `C₀₀₁₀₀` of order
-- `5` lies in `NIZ₅`.
example {x : ℕ → Bool} (hx : x ∈ zeckAdic) (h6 : x 6 = false) (h5 : x 5 = false)
    (h4 : x 4 = true) (h3 : x 3 = false) (h2 : x 2 = false) : x ∈ zeckNIZ 2 5 := by
  have hC : zeckAdic ∩ {x | x (3 + 1) = false ∧ x 3 = false ∧
      ∀ i, 2 ≤ i → i ≤ 3 - 1 → x i = (fun _ : ℕ => false) i} ⊆ zeckNIZ 2 3 := by
    rintro z ⟨-, hz4, hz3, hzy⟩
    have v1 : zeckAdicPrefixValue 1 z = 0 := by
      rw [zeckAdicPrefixValue_succ, zeckAdicPrefixValue_zero]
      simp [hzy 2 le_rfl (by omega)]
    have v2 : zeckAdicPrefixValue 2 z = 0 := by
      rw [zeckAdicPrefixValue_succ, v1]
      simp [hz3]
    have v3 : zeckAdicPrefixValue 3 z = 0 := by
      rw [zeckAdicPrefixValue_succ, v2]
      simp [hz4]
    simp only [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub, v2, v3]
    decide
  refine zeckNIZ_cylinder_shift (r := 2) (k := 3) (by omega) (by omega) zero_mem_zeckAdic hC
    ⟨hx, h6, h5, h4, h3, fun i hi hi' => ?_⟩
  interval_cases i
  exact h2

/-- A sequence whose only digit `1` sits at an index `n ≥ 2` is a Zeckendorf-adic integer. -/
private theorem single_mem_zeckAdic {n : ℕ} (hn : 2 ≤ n) :
    (fun i => decide (i = n)) ∈ zeckAdic :=
  mem_zeckAdic_iff.mpr ⟨decide_eq_false_iff_not.2 (by omega),
    decide_eq_false_iff_not.2 (by omega), fun i _ hi => by
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hi ⊢
      omega⟩

-- The hypotheses of `zeckNIZ_leading_zeros` are satisfiable: for the shift `r = 1` the point
-- whose only digit `1` is `x₃` lies in `NIZ₄`, and the name `x₅x₄x₃x₂ = 0010` of its cylinder of
-- order `4` starts with `00`.
example : (fun i => decide (i = 3)) 5 = false ∧ (fun i => decide (i = 3)) 4 = false :=
  zeckNIZ_leading_zeros (r := 1) (k := 4) le_rfl (by omega) (single_mem_zeckAdic (by omega))
    (by
      simp only [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub, zeckAdicPrefixValue_succ 3,
        zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0,
        zeckAdicPrefixValue_zero]
      decide)

-- In set form: the Zeckendorf-adic points of `NIZ_k` lie in the cylinder `x_{k+1} = x_k = 0`.
example {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    zeckAdic ∩ zeckNIZ r k ⊆ {x | x (k + 1) = false ∧ x k = false} :=
  fun _ hx => zeckNIZ_leading_zeros hr hk hx.1 hx.2

-- Whatever the shift `r ≥ 1`, a point whose digit `x₄` is `1` does not lie in `NIZ₄`.
example {r : ℕ} (hr : 1 ≤ r) : (fun i => decide (i = 4)) ∉ zeckNIZ r 4 := fun h =>
  absurd (zeckNIZ_leading_zeros hr (by omega) (single_mem_zeckAdic (by omega)) h).2 (by decide)

-- Whatever the shift `r ≥ 1`, a point whose digit `x₅` is `1` does not lie in `NIZ₄`.
example {r : ℕ} (hr : 1 ≤ r) : (fun i => decide (i = 5)) ∉ zeckNIZ r 4 := fun h =>
  absurd (zeckNIZ_leading_zeros hr (by omega) (single_mem_zeckAdic (by omega)) h).1 (by decide)

-- The point with digits `x₅ = x₃ = 1` lies neither in `NIZ₄` (its digit `x₅` is `1`) nor in
-- `NIZ₅` (its digit `x₅` is `1` again, now in the second leading position), for any `r ≥ 1`.
example {r : ℕ} (hr : 1 ≤ r) :
    (fun i => decide (i = 3 ∨ i = 5)) ∉ zeckNIZ r 4 ∧
      (fun i => decide (i = 3 ∨ i = 5)) ∉ zeckNIZ r 5 := by
  have hx : (fun i => decide (i = 3 ∨ i = 5)) ∈ zeckAdic :=
    mem_zeckAdic_iff.mpr ⟨by decide, by decide, fun i _ hi => by
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hi ⊢
      omega⟩
  exact ⟨fun h => absurd (zeckNIZ_leading_zeros hr (by omega) hx h).1 (by decide),
    fun h => absurd (zeckNIZ_leading_zeros hr (by omega) hx h).2 (by decide)⟩

-- On the digit sequences of natural numbers the odometer is addition: two steps from `i(2)`, the
-- point with the single digit `x₃ = 1`, reach `i(4)`, whose digits `x₄ = x₂ = 1` give `F₄ + F₂`.
example : zeckOdometer^[2] (zeckAdicOfNat 2) = fun i => decide (i = 2 ∨ i = 4) := by
  rw [zeckOdometer_iterate_zeckAdicOfNat]
  funext i
  have h : ([4, 2] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
  have he := zeckAdicOfNat_sum_fib h i
  change zeckAdicOfNat 4 i = decide (i ∈ [4, 2]) at he
  simpa [or_comm] using he

-- The variation `Δ^{(1)}` at the zero sequence is `s(1) - s(0) = 1`.
example : zeckAdicVariation 1 (fun _ => false) = 1 := by
  have h0 : (fun _ : ℕ => false) = zeckAdicOfNat 0 := by
    funext i
    simpa using (zeckAdicOfNat_sum_fib List.IsZeckendorfRep_nil i).symm
  rw [h0, zeckAdicVariation_zeckAdicOfNat]
  decide +kernel

-- For `ℓ = 3`, the shift is `F₃ = 2`: among the `v < F₆ = 8` whose digit sequence lies in `NIZ₄`
-- (these are `v = 1, 2`), the variation is `0` once and `1` once.
example :
    {v | v < 8 ∧ zeckAdicOfNat v ∈ zeckNIZ 2 4 ∧
        zeckAdicVariation 2 (zeckAdicOfNat v) = 0}.ncard = 1 ∧
      {v | v < 8 ∧ zeckAdicOfNat v ∈ zeckNIZ 2 4 ∧
        zeckAdicVariation 2 (zeckAdicOfNat v) = 1}.ncard = 1 :=
  zeckNIZ_fib_variation_order_succ (ℓ := 3) le_rfl

-- For `ℓ = 5`, the shift is `F₅ = 5`: among the `v < F₈ = 21` whose digit sequence lies in
-- `NIZ₆`, the variation is `0` for `F₄ = 3` of them and `1` for `F₃ = 2` of them.
example :
    {v | v < 21 ∧ zeckAdicOfNat v ∈ zeckNIZ 5 6 ∧
        zeckAdicVariation 5 (zeckAdicOfNat v) = 0}.ncard = 3 ∧
      {v | v < 21 ∧ zeckAdicOfNat v ∈ zeckNIZ 5 6 ∧
        zeckAdicVariation 5 (zeckAdicOfNat v) = 1}.ncard = 2 :=
  zeckNIZ_fib_variation_order_succ (ℓ := 5) (by omega)

-- Together the two counts give `F_{ℓ-1} + F_{ℓ-2} = F_ℓ` levels of `NIZ_{ℓ+1}` below `F_{ℓ+3}`.
example {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    {v | v < Nat.fib (ℓ + 3) ∧ zeckAdicOfNat v ∈ zeckNIZ (Nat.fib ℓ) (ℓ + 1) ∧
        zeckAdicVariation (Nat.fib ℓ) (zeckAdicOfNat v) = 0}.ncard +
      {v | v < Nat.fib (ℓ + 3) ∧ zeckAdicOfNat v ∈ zeckNIZ (Nat.fib ℓ) (ℓ + 1) ∧
        zeckAdicVariation (Nat.fib ℓ) (zeckAdicOfNat v) = 1}.ncard = Nat.fib ℓ := by
  obtain ⟨h0, h1⟩ := zeckNIZ_fib_variation_order_succ hℓ
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  rw [h0, h1, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, Nat.fib_add_two,
    Nat.add_comm]

-- At ℓ = 3, compare the terms in the finite representations 0 = 0 and 2 = F₃.
example : zeckAdicVariation 2 (zeckAdicOfNat 0) = 1 := by
  rw [zeckAdicVariation_zeckAdicOfNat]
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
  rw [zeckAdicVariation_zeckAdicOfNat]
  decide +kernel

example : zeckAdicVariation 2 (zeckAdicOfNat 5) = 1 :=
  zeckNIZ_fib_variation_order (ℓ := 3) (by decide) _ ⟨five_mem_zeckAdic, five_mem_niz⟩

-- Use the public digit API so the checks below need no reducibility of the adic embedding.
private theorem ofNat_digit (v i : ℕ) :
    zeckAdicOfNat v i = decide (i ∈ Nat.zeckendorf v) := by
  simpa only [Nat.sum_zeckendorf_fib] using
    zeckAdicOfNat_sum_fib (Nat.isZeckendorfRep_zeckendorf v) i

-- With shift one the boundary representatives are 7 = F₅ + F₃ and 20 = F₇ + F₅ + F₃.
-- Adding one gives the single summands F₆ and F₈, respectively.
example :
    zeckAdicOfNat 7 ∈ zeckNIZ 1 6 ∧ zeckAdicVariation 1 (zeckAdicOfNat 7) = -1 ∧
      zeckAdicOfNat 20 ∈ zeckNIZ 1 8 ∧ zeckAdicVariation 1 (zeckAdicOfNat 20) = -2 := by
  simp_rw [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub, zeckAdicPrefixValue_succ 7,
    zeckAdicPrefixValue_succ 6, zeckAdicPrefixValue_succ 5, zeckAdicPrefixValue_succ 4,
    zeckAdicPrefixValue_succ 3, zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1,
    zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero, ofNat_digit,
    zeckAdicVariation_zeckAdicOfNat]
  decide +kernel

private theorem ncard_bounded (B : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    {v | v < B ∧ P v}.ncard = ((Finset.range B).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

-- With shift four, order 8 has variation -1 at 19 and 20; order 10 has variation -2
-- at 53 and 54. Count each side separately over all its bounded representatives.
example :
    {v | v < 55 ∧ zeckAdicOfNat v ∈ zeckNIZ 4 8 ∧
        zeckAdicVariation 4 (zeckAdicOfNat v) = -1}.ncard = 2 ∧
      {v | v < 144 ∧ zeckAdicOfNat v ∈ zeckNIZ 4 10 ∧
        zeckAdicVariation 4 (zeckAdicOfNat v) = -2}.ncard = 2 := by
  simp_rw [mem_zeckNIZ_iff_prefix_values, Nat.reduceSub, zeckAdicPrefixValue_succ 9,
    zeckAdicPrefixValue_succ 8, zeckAdicPrefixValue_succ 7, zeckAdicPrefixValue_succ 6,
    zeckAdicPrefixValue_succ 5, zeckAdicPrefixValue_succ 4, zeckAdicPrefixValue_succ 3,
    zeckAdicPrefixValue_succ 2, zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0,
    zeckAdicPrefixValue_zero, ofNat_digit, zeckAdicVariation_zeckAdicOfNat, ncard_bounded]
  decide +kernel

-- Public API at the smallest admissible order for the shift four.
example :
    {v | v < 144 ∧ zeckAdicOfNat v ∈ zeckNIZ 4 10 ∧
        zeckAdicVariation 4 (zeckAdicOfNat v) = -2}.ncard =
      {v | v < 55 ∧ zeckAdicOfNat v ∈ zeckNIZ 4 8 ∧
        zeckAdicVariation 4 (zeckAdicOfNat v) = -1}.ncard := by
  simpa only [Nat.reduceAdd, show Nat.fib 12 = 144 by decide, show Nat.fib 10 = 55 by decide,
    show (-1 : ℤ) - 1 = -2 by decide] using
    zeckNIZ_values_shift (r := 4) (ℓ := 4) (k := 8) (by decide) (by decide) (by decide)
      (by decide) (-1)

end ZeckendorfNewInformationZoneTest
