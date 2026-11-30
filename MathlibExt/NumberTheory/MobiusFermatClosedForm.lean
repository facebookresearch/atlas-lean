/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MobiusFermat
import all MathlibExt.NumberTheory.MobiusFermatReduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed forms for the Möbius–Fermat and von Mangoldt–Fermat functions

Proves the general closed forms for the Dirichlet inverse `μ_M` of `fermatUnitFunction` and for
the associated von Mangoldt–Fermat function `Λ_M = μ_M * (u_M · log)` on arbitrary elements
`3 ^ m₁ * 7 ^ m₂ * ∏ (2 ^ n_j - 1) ^ m_j` of the Fermat semigroup (with `n_j ≥ 4`, `n_j ≠ 6`).

## Main results

* `MetaMathlibExt.mobiusFermat_closed_form` (Varona 2026, Theorem 9)
* `MetaMathlibExt.mobiusFermat_three_pow_mul_seven_pow_mul_pow` (Varona 2026, Proposition 8)
* `MetaMathlibExt.vonMangoldtFermat_closed_form` (Varona 2026, Theorem 10)

## Proof outline

Using the unique exponent-vector representation `value : (Index →₀ ℕ) → ℕ` from
`MobiusFermatReduction`, the only nonzero divisors `b ∣ value d` with `fermatUnitFunction b ≠ 0`
are `b = 1`, `b = mersenne i` for `i ∈ d.support`, and (when `2 ≤ d two ∧ 1 ≤ d three`)
`b = 63 = value (base 2 1)`. Summing the recurrence term-by-term at each fixed index `j`
gives `mobiusFermat_closed_form` by strong induction on `d.degree`, and substituting the
logarithmic weight `w b = log b` (with `log 63 = 2 log 3 + log 7`) yields
`vonMangoldtFermat_closed_form` directly.
-/

open ArithmeticFunction Finsupp Finset

namespace MetaMathlibExt
namespace mobiusFermat_closed_form_proof

open mobiusFermat_mul_factorial_eq_squarefree_part

private theorem single_le_of_mem {d : Index →₀ ℕ} {i : Index} (hi : i ∈ d.support) :
    single i 1 ≤ d :=
  Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

private theorem sub_single_add {d : Index →₀ ℕ} {i : Index} (hi : i ∈ d.support) :
    d - single i 1 + single i 1 = d :=
  tsub_add_cancel_of_le (single_le_of_mem hi)

private theorem base21_le {d : Index →₀ ℕ} (h2 : 2 ≤ d two) (h3 : 1 ≤ d three) :
    base 2 1 ≤ d := by
  intro i
  simp only [base, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hi2 : two = i
  · subst hi2
    have h23 : three ≠ two := by decide
    simp [h23, h2]
  · by_cases hi3 : three = i
    · subst hi3
      simp [hi2, h3]
    · simp [hi2, hi3]

private theorem sub_base21_add {d : Index →₀ ℕ} (h2 : 2 ≤ d two) (h3 : 1 ≤ d three) :
    d - base 2 1 + base 2 1 = d :=
  tsub_add_cancel_of_le (base21_le h2 h3)

private theorem degree_sub_single {d : Index →₀ ℕ} {i : Index} (hi : i ∈ d.support) :
    (d - single i 1).degree + 1 = d.degree := by
  simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree (sub_single_add hi)

private theorem degree_sub_base21 {d : Index →₀ ℕ} (h2 : 2 ≤ d two) (h3 : 1 ≤ d three) :
    (d - base 2 1).degree + 3 = d.degree := by
  have hdeg_b : (base 2 1).degree = 3 := by
    simp [base, map_add, Finsupp.degree_single]
  simpa only [map_add, hdeg_b] using congrArg Finsupp.degree (sub_base21_add h2 h3)

private theorem sum_divisors_all {R : Type*} [Semiring R]
    (μ : ArithmeticFunction ℤ) (hμ : μ * fermatUnitFunction = 1)
    (φ : ℤ →+ R) (w : ℕ → R) (d : Index →₀ ℕ) :
    (∑ p ∈ (value d).divisorsAntidiagonal, φ (μ p.1 * fermatUnitFunction p.2) * w p.2) =
      φ (μ (value d)) * w 1 +
        (∑ i ∈ d.support, φ (μ (value (d - single i 1))) * w (mersenne i)) +
        (if 2 ≤ d two ∧ 1 ≤ d three then
          φ (μ (value (d - base 2 1))) * w 63 else 0) := by
  classical
  have h63_val : value (base 2 1) = 63 := by rw [value_base]; decide
  have hu63 : fermatUnitFunction 63 = 1 :=
    fermatUnitFunction_two_pow_sub_one (n := 6) (by decide)
  have hfilter1 : ((value d).divisorsAntidiagonal.filter fun p => p.2 = 1) = {(value d, 1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, ne_eq, Finset.mem_singleton,
      Prod.mk.injEq, value_ne_zero, not_false_eq_true, and_true]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨by simpa using h, rfl⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.2 = 1), hfilter1, Finset.sum_singleton,
    fermatUnitFunction_small_values.1, mul_one]
  set rest := (value d).divisorsAntidiagonal.filter fun p => p.2 ≠ 1
  rw [← Finset.sum_filter_add_sum_filter_not rest (fun p => p.2 = 63)]
  have h63_sum :
      (∑ p ∈ rest.filter (fun p => p.2 = 63), φ (μ p.1 * fermatUnitFunction p.2) * w p.2) =
        if 2 ≤ d two ∧ 1 ≤ d three then φ (μ (value (d - base 2 1))) * w 63 else 0 := by
    by_cases h23 : 2 ≤ d two ∧ 1 ≤ d three
    · have hf63 : rest.filter (fun p => p.2 = 63) = {(value (d - base 2 1), 63)} := by
        ext ⟨a, b⟩
        simp only [rest, Finset.mem_filter, Nat.mem_divisorsAntidiagonal, ne_eq,
          Finset.mem_singleton, Prod.mk.injEq, value_ne_zero, not_false_eq_true, and_true]
        constructor
        · rintro ⟨⟨hprod, _⟩, rfl⟩
          have hmul : value (d - base 2 1) * 63 = value d := by
            rw [← h63_val, ← value_add, sub_base21_add h23.1 h23.2]
          exact ⟨Nat.eq_of_mul_eq_mul_right (by decide : 0 < 63) (hprod.trans hmul.symm), rfl⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨?_, by decide⟩, rfl⟩
          rw [← h63_val, ← value_add, sub_base21_add h23.1 h23.2]
      rw [hf63, Finset.sum_singleton, hu63, mul_one]
      simp only [h23.1, h23.2, and_self, ↓reduceIte]
    · simp only [h23, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
      by_cases hz : μ a * fermatUnitFunction b = 0
      · rw [hz, _root_.map_zero, zero_mul]
      exfalso
      obtain ⟨u, rfl⟩ := inverse_in_range μ hμ (left_ne_zero_of_mul hz)
      simp only [rest, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hab
      rcases hab with ⟨⟨⟨hprod, _⟩, _⟩, rfl⟩
      have heq : u + base 2 1 = d := value_injective (by rw [value_add, h63_val, hprod])
      have htwo : d two = u two + 2 := by rw [← heq]; simp [base]
      have hthree : d three = u three + 1 := by rw [← heq]; simp [base]
      exact h23 ⟨by omega, by omega⟩
  have hsingle_sum :
      (∑ p ∈ rest.filter (fun p => p.2 ≠ 63), φ (μ p.1 * fermatUnitFunction p.2) * w p.2) =
        ∑ i ∈ d.support, φ (μ (value (d - single i 1))) * w (mersenne i) := by
    let e (i : Index) := (value (d - single i 1), mersenne i)
    symm
    apply Finset.sum_of_injOn e
    · intro i _ j _ hij
      have hs : single i 1 = single j 1 := value_injective (by
        simpa only [value_single, pow_one] using congrArg Prod.snd hij)
      simpa using congrArg Finsupp.support hs
    · intro i hi
      have hm : 1 < mersenne i := one_lt_mersenne.mpr i.2.1
      have hne63 : mersenne i ≠ 63 := by
        intro h63
        have h1 : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_two_pow
        have hpow : 2 ^ (i : ℕ) = 2 ^ 6 := by
          change 2 ^ (i : ℕ) - 1 = 63 at h63
          omega
        rcases lt_or_gt_of_ne i.2.2 with hlt | hgt
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
          omega
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
          omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨by simpa only [value_add, value_single, pow_one] using congrArg value (sub_single_add hi),
          value_ne_zero d⟩, hm.ne'⟩, hne63⟩
    · rintro ⟨a, b⟩ hab hout
      by_cases hz : μ a * fermatUnitFunction b = 0
      · rw [hz, _root_.map_zero, zero_mul]
      exfalso
      obtain ⟨u, rfl⟩ := inverse_in_range μ hμ (left_ne_zero_of_mul hz)
      obtain ⟨n, hn, rfl⟩ := unit_index (right_ne_zero_of_mul hz)
      simp only [rest, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hab
      rcases hab with ⟨⟨⟨hprod, _⟩, hne1⟩, hne63⟩
      rcases generator_cases hn with h1 | h6 | ⟨i, hi⟩
      · exact hne1 h1
      · exact hne63 (h6.trans h63_val)
      · have heq : u + single i 1 = d :=
          value_injective (by rw [value_add, value_single, pow_one, ← hi, hprod])
        have his : i ∈ d.support := by rw [← heq]; simp
        exact hout ⟨i, his, by simp [e, ← heq, hi]⟩
    · intro i _
      rw [show fermatUnitFunction (e i).2 = 1 from
        fermatUnitFunction_two_pow_sub_one (le_trans (by decide) i.2.1), mul_one]
  rw [h63_sum, hsingle_sum, add_assoc]
  ring_nf
  abel

private noncomputable def tailFact (d : Index →₀ ℕ) : ℚ :=
  d.prod fun i m => if i = two ∨ i = three then 1 else (m.factorial : ℚ)

private theorem tailFact_pos (d : Index →₀ ℕ) : 0 < tailFact d := by
  unfold tailFact Finsupp.prod
  refine Finset.prod_pos fun i _ => ?_
  dsimp only
  split_ifs
  · exact zero_lt_one
  · exact_mod_cast Nat.factorial_pos _

private theorem tailFact_sub_two (d : Index →₀ ℕ) : tailFact (d - single two 1) = tailFact d := by
  classical
  unfold tailFact
  rw [Finsupp.prod_of_support_subset _ (s := d.support) (Finsupp.support_mono tsub_le_self) _
        (by intro i _; split_ifs <;> simp),
      Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = two ∨ i = three
  · simp [hi]
  · push Not at hi
    simp [hi.1, hi.2, Finsupp.tsub_apply]

private theorem tailFact_sub_three (d : Index →₀ ℕ) :
    tailFact (d - single three 1) = tailFact d := by
  classical
  unfold tailFact
  rw [Finsupp.prod_of_support_subset _ (s := d.support) (Finsupp.support_mono tsub_le_self) _
        (by intro i _; split_ifs <;> simp),
      Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = two ∨ i = three
  · simp [hi]
  · push Not at hi
    simp [hi.1, hi.2, Finsupp.tsub_apply]

private theorem tailFact_sub_base21 (d : Index →₀ ℕ) :
    tailFact (d - base 2 1) = tailFact d := by
  classical
  unfold tailFact
  rw [Finsupp.prod_of_support_subset _ (s := d.support) (Finsupp.support_mono tsub_le_self) _
        (by intro i _; split_ifs <;> simp),
      Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = two ∨ i = three
  · simp [hi]
  · push Not at hi
    simp [hi.1, hi.2, base, Finsupp.tsub_apply, Finsupp.add_apply]

private theorem tailFact_sub_other {d : Index →₀ ℕ} {i : Index}
    (hi : i ∈ d.support) (h2 : i ≠ two) (h3 : i ≠ three) :
    tailFact d = (d i : ℚ) * tailFact (d - single i 1) := by
  classical
  unfold tailFact
  rw [Finsupp.prod_of_support_subset _ (s := d.support) (Finsupp.support_mono tsub_le_self) _
        (by intro k _; split_ifs <;> simp),
      Finsupp.prod, ← Finset.mul_prod_erase d.support _ hi,
      ← Finset.mul_prod_erase d.support _ hi]
  have hrest :
      (∏ k ∈ d.support.erase i, if k = two ∨ k = three then (1 : ℚ) else ((d k).factorial : ℚ)) =
      (∏ k ∈ d.support.erase i,
        if k = two ∨ k = three then (1 : ℚ) else (((d - single i (1 : ℕ)) k).factorial : ℚ)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    simp [Finsupp.tsub_apply, hki]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [h2, h3, or_self, ↓reduceIte, Finsupp.tsub_apply, Finsupp.single_eq_same]
  have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hfac : (d i).factorial = d i * (d i - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hdi]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hdi]
  exact_mod_cast hfac

private noncomputable def term (d : Index →₀ ℕ) (j : ℕ) : ℚ :=
  if 2 * j ≤ d two ∧ j ≤ d three then
    ((d.degree - 2 * j).factorial : ℚ) /
      (((d two - 2 * j).factorial : ℚ) * ((d three - j).factorial : ℚ) *
        (j.factorial : ℚ) * tailFact d)
  else 0

private noncomputable def subTerm (d : Index →₀ ℕ) (j : ℕ) : ℚ :=
  if 2 * j ≤ d two ∧ j ≤ d three then
    ((d.degree - 2 * j - 1).factorial : ℚ) /
      (((d two - 2 * j).factorial : ℚ) * ((d three - j).factorial : ℚ) *
        (j.factorial : ℚ) * tailFact d)
  else 0

private theorem two_mul_le_degree_of_valid {d : Index →₀ ℕ} {j : ℕ}
    (h2 : 2 * j ≤ d two) (h3 : j ≤ d three) : 2 * j + j ≤ d.degree := by
  have h23 : two ≠ three := by decide
  have hsub : ({two, three} : Finset Index) ⊆ d.support ∪ {two, three} := Finset.subset_union_right
  have hsum : d.degree = ∑ i ∈ d.support ∪ {two, three}, d i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (s₁ := d.support) Finset.subset_union_left fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi
  have hle : ∑ i ∈ ({two, three} : Finset Index), d i ≤ d.degree := by
    rw [hsum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair h23] at hle
  omega

private theorem term_eq_mul_subTerm {d : Index →₀ ℕ} (hd : d ≠ 0) {j : ℕ}
    (h2 : 2 * j ≤ d two) (h3 : j ≤ d three) :
    term d j = ((d.degree - 2 * j : ℕ) : ℚ) * subTerm d j := by
  have hdeg0 : 1 ≤ d.degree := Nat.one_le_iff_ne_zero.mpr (fun h =>
    hd ((Finsupp.degree_eq_zero_iff d).mp h))
  have h3j := two_mul_le_degree_of_valid h2 h3
  have hpos : 1 ≤ d.degree - 2 * j := by omega
  have hfac : (d.degree - 2 * j).factorial =
      (d.degree - 2 * j) * (d.degree - 2 * j - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hpos]
  simp only [term, subTerm, h2, h3, and_self, ↓reduceIte]
  rw [hfac, Nat.cast_mul, mul_div_assoc]

private theorem term_sub_two {d : Index →₀ ℕ} (htwo : two ∈ d.support) {j : ℕ}
    (h2 : 2 * j ≤ d two) (h3 : j ≤ d three) :
    term (d - single two 1) j = ((d two - 2 * j : ℕ) : ℚ) * subTerm d j := by
  have hd2 : (d - single two (1 : ℕ)) two = d two - 1 := by simp [Finsupp.tsub_apply]
  have hd3 : (d - single two (1 : ℕ)) three = d three := by simp [Finsupp.tsub_apply]
  have hdeg : (d - single two (1 : ℕ)).degree = d.degree - 1 :=
    Nat.eq_sub_of_add_eq (degree_sub_single htwo)
  by_cases heq : 2 * j = d two
  · have hd2_pos : 1 ≤ d two := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp htwo)
    have hnot : ¬ (d two ≤ d two - 1) := by omega
    simp only [term, hd2, hd3, heq, hnot, false_and, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
      zero_mul]
  · have hlt : 2 * j < d two := by omega
    have hv1 : 2 * j ≤ d two - 1 := by omega
    simp only [term, subTerm, hd2, hd3, hdeg, hv1, h2, h3, and_self, ↓reduceIte, tailFact_sub_two]
    have hsub1 : d.degree - 1 - 2 * j = d.degree - 2 * j - 1 := by omega
    have hsub2 : d two - 1 - 2 * j = d two - 2 * j - 1 := by omega
    have hpos : 1 ≤ d two - 2 * j := by omega
    have hfac : (d two - 2 * j).factorial =
        (d two - 2 * j) * (d two - 2 * j - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hpos]
    rw [hsub1, hsub2, hfac, Nat.cast_mul]
    have hne : ((d two - 2 * j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show d two - 2 * j ≠ 0 by omega)
    have htpos := (tailFact_pos d).ne'
    have hf1 : ((d two - 2 * j - 1).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    have hf2 : ((d three - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf3 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp

private theorem term_sub_three {d : Index →₀ ℕ} (hthree : three ∈ d.support) {j : ℕ}
    (h2 : 2 * j ≤ d two) (h3 : j ≤ d three) :
    term (d - single three 1) j = ((d three - j : ℕ) : ℚ) * subTerm d j := by
  have hd2 : (d - single three (1 : ℕ)) two = d two := by simp [Finsupp.tsub_apply]
  have hd3 : (d - single three (1 : ℕ)) three = d three - 1 := by simp [Finsupp.tsub_apply]
  have hdeg : (d - single three (1 : ℕ)).degree = d.degree - 1 :=
    Nat.eq_sub_of_add_eq (degree_sub_single hthree)
  by_cases heq : j = d three
  · have hd3_pos : 1 ≤ d three := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hthree)
    have hnot : ¬ (d three ≤ d three - 1) := by omega
    simp only [term, hd2, hd3, heq, hnot, and_false, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
      zero_mul]
  · have hlt : j < d three := by omega
    have hv2 : j ≤ d three - 1 := by omega
    simp only [term, subTerm, hd2, hd3, hdeg, hv2, h2, h3, and_self, ↓reduceIte, tailFact_sub_three]
    have hsub1 : d.degree - 1 - 2 * j = d.degree - 2 * j - 1 := by omega
    have hsub3 : d three - 1 - j = d three - j - 1 := by omega
    have hpos : 1 ≤ d three - j := by omega
    have hfac : (d three - j).factorial =
        (d three - j) * (d three - j - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hpos]
    rw [hsub1, hsub3, hfac, Nat.cast_mul]
    have hne : ((d three - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show d three - j ≠ 0 by omega)
    have htpos := (tailFact_pos d).ne'
    have hf1 : ((d two - 2 * j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf2 : ((d three - j - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf3 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp

private theorem term_sub_other {d : Index →₀ ℕ} {i : Index}
    (hi : i ∈ d.support) (h2i : i ≠ two) (h3i : i ≠ three) {j : ℕ}
    (h2 : 2 * j ≤ d two) (h3 : j ≤ d three) :
    term (d - single i 1) j = (d i : ℚ) * subTerm d j := by
  have hd2 : (d - single i (1 : ℕ)) two = d two := by simp [Finsupp.tsub_apply, h2i]
  have hd3 : (d - single i (1 : ℕ)) three = d three := by simp [Finsupp.tsub_apply, h3i]
  have hdeg : (d - single i (1 : ℕ)).degree = d.degree - 1 :=
    Nat.eq_sub_of_add_eq (degree_sub_single hi)
  simp only [term, subTerm, hd2, hd3, hdeg, h2, h3, and_self, ↓reduceIte]
  have hsub1 : d.degree - 1 - 2 * j = d.degree - 2 * j - 1 := by omega
  rw [hsub1, tailFact_sub_other hi h2i h3i]
  have hne : (d i : ℚ) ≠ 0 := by exact_mod_cast (Finsupp.mem_support_iff.mp hi)
  have htpos := (tailFact_pos (d - single i 1)).ne'
  have hf1 : ((d two - 2 * j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((d three - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

private theorem term_sub_base21 {d : Index →₀ ℕ} (hd2 : 2 ≤ d two) (hd3 : 1 ≤ d three) {j : ℕ}
    (hj1 : 1 ≤ j) (h2 : 2 * j ≤ d two) (h3 : j ≤ d three) :
    term (d - base 2 1) (j - 1) = (j : ℚ) * subTerm d j := by
  have hsub2 : (d - base 2 1) two = d two - 2 := by
    simp [base, Finsupp.tsub_apply, Finsupp.add_apply]
  have hsub3 : (d - base 2 1) three = d three - 1 := by
    simp [base, Finsupp.tsub_apply, Finsupp.add_apply]
  have hdeg : (d - base 2 1).degree = d.degree - 3 :=
    Nat.eq_sub_of_add_eq (degree_sub_base21 hd2 hd3)
  have hv1 : 2 * (j - 1) ≤ d two - 2 := by omega
  have hv2 : j - 1 ≤ d three - 1 := by omega
  simp only [term, subTerm, hsub2, hsub3, hdeg, hv1, hv2, h2, h3, and_self, ↓reduceIte,
    tailFact_sub_base21]
  have he1 : d.degree - 3 - 2 * (j - 1) = d.degree - 2 * j - 1 := by omega
  have he2 : d two - 2 - 2 * (j - 1) = d two - 2 * j := by omega
  have he3 : d three - 1 - (j - 1) = d three - j := by omega
  have hfac : j.factorial = j * (j - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hj1]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hj1]
  rw [he1, he2, he3, hfac, Nat.cast_mul]
  have hne : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have htpos := (tailFact_pos d).ne'
  have hf1 : ((d two - 2 * j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((d three - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : ((j - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

private theorem sum_term_eq_range (d : Index →₀ ℕ) {M : ℕ}
    (hM : min (d two / 2) (d three) ≤ M) :
    ∑ j ∈ Finset.range (min (d two / 2) (d three) + 1), term d j =
      ∑ j ∈ Finset.range (M + 1), term d j := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hnot : ¬ (2 * j ≤ d two ∧ j ≤ d three) := by omega
  simp [term, hnot]

private theorem sum_term_shift (d : Index →₀ ℕ) (hd2 : 2 ≤ d two) (hd3 : 1 ≤ d three) :
    ∑ j ∈ Finset.range (min ((d - base 2 1) two / 2) ((d - base 2 1) three) + 1),
        term (d - base 2 1) j =
      ∑ j ∈ Finset.range (min (d two / 2) (d three) + 1),
        if 1 ≤ j then term (d - base 2 1) (j - 1) else 0 := by
  have hsub2 : (d - base 2 1) two = d two - 2 := by
    simp [base, Finsupp.tsub_apply, Finsupp.add_apply]
  have hsub3 : (d - base 2 1) three = d three - 1 := by
    simp [base, Finsupp.tsub_apply, Finsupp.add_apply]
  have hK : min (d two / 2) (d three) =
      min ((d - base 2 1) two / 2) ((d - base 2 1) three) + 1 := by
    rw [hsub2, hsub3]; omega
  symm
  rw [hK, Finset.sum_range_succ']
  simp

private theorem closed_form_on_index (μ : ArithmeticFunction ℤ) (hμ : μ * fermatUnitFunction = 1)
    (d : Index →₀ ℕ) :
    (μ (value d) : ℚ) = (-1 : ℚ) ^ d.degree *
      ∑ j ∈ Finset.range (min (d two / 2) (d three) + 1), term d j := by
  classical
  by_cases hz : d = 0
  · subst d
    simp [term, tailFact, (mobiusFermat_one_and_vanishing μ hμ).1]
  have hv : value d ≠ 1 := fun h => hz (value_injective (h.trans value_zero.symm))
  have hdeg_pos : 1 ≤ d.degree :=
    Nat.one_le_iff_ne_zero.mpr (fun h => hz ((Finsupp.degree_eq_zero_iff d).mp h))
  have hconv := sum_divisors_all μ hμ (Int.castRingHom ℚ).toAddMonoidHom (fun _ => (1 : ℚ)) d
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, eq_intCast, mul_one] at hconv
  have hconv0 :
      (∑ p ∈ (value d).divisorsAntidiagonal, ((μ p.1 * fermatUnitFunction p.2 : ℤ) : ℚ)) = 0 := by
    rw [← Int.cast_sum]
    have hZ : ∑ p ∈ (value d).divisorsAntidiagonal, μ p.1 * fermatUnitFunction p.2 = 0 := by
      rw [← ArithmeticFunction.mul_apply, hμ, ArithmeticFunction.one_apply]
      simp only [hv, ↓reduceIte]
    simp [hZ]
  rw [hconv0] at hconv
  have hμ_eq : (μ (value d) : ℚ) =
      -(∑ i ∈ d.support, (μ (value (d - single i 1)) : ℚ)) -
        (if 2 ≤ d two ∧ 1 ≤ d three then (μ (value (d - base 2 1)) : ℚ) else 0) := by
    linarith
  set K := min (d two / 2) (d three)
  have hsum_single :
      ∑ i ∈ d.support, (μ (value (d - single i 1)) : ℚ) =
        (-1 : ℚ) ^ (d.degree - 1) *
          ∑ j ∈ Finset.range (K + 1), ∑ i ∈ d.support, term (d - single i 1) j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdeg_i : (d - single i 1).degree < d.degree := by
      have := degree_sub_single hi; omega
    have ih := closed_form_on_index μ hμ (d - single i 1)
    have hdeg_eq : (d - single i 1).degree = d.degree - 1 :=
      Nat.eq_sub_of_add_eq (degree_sub_single hi)
    have hle_K : min ((d - single i (1 : ℕ)) two / 2) ((d - single i (1 : ℕ)) three) ≤ K := by
      have hle : d - single i (1 : ℕ) ≤ d := tsub_le_self
      have h2 := hle two
      have h3 := hle three
      omega
    rw [ih, hdeg_eq, sum_term_eq_range (d - single i 1) hle_K]
  have hterm63 :
      (if 2 ≤ d two ∧ 1 ≤ d three then (μ (value (d - base 2 1)) : ℚ) else 0) =
        (-1 : ℚ) ^ (d.degree - 1) *
          ∑ j ∈ Finset.range (K + 1),
            if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then term (d - base 2 1) (j - 1) else 0 := by
    by_cases h23 : 2 ≤ d two ∧ 1 ≤ d three
    · have hdeg_b : (d - base 2 1).degree < d.degree := by
        have := degree_sub_base21 h23.1 h23.2; omega
      have ih := closed_form_on_index μ hμ (d - base 2 1)
      have hdeg_eq : (d - base 2 1).degree = d.degree - 3 :=
        Nat.eq_sub_of_add_eq (degree_sub_base21 h23.1 h23.2)
      have hdeg3 : 3 ≤ d.degree := by
        have := degree_sub_base21 h23.1 h23.2; omega
      have hpow : (-1 : ℚ) ^ (d.degree - 3) = (-1 : ℚ) ^ (d.degree - 1) := by
        have : d.degree - 1 = (d.degree - 3) + 2 := by omega
        rw [this, pow_add]; norm_num
      simp only [h23.1, h23.2, and_self, ↓reduceIte]
      rw [ih, hdeg_eq, hpow, sum_term_shift d h23.1 h23.2]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    · simp only [h23, ↓reduceIte]
      have hzero : ∀ j ∈ Finset.range (K + 1),
          (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then term (d - base 2 1) (j - 1) else 0) = 0 := by
        intro j _
        have : ¬ (2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j) := fun ⟨a, b, _⟩ => h23 ⟨a, b⟩
        simp only [this, ↓reduceIte]
      rw [Finset.sum_eq_zero hzero, mul_zero]
  have hpointwise : ∀ j ∈ Finset.range (K + 1),
      (∑ i ∈ d.support, term (d - single i 1) j) +
        (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then term (d - base 2 1) (j - 1) else 0) =
      term d j := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : 2 * j ≤ d two := by omega
    have h3 : j ≤ d three := by omega
    have hsum_i : ∑ i ∈ d.support, term (d - single i 1) j =
        (∑ i ∈ d.support,
          ((if i = two then d two - 2 * j else if i = three then d three - j else d i : ℕ) : ℚ)) *
          subTerm d j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hi2 : i = two
      · subst hi2; simp [term_sub_two hi h2 h3]
      · by_cases hi3 : i = three
        · subst hi3; simp [hi2, term_sub_three hi h2 h3]
        · simp [hi2, hi3, term_sub_other hi hi2 hi3 h2 h3]
    have h63_j :
        (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then term (d - base 2 1) (j - 1) else 0) =
          (j : ℚ) * subTerm d j := by
      by_cases hj1 : 1 ≤ j
      · have hd2 : 2 ≤ d two := by omega
        have hd3 : 1 ≤ d three := by omega
        simp only [hd2, hd3, hj1, and_self, ↓reduceIte]
        exact term_sub_base21 hd2 hd3 hj1 h2 h3
      · have hj0 : j = 0 := by omega
        subst hj0; simp
    rw [hsum_i, h63_j, ← add_mul, term_eq_mul_subTerm hz h2 h3]
    congr 1
    -- Show the natural-number coefficients sum to `d.degree - 2 * j`
    have hnat : (∑ i ∈ d.support,
          (if i = two then d two - 2 * j else if i = three then d three - j else d i)) + j =
        d.degree - 2 * j := by
      have hadd : (∑ i ∈ d.support,
            (if i = two then d two - 2 * j else if i = three then d three - j else d i)) +
          3 * j = d.degree := by
        have htwo_add : (if two ∈ d.support then 2 * j else 0) = 2 * j := by
          by_cases ht : two ∈ d.support
          · simp only [ht, ↓reduceIte]
          · have : d two = 0 := Finsupp.notMem_support_iff.mp ht
            simp only [ht, ↓reduceIte]; omega
        have hthree_add : (if three ∈ d.support then j else 0) = j := by
          by_cases ht : three ∈ d.support
          · simp only [ht, ↓reduceIte]
          · have : d three = 0 := Finsupp.notMem_support_iff.mp ht
            simp only [ht, ↓reduceIte]; omega
        have hcorr : ∑ i ∈ d.support,
            (if i = two then 2 * j else if i = three then j else 0) = 3 * j := by
          have h23 : two ≠ three := by decide
          have hsplit : ∀ i ∈ d.support,
              (if i = two then 2 * j else if i = three then j else 0) =
                (if i = two then 2 * j else 0) + (if i = three then j else 0) := by
            intro i _
            by_cases h1 : i = two
            · subst h1; simp [h23]
            · simp [h1]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', htwo_add, hthree_add]
          omega
        rw [← hcorr, ← Finset.sum_add_distrib, Finsupp.degree_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i = two
        · subst h1; simp; omega
        · by_cases h2' : i = three
          · subst h2'; simp [h1]; omega
          · simp [h1, h2']
      omega
    exact_mod_cast hnat
  rw [hμ_eq, hsum_single, hterm63]
  have hneg : -((-1 : ℚ) ^ (d.degree - 1)) = (-1 : ℚ) ^ d.degree := by
    conv_rhs => rw [← Nat.sub_add_cancel hdeg_pos, pow_succ]
    ring
  calc -((-1 : ℚ) ^ (d.degree - 1) *
          ∑ j ∈ Finset.range (K + 1), ∑ i ∈ d.support, term (d - single i 1) j) -
        (-1 : ℚ) ^ (d.degree - 1) *
          ∑ j ∈ Finset.range (K + 1),
            (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then term (d - base 2 1) (j - 1) else 0)
      = (-((-1 : ℚ) ^ (d.degree - 1))) *
          ∑ j ∈ Finset.range (K + 1),
            ((∑ i ∈ d.support, term (d - single i 1) j) +
              (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then term (d - base 2 1) (j - 1) else 0)) := by
        rw [Finset.sum_add_distrib]; ring
    _ = (-1 : ℚ) ^ d.degree * ∑ j ∈ Finset.range (K + 1), term d j := by
        rw [hneg, Finset.sum_congr rfl hpointwise]
termination_by d.degree
decreasing_by all_goals omega

private theorem log_value (d : Index →₀ ℕ) :
    Real.log (value d : ℕ) = ∑ i ∈ d.support, (d i : ℝ) * Real.log (mersenne i) := by
  rw [value, Nat.cast_finsuppProd]
  simp_rw [Finsupp.prod, Nat.cast_pow, Real.log_prod
    (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (gen_pos i).ne')), Real.log_pow]

private theorem vonMangoldt_on_index (μ : ArithmeticFunction ℤ) (hμ : μ * fermatUnitFunction = 1)
    (d : Index →₀ ℕ) :
    ((μ : ArithmeticFunction ℝ) * (fermatUnitFunction : ArithmeticFunction ℝ).pmul log)
        (value d) =
      (-1 : ℝ) ^ (d.degree - 1) *
        (∑ j ∈ Finset.range (min (d two / 2) (d three) + 1), (subTerm d j : ℝ)) *
        Real.log (value d : ℕ) := by
  classical
  by_cases hz : d = 0
  · subst d
    simp [value_zero, ArithmeticFunction.mul_apply, ArithmeticFunction.pmul_apply]
  have hdeg_pos : 1 ≤ d.degree :=
    Nat.one_le_iff_ne_zero.mpr (fun h => hz ((Finsupp.degree_eq_zero_iff d).mp h))
  have hconv := sum_divisors_all μ hμ (Int.castRingHom ℝ).toAddMonoidHom
    (fun b => Real.log (b : ℕ)) d
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, eq_intCast, Nat.cast_one,
    Real.log_one, mul_zero, zero_add] at hconv
  have hlhs :
      ((μ : ArithmeticFunction ℝ) * (fermatUnitFunction : ArithmeticFunction ℝ).pmul log)
          (value d) =
        ∑ p ∈ (value d).divisorsAntidiagonal,
          ((μ p.1 * fermatUnitFunction p.2 : ℤ) : ℝ) * Real.log (p.2 : ℕ) := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply, mul_assoc]
  rw [hlhs, hconv]
  set K := min (d two / 2) (d three)
  have hcast_μ : ∀ e : Index →₀ ℕ,
      ((μ (value e) : ℤ) : ℝ) = (-1 : ℝ) ^ e.degree *
        ∑ j ∈ Finset.range (min (e two / 2) (e three) + 1), (term e j : ℝ) := by
    intro e
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (closed_form_on_index μ hμ e)
    simpa [Rat.cast_sum] using hq
  have hsum_single :
      ∑ i ∈ d.support, ((μ (value (d - single i 1)) : ℤ) : ℝ) * Real.log (mersenne i) =
        (-1 : ℝ) ^ (d.degree - 1) *
          ∑ j ∈ Finset.range (K + 1),
            ∑ i ∈ d.support, (term (d - single i 1) j : ℝ) * Real.log (mersenne i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdeg_eq : (d - single i 1).degree = d.degree - 1 :=
      Nat.eq_sub_of_add_eq (degree_sub_single hi)
    have hle_K : min ((d - single i (1 : ℕ)) two / 2) ((d - single i (1 : ℕ)) three) ≤ K := by
      have hle : d - single i (1 : ℕ) ≤ d := tsub_le_self
      have h2 := hle two
      have h3 := hle three
      omega
    rw [hcast_μ (d - single i 1), hdeg_eq,
      ← Rat.cast_sum, sum_term_eq_range (d - single i 1) hle_K, Rat.cast_sum,
      mul_assoc, Finset.sum_mul]
  have hterm63 :
      (if 2 ≤ d two ∧ 1 ≤ d three then
          ((μ (value (d - base 2 1)) : ℤ) : ℝ) * Real.log (63 : ℕ) else 0) =
        (-1 : ℝ) ^ (d.degree - 1) *
          ∑ j ∈ Finset.range (K + 1),
            if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then
              (term (d - base 2 1) (j - 1) : ℝ) * Real.log (63 : ℕ)
            else 0 := by
    by_cases h23 : 2 ≤ d two ∧ 1 ≤ d three
    · have hdeg_eq : (d - base 2 1).degree = d.degree - 3 :=
        Nat.eq_sub_of_add_eq (degree_sub_base21 h23.1 h23.2)
      have hdeg3 : 3 ≤ d.degree := by
        have := degree_sub_base21 h23.1 h23.2; omega
      have hpow : (-1 : ℝ) ^ (d.degree - 3) = (-1 : ℝ) ^ (d.degree - 1) := by
        have : d.degree - 1 = (d.degree - 3) + 2 := by omega
        rw [this, pow_add]; norm_num
      simp only [h23.1, h23.2, and_self, ↓reduceIte]
      rw [hcast_μ (d - base 2 1), hdeg_eq, hpow,
        ← Rat.cast_sum, sum_term_shift d h23.1 h23.2, Rat.cast_sum,
        mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj1 : 1 ≤ j
      · simp [hj1]
      · simp [hj1]
    · simp only [h23, ↓reduceIte]
      have hzero : ∀ j ∈ Finset.range (K + 1),
          (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then
            (term (d - base 2 1) (j - 1) : ℝ) * Real.log (63 : ℕ) else 0) = 0 := by
        intro j _
        have : ¬ (2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j) := fun ⟨a, b, _⟩ => h23 ⟨a, b⟩
        simp only [this, ↓reduceIte]
      rw [Finset.sum_eq_zero hzero, mul_zero]
  have hlog63 : Real.log ((63 : ℕ) : ℝ) =
      2 * Real.log (mersenne two : ℝ) + Real.log (mersenne three : ℝ) := by
    have h63 : ((63 : ℕ) : ℝ) = (3 : ℝ) ^ 2 * 7 := by norm_num
    have hm2 : mersenne two = 3 := by decide
    have hm3 : mersenne three = 7 := by decide
    rw [h63, hm2, hm3, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have hpointwise : ∀ j ∈ Finset.range (K + 1),
      (∑ i ∈ d.support, (term (d - single i 1) j : ℝ) * Real.log (mersenne i)) +
        (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then
          (term (d - base 2 1) (j - 1) : ℝ) * Real.log (63 : ℕ) else 0) =
      (subTerm d j : ℝ) * Real.log (value d : ℕ) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : 2 * j ≤ d two := by omega
    have h3 : j ≤ d three := by omega
    have hsum_i :
        ∑ i ∈ d.support, (term (d - single i 1) j : ℝ) * Real.log (mersenne i) =
          (subTerm d j : ℝ) *
            ∑ i ∈ d.support,
              ((if i = two then d two - 2 * j
                else if i = three then d three - j else d i : ℕ) : ℝ) *
              Real.log (mersenne i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hi2 : i = two
      · subst hi2
        have hq := congrArg (fun x : ℚ => (x : ℝ)) (term_sub_two hi h2 h3)
        simp only [Rat.cast_mul, Rat.cast_natCast] at hq
        simp only [↓reduceIte, hq]; ring
      · by_cases hi3 : i = three
        · subst hi3
          have hq := congrArg (fun x : ℚ => (x : ℝ)) (term_sub_three hi h2 h3)
          simp only [Rat.cast_mul, Rat.cast_natCast] at hq
          simp only [hi2, ↓reduceIte, hq]; ring
        · have hq := congrArg (fun x : ℚ => (x : ℝ)) (term_sub_other hi hi2 hi3 h2 h3)
          simp only [Rat.cast_mul, Rat.cast_natCast] at hq
          simp only [hi2, hi3, ↓reduceIte, hq]; ring
    have h63_j :
        (if 2 ≤ d two ∧ 1 ≤ d three ∧ 1 ≤ j then
          (term (d - base 2 1) (j - 1) : ℝ) * Real.log (63 : ℕ) else 0) =
          (subTerm d j : ℝ) * ((j : ℝ) * Real.log (63 : ℕ)) := by
      by_cases hj1 : 1 ≤ j
      · have hd2 : 2 ≤ d two := by omega
        have hd3 : 1 ≤ d three := by omega
        have hq := congrArg (fun x : ℚ => (x : ℝ)) (term_sub_base21 hd2 hd3 hj1 h2 h3)
        simp only [Rat.cast_mul, Rat.cast_natCast] at hq
        simp only [hd2, hd3, hj1, and_self, ↓reduceIte]
        rw [hq]; ring
      · have hj0 : j = 0 := by omega
        subst hj0; simp
    rw [hsum_i, h63_j, ← mul_add, log_value d]
    congr 1
    have htwo_add : (if two ∈ d.support then (2 * j : ℝ) * Real.log (mersenne two) else 0) =
        (2 * j : ℝ) * Real.log (mersenne two) := by
      by_cases ht : two ∈ d.support
      · simp only [ht, ↓reduceIte]
      · have : d two = 0 := Finsupp.notMem_support_iff.mp ht
        have hj0 : j = 0 := by omega
        subst hj0; simp
    have hthree_add : (if three ∈ d.support then (j : ℝ) * Real.log (mersenne three) else 0) =
        (j : ℝ) * Real.log (mersenne three) := by
      by_cases ht : three ∈ d.support
      · simp only [ht, ↓reduceIte]
      · have : d three = 0 := Finsupp.notMem_support_iff.mp ht
        have hj0 : j = 0 := by omega
        subst hj0; simp
    have hcorr : ∑ i ∈ d.support,
        (if i = two then (2 * j : ℝ) * Real.log (mersenne two)
          else if i = three then (j : ℝ) * Real.log (mersenne three) else 0) =
        (j : ℝ) * Real.log (63 : ℕ) := by
      have h23 : two ≠ three := by decide
      have hsplit : ∀ i ∈ d.support,
          (if i = two then (2 * j : ℝ) * Real.log (mersenne two)
            else if i = three then (j : ℝ) * Real.log (mersenne three) else 0) =
          (if i = two then (2 * j : ℝ) * Real.log (mersenne two) else 0) +
            (if i = three then (j : ℝ) * Real.log (mersenne three) else 0) := by
        intro i _
        by_cases h1 : i = two
        · subst h1; simp [h23]
        · simp [h1]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', htwo_add, hthree_add, hlog63]
      ring
    rw [← hcorr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i = two
    · subst h1
      simp only [↓reduceIte, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · by_cases h2' : i = three
      · subst h2'
        simp only [h1, ↓reduceIte, Nat.cast_sub h3]
        ring
      · simp [h1, h2']
  rw [hsum_single, hterm63, ← mul_add, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hpointwise, ← Finset.sum_mul, mul_assoc]

private noncomputable def buildIndex (m₁ m₂ : ℕ) (f : ℕ →₀ ℕ) : Index →₀ ℕ :=
  base m₁ m₂ + f.subtypeDomain fun n => 2 ≤ n ∧ n ≠ 6

private theorem buildIndex_two {m₁ m₂ : ℕ} {f : ℕ →₀ ℕ}
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) : buildIndex m₁ m₂ f two = m₁ := by
  have hf2 : f 2 = 0 := by
    by_contra h
    have := (hf 2 (Finsupp.mem_support_iff.mpr h)).1
    omega
  simp [buildIndex, base, hf2]

private theorem buildIndex_three {m₁ m₂ : ℕ} {f : ℕ →₀ ℕ}
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) : buildIndex m₁ m₂ f three = m₂ := by
  have hf3 : f 3 = 0 := by
    by_contra h
    have := (hf 3 (Finsupp.mem_support_iff.mpr h)).1
    omega
  simp [buildIndex, base, hf3]

private theorem buildIndex_value {m₁ m₂ : ℕ} {f : ℕ →₀ ℕ}
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) :
    value (buildIndex m₁ m₂ f) = 3 ^ m₁ * 7 ^ m₂ * f.prod fun n m => (2 ^ n - 1) ^ m := by
  have hf2 : ∀ n ∈ f.support, 2 ≤ n ∧ n ≠ 6 := fun n hn =>
    ⟨le_trans (by decide) (hf n hn).1, (hf n hn).2⟩
  rw [buildIndex, value_add, value_base]
  congr 1
  simpa only [value, mersenne] using
    Finsupp.prod_subtypeDomain_index (h := fun (n m : ℕ) => (2 ^ n - 1) ^ m) hf2

private theorem buildIndex_degree {m₁ m₂ : ℕ} {f : ℕ →₀ ℕ}
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) :
    (buildIndex m₁ m₂ f).degree = m₁ + m₂ + f.sum fun _ m => m := by
  have hf2 : ∀ n ∈ f.support, 2 ≤ n ∧ n ≠ 6 := fun n hn =>
    ⟨le_trans (by decide) (hf n hn).1, (hf n hn).2⟩
  rw [buildIndex, map_add, show (base m₁ m₂).degree = m₁ + m₂ by
    simp [base, map_add, Finsupp.degree_single]]
  congr 1
  exact Finsupp.sum_subtypeDomain_index (h := fun _ m => m) hf2

private theorem buildIndex_tailFact {m₁ m₂ : ℕ} {f : ℕ →₀ ℕ}
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) :
    tailFact (buildIndex m₁ m₂ f) = f.prod fun _ m => (m.factorial : ℚ) := by
  classical
  have hf2 : ∀ n ∈ f.support, 2 ≤ n ∧ n ≠ 6 := fun n hn =>
    ⟨le_trans (by decide) (hf n hn).1, (hf n hn).2⟩
  set g := f.subtypeDomain fun n => 2 ≤ n ∧ n ≠ 6
  have hg_disj : ∀ i ∈ g.support, i ≠ two ∧ i ≠ three := by
    intro i hi
    have hfi : f i.val ≠ 0 := by simpa [g] using Finsupp.mem_support_iff.mp hi
    have h4 : 4 ≤ i.val := (hf i.val (Finsupp.mem_support_iff.mpr hfi)).1
    have h2v : two.val = 2 := rfl
    have h3v : three.val = 3 := rfl
    constructor
    · intro h; subst h; omega
    · intro h; subst h; omega
  have hsub : g.support ⊆ (buildIndex m₁ m₂ f).support := by
    intro i hi
    have hval : buildIndex m₁ m₂ f i = g i := by
      have hne := hg_disj i hi
      simp [buildIndex, base, g, Ne.symm hne.1, Ne.symm hne.2]
    rw [Finsupp.mem_support_iff, hval]
    exact Finsupp.mem_support_iff.mp hi
  unfold tailFact
  rw [Finsupp.prod]
  have htrim :
      (∏ i ∈ (buildIndex m₁ m₂ f).support,
          if i = two ∨ i = three then (1 : ℚ) else ((buildIndex m₁ m₂ f i).factorial : ℚ)) =
        ∏ i ∈ g.support, ((g i).factorial : ℚ) := by
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne := hg_disj i hi
      simp [buildIndex, base, g, hne.1, hne.2]
    · intro i hi hng
      by_cases h23 : i = two ∨ i = three
      · simp [h23]
      · push Not at h23
        have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hng
        simp [buildIndex, base, g, h23.1, h23.2, hgi]
  rw [htrim]
  exact Finsupp.prod_subtypeDomain_index (h := fun (_ m : ℕ) => (m.factorial : ℚ)) hf2

end mobiusFermat_closed_form_proof

open mobiusFermat_closed_form_proof

@[expose] public section

/-- **Closed form of the Möbius–Fermat function.** Let $u_M$ be the Fermat unit function
and let $\mu_M$ be an integer-valued arithmetic function with $\mu_M * u_M = \varepsilon$, where
$*$ is Dirichlet convolution and $\varepsilon$ is its identity, with $\varepsilon(1) = 1$ and
$\varepsilon(l) = 0$ for $l \ne 1$; thus $\mu_M$ is the Dirichlet inverse of $u_M$, the
Möbius–Fermat function.
Let $m_1, m_2 \ge 0$ be integers, let $n_3, \dots, n_k$ be finitely many (possibly no) distinct
integers with $n_j \ge 4$ and $n_j \ne 6$, let $m_3, \dots, m_k \ge 1$ be integers, and put
$l = 3^{m_1} 7^{m_2} \prod_{j=3}^{k} (2^{n_j} - 1)^{m_j}$ and
$r = m_1 + m_2 + m_3 + \dots + m_k$. Then, as rational numbers,
$$\mu_M(l) = (-1)^r \sum_{j=0}^{\min(\lfloor m_1/2 \rfloor, m_2)}
\frac{(r - 2j)!}{(m_1 - 2j)! \, (m_2 - j)! \, j! \, m_3! \cdots m_k!}.$$

Source: J. L. Varona, *The Möbius and the von Mangoldt-type Functions of the Fermat Zeta
Function*, INTEGERS 26 (2026), Article A106, Theorem 9. -/
public theorem mobiusFermat_closed_form (μ : ArithmeticFunction ℤ)
    (hμ : μ * fermatUnitFunction = 1) (m₁ m₂ : ℕ) (f : ℕ →₀ ℕ)
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) :
    (μ (3 ^ m₁ * 7 ^ m₂ * f.prod fun n m => (2 ^ n - 1) ^ m) : ℚ) =
      (-1) ^ (m₁ + m₂ + f.sum fun _ m => m) *
        ∑ j ∈ Finset.range (min (m₁ / 2) m₂ + 1),
          ((m₁ + m₂ + (f.sum fun _ m => m) - 2 * j).factorial : ℚ) /
            ((m₁ - 2 * j).factorial * (m₂ - j).factorial * j.factorial *
              f.prod fun _ m => (m.factorial : ℚ)) := by
  have h := closed_form_on_index μ hμ (buildIndex m₁ m₂ f)
  rw [buildIndex_value hf, buildIndex_degree hf, buildIndex_two hf, buildIndex_three hf] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjK : j ≤ min (m₁ / 2) m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2 : 2 * j ≤ m₁ := by omega
  have h3 : j ≤ m₂ := by omega
  simp only [term, buildIndex_two hf, buildIndex_three hf, buildIndex_degree hf,
    buildIndex_tailFact hf, h2, h3, and_self, ↓reduceIte]

/-- **The Möbius–Fermat function at $3^m 7^n q^k$.** Let $u_M$ be the Fermat unit function
and let $\mu_M$ be an integer-valued arithmetic function with $\mu_M * u_M = \varepsilon$, where
$*$ is Dirichlet convolution and $\varepsilon$ is its identity, with $\varepsilon(1) = 1$ and
$\varepsilon(l) = 0$ for $l \ne 1$; thus $\mu_M$ is the Dirichlet inverse of $u_M$, the
Möbius–Fermat function.
Let $t \ge 4$ be an integer with $t \ne 6$ and put $q = 2^t - 1$. Then for all integers
$m, n, k \ge 0$, as rational numbers,
$$\mu_M(3^m 7^n q^k) = (-1)^{m+n+k} \sum_{j=0}^{\min(\lfloor m/2 \rfloor, n)}
\frac{(m + n - 2j + k)!}{(m - 2j)! \, (n - j)! \, j! \, k!}.$$

The conditions on $t$ exclude $q = 1, 3, 7, 63$.

Source: J. L. Varona, *The Möbius and the von Mangoldt-type Functions of the Fermat Zeta
Function*, INTEGERS 26 (2026), Article A106, Proposition 8. -/
public theorem mobiusFermat_three_pow_mul_seven_pow_mul_pow (μ : ArithmeticFunction ℤ)
    (hμ : μ * fermatUnitFunction = 1) {t : ℕ} (ht : 4 ≤ t) (ht6 : t ≠ 6) (m n k : ℕ) :
    (μ (3 ^ m * 7 ^ n * (2 ^ t - 1) ^ k) : ℚ) = (-1) ^ (m + n + k) *
      ∑ j ∈ Finset.range (min (m / 2) n + 1),
        ((m + n - 2 * j + k).factorial : ℚ) /
          ((m - 2 * j).factorial * (n - j).factorial * j.factorial * k.factorial) := by
  have h := mobiusFermat_closed_form μ hμ m n (Finsupp.single t k) fun r hr => by
    have hrt : r = t := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
    subst hrt; exact ⟨ht, ht6⟩
  have hp1 : ((Finsupp.single t k).prod fun n m => (2 ^ n - 1) ^ m) = (2 ^ t - 1) ^ k :=
    Finsupp.prod_single_index (pow_zero _)
  have hp2 : ((Finsupp.single t k).prod fun _ m => (m.factorial : ℚ)) = (k.factorial : ℚ) :=
    Finsupp.prod_single_index (by simp)
  have hs1 : ((Finsupp.single t k).sum fun _ m => m) = k := Finsupp.sum_single_index rfl
  rw [hp1, hp2, hs1] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjK : j ≤ min (m / 2) n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have heq : m + n + k - 2 * j = m + n - 2 * j + k := by omega
  rw [heq]

/-- **Closed form of the von Mangoldt–Fermat function.** Let $u_M$ be the Fermat unit function
and let $\mu_M$ be an integer-valued arithmetic function with $\mu_M * u_M = \varepsilon$, where
$*$ is Dirichlet convolution and $\varepsilon$ is its identity, with $\varepsilon(1) = 1$ and
$\varepsilon(l) = 0$ for $l \ne 1$; thus $\mu_M$ is the Dirichlet inverse of $u_M$, the
Möbius–Fermat function.
Let $\Lambda_M = \mu_M * u_M'$, computed with real values, where
$u_M'(l) = u_M(l) \log l$.
Let $m_1, m_2 \ge 0$ be integers, let $n_3, \dots, n_k$ be finitely many (possibly no) distinct
integers with $n_j \ge 4$ and $n_j \ne 6$, let $m_3, \dots, m_k \ge 1$ be integers, and put
$l = 3^{m_1} 7^{m_2} \prod_{j=3}^{k} (2^{n_j} - 1)^{m_j}$ and
$r = m_1 + m_2 + m_3 + \dots + m_k$. Then
$$\Lambda_M(l) = (-1)^{r-1} \Big(\sum_{j=0}^{\min(\lfloor m_1/2 \rfloor, m_2)}
\frac{(r - 2j - 1)!}{(m_1 - 2j)! \, (m_2 - j)! \, j! \, m_3! \cdots m_k!}\Big) \log l.$$
When $r = 0$, that is $l = 1$, both sides are $0$: on the right, $r - 1$ and $r - 2j - 1$ are
read as $0$ and $\log 1 = 0$.

Source: J. L. Varona, *The Möbius and the von Mangoldt-type Functions of the Fermat Zeta
Function*, INTEGERS 26 (2026), Article A106, Theorem 10. -/
public theorem vonMangoldtFermat_closed_form (μ : ArithmeticFunction ℤ)
    (hμ : μ * fermatUnitFunction = 1) (m₁ m₂ : ℕ) (f : ℕ →₀ ℕ)
    (hf : ∀ n ∈ f.support, 4 ≤ n ∧ n ≠ 6) :
    ((μ : ArithmeticFunction ℝ) * (fermatUnitFunction : ArithmeticFunction ℝ).pmul log)
        (3 ^ m₁ * 7 ^ m₂ * f.prod fun n m => (2 ^ n - 1) ^ m) =
      (-1) ^ (m₁ + m₂ + (f.sum fun _ m => m) - 1) *
        (∑ j ∈ Finset.range (min (m₁ / 2) m₂ + 1),
          ((m₁ + m₂ + (f.sum fun _ m => m) - 2 * j - 1).factorial : ℝ) /
            ((m₁ - 2 * j).factorial * (m₂ - j).factorial * j.factorial *
              f.prod fun _ m => (m.factorial : ℝ))) *
        Real.log (3 ^ m₁ * 7 ^ m₂ * f.prod fun n m => (2 ^ n - 1) ^ m : ℕ) := by
  have h := vonMangoldt_on_index μ hμ (buildIndex m₁ m₂ f)
  rw [buildIndex_value hf, buildIndex_degree hf, buildIndex_two hf, buildIndex_three hf] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjK : j ≤ min (m₁ / 2) m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2 : 2 * j ≤ m₁ := by omega
  have h3 : j ≤ m₂ := by omega
  simp only [subTerm, buildIndex_two hf, buildIndex_three hf, buildIndex_degree hf,
    buildIndex_tailFact hf, h2, h3, and_self, ↓reduceIte, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Finsupp.prod, Rat.cast_prod]

end

end MetaMathlibExt
