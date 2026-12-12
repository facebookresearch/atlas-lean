/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-!
# Local swap inequality at a maximum Nash welfare allocation

For finite agents and indivisible goods with additive nonnegative valuations, an
allocation maximizing Nash welfare with every agent positive satisfies the local
swap inequality: moving any good `g` from agent `j` to a distinct agent `i`
cannot increase the product of their values. The main result is
`localSwap_inequality_of_isMaxNashWelfare`, which also gives the expanded form
and the ratio bound when both `v j g` and the value remaining for `j` are
positive.

## References

* I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang,
  *The Unreasonable Fairness of Maximum Nash Welfare*, ACM Transactions
  on Economics and Computation 7(3) (2019); EC 2016.
-/

open scoped Classical in
/-- **Local swap inequality at a maximum Nash welfare allocation.** For finite agents and
indivisible goods with additive nonnegative valuations, suppose `A` maximizes Nash welfare
and every agent has positive bundle value. Transferring any good `g` from agent `j` to a
distinct agent `i` cannot increase the product of their values. The expanded inequality
also holds, and the ratio bound holds when both `v j g` and the value remaining for `j`
are positive. When the remaining value is zero, the product inequality still holds;
no ratio bound is asserted.

With every agent positive, the refined `IsMaxNashWelfare` rule agrees with maximizing
`nashWelfare`, the full product of bundle values.

Source: I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang,
*The Unreasonable Fairness of Maximum Nash Welfare*, ACM Transactions on Economics
and Computation 7(3) (2019); EC 2016. -/
theorem localSwap_inequality_of_isMaxNashWelfare
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι)
    (hv : ∀ i g, 0 ≤ v i g) (hA : IsMaxNashWelfare v A)
    (hpos : ∀ i, 0 < value v A i)
    (i j : ι) (hij : i ≠ j) (g : γ) (hg : g ∈ bundle A j) :
    (value v A i + v i g) * (value v A j - v j g) ≤ value v A i * value v A j ∧
      v i g * (value v A j - v j g) ≤ value v A i * v j g ∧
      (0 < v j g → 0 < value v A j - v j g →
        v i g / v j g ≤ value v A i / (value v A j - v j g)) := by
  have hAg : A g = j := (Finset.mem_filter.mp hg).2
  -- The allocation obtained by moving `g` from `j` to `i`.
  set B : γ → ι := Function.update A g i with hBdef
  -- Bundles, hence values, under `B` agree with `A` away from `i` and `j`.
  have hBk : ∀ k, k ≠ i → k ≠ j → value v B k = value v A k := by
    intro k hki hkj
    have hBund : bundle B k = bundle A k := by
      ext g'
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : g' = g
      · subst h
        rw [hBdef, Function.update_self, hAg]
        simp [Ne.symm hki, Ne.symm hkj]
      · rw [hBdef, Function.update_of_ne h]
    unfold value
    rw [hBund]
  -- Agent `i` gains exactly `v i g`.
  have hVi : value v B i = value v A i + v i g := by
    have hgAi : g ∉ bundle A i := by
      intro hcon
      have hcon' := (Finset.mem_filter.mp hcon).2
      rw [hAg] at hcon'
      exact hij hcon'.symm
    have hBundBi : bundle B i = insert g (bundle A i) := by
      ext g'
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      by_cases h : g' = g
      · subst h
        rw [hBdef, Function.update_self]
        simp
      · rw [hBdef, Function.update_of_ne h]
        simp [h]
    unfold value bundleValue
    rw [hBundBi, Finset.sum_insert hgAi]
    exact add_comm _ _
  -- Agent `j` loses exactly `v j g`.
  have hVj : value v B j = value v A j - v j g := by
    have hBundBj : bundle B j = (bundle A j).erase g := by
      ext g'
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      by_cases h : g' = g
      · subst h
        rw [hBdef, Function.update_self]
        simp [hij]
      · rw [hBdef, Function.update_of_ne h]
        simp [h]
    have he := Finset.add_sum_erase (bundle A j) (v j) hg
    unfold value bundleValue
    rw [hBundBj]
    linarith [he]
  by_cases hrem0 : value v A j - v j g = 0
  · -- If nothing of value remains for `j`, the product bounds hold trivially.
    refine ⟨?_, ?_, ?_⟩
    · rw [hrem0, mul_zero]
      exact mul_nonneg (hpos i).le (hpos j).le
    · rw [hrem0, mul_zero]
      exact mul_nonneg (hpos i).le (hv j g)
    · intro _ hrem
      rw [hrem0] at hrem
      exact absurd hrem (lt_irrefl 0)
  · -- Otherwise every agent stays positive under `B`, so optimality applies.
    have hBjnn : 0 ≤ value v B j := by
      unfold value bundleValue
      exact Finset.sum_nonneg (fun g' _ => hv j g')
    have hrempos : 0 < value v A j - v j g := by
      have hnn : 0 ≤ value v A j - v j g := by
        rw [← hVj]
        exact hBjnn
      exact lt_of_le_of_ne hnn (Ne.symm hrem0)
    have hBall : ∀ k, 0 < value v B k := by
      intro k
      by_cases hki : k = i
      · subst k
        rw [hVi]
        exact lt_of_lt_of_le (hpos i) (le_add_of_nonneg_right (hv i g))
      · by_cases hkj : k = j
        · subst k
          rw [hVj]
          exact hrempos
        · rw [hBk k hki hkj]
          exact hpos k
    have hcard : (positiveAgents v B).card = (positiveAgents v A).card := by
      have hBA : positiveAgents v B = Finset.univ :=
        Finset.eq_univ_of_forall
          (fun k => (mem_positiveAgents v B k).mpr (hBall k))
      have hAA : positiveAgents v A = Finset.univ :=
        Finset.eq_univ_of_forall
          (fun k => (mem_positiveAgents v A k).mpr (hpos k))
      rw [hBA, hAA]
    have hle : positiveWelfare v B ≤ positiveWelfare v A := (hA B).2 hcard
    rw [positiveWelfare_eq_nashWelfare v B hBall,
      positiveWelfare_eq_nashWelfare v A hpos] at hle
    have hji : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hsplitA : value v A i *
          (value v A j * ∏ k ∈ (Finset.univ.erase i).erase j, value v A k)
        = nashWelfare v A := by
      unfold nashWelfare
      rw [Finset.mul_prod_erase _ _ hji,
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hsplitB : value v B i *
          (value v B j * ∏ k ∈ (Finset.univ.erase i).erase j, value v B k)
        = nashWelfare v B := by
      unfold nashWelfare
      rw [Finset.mul_prod_erase _ _ hji,
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hRest : ∏ k ∈ (Finset.univ.erase i).erase j, value v B k
        = ∏ k ∈ (Finset.univ.erase i).erase j, value v A k := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_erase.mp hk
      have hk'' := Finset.mem_erase.mp hk'.2
      exact hBk k hk''.1 hk'.1
    rw [← hsplitA, ← hsplitB, hRest] at hle
    have hRpos : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, value v A k :=
      Finset.prod_pos (fun k _ => hpos k)
    simp only [← mul_assoc] at hle
    have hcan : value v B i * value v B j ≤ value v A i * value v A j :=
      le_of_mul_le_mul_right hle hRpos
    have h1 : (value v A i + v i g) * (value v A j - v j g)
        ≤ value v A i * value v A j := by
      rw [← hVi, ← hVj]
      exact hcan
    have h2 : v i g * (value v A j - v j g) ≤ value v A i * v j g := by
      linarith [h1]
    refine ⟨h1, h2, ?_⟩
    intro hjd hrem
    rw [div_le_div_iff₀ hjd hrem]
    exact h2

end

end MathlibExt.GameTheory.FairDivision.Indivisible
