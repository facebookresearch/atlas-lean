/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.LocalSwapInequality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Ineq

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.LocalSwapInequality

@[expose] public section

/-!
# Tests for the local swap inequality

Two agents and three goods with strictly positive valuations, where giving
goods `0` and `1` to agent `0` and good `2` to agent `1` maximizes Nash
welfare. The tests apply `localSwap_inequality_of_isMaxNashWelfare` both
with a positive remainder (the ratio bound is nontrivial) and with a zero
remainder (only the product bounds apply), and evaluate both sides
numerically.

## References

* I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang,
  *The Unreasonable Fairness of Maximum Nash Welfare*, ACM Transactions
  on Economics and Computation 7(3) (2019); EC 2016.
-/

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Test valuations: agent `0` values every good at `1`; agent `1` values
good `2` at `3` and the rest at `1`. -/
def exV : Fin 2 → Fin 3 → ℝ :=
  fun i g => if i = 0 then 1 else if g = 2 then 3 else 1

/-- Test allocation: goods `0` and `1` to agent `0`, good `2` to agent `1`. -/
def exA : Fin 3 → Fin 2 :=
  fun g => if g = 2 then 1 else 0

private theorem m10 : (1 : Fin 2) ≠ 0 := by decide
private theorem m01 : (0 : Fin 2) ≠ 1 := by decide
private theorem n02 : (0 : Fin 3) ≠ 2 := by decide
private theorem n12 : (1 : Fin 3) ≠ 2 := by decide

private theorem e00 : exV 0 0 = 1 := by simp [exV]
private theorem e01 : exV 0 1 = 1 := by simp [exV]
private theorem e02 : exV 0 2 = 1 := by simp [exV]
private theorem e10 : exV 1 0 = 1 := by simp [exV, n02]
private theorem e11 : exV 1 1 = 1 := by simp [exV, n12]
private theorem e12 : exV 1 2 = 3 := by simp [exV]

private theorem bA0 : bundle exA 0 = {0, 1} := by decide
private theorem bA1 : bundle exA 1 = {2} := by decide

private theorem vA0 : value exV exA 0 = 2 := by
  unfold value bundleValue
  rw [bA0, Finset.sum_insert (show (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) from by decide),
    Finset.sum_singleton, e00, e01]
  norm_num

private theorem vA1 : value exV exA 1 = 3 := by
  unfold value bundleValue
  rw [bA1, Finset.sum_singleton, e12]

private theorem hA0 : 0 < value exV exA 0 := by rw [vA0]; norm_num
private theorem hA1 : 0 < value exV exA 1 := by rw [vA1]; norm_num

private theorem exV_nonneg : ∀ k g, 0 ≤ exV k g := by
  intro k g
  fin_cases k <;> fin_cases g <;> simp only [exV] <;> norm_num

private theorem exA_pos : ∀ k, 0 < value exV exA k := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  intro k
  rcases h01 k with rfl | rfl
  · rw [vA0]
    norm_num
  · rw [vA1]
    norm_num

private theorem g0_mem : (0 : Fin 3) ∈ bundle exA 0 := by rw [bA0]; decide
private theorem g2_mem : (2 : Fin 3) ∈ bundle exA 1 := by rw [bA1]; decide

private theorem exA_max : IsMaxNashWelfare exV exA := by
  have hcardA : (positiveAgents exV exA).card = 2 := by
    have hPA : positiveAgents exV exA = Finset.univ :=
      Finset.eq_univ_of_forall (fun k => by
        fin_cases k <;> simp [mem_positiveAgents, hA0, hA1])
    rw [hPA, Finset.card_univ, Fintype.card_fin]
  intro B
  constructor
  · rw [hcardA]
    calc (positiveAgents exV B).card ≤ Fintype.card (Fin 2) :=
          Finset.card_le_univ _
      _ = 2 := Fintype.card_fin 2
  · intro _
    have hval : ∀ k, value exV B k
        = (if B 0 = k then exV k 0 else 0) + (if B 1 = k then exV k 1 else 0) +
          (if B 2 = k then exV k 2 else 0) := by
      intro k
      unfold value bundleValue bundle
      rw [Finset.sum_filter]
      rw [Fin.sum_univ_three]
    have hwA : positiveWelfare exV exA = 6 := by
      have hPA : positiveAgents exV exA = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hA0, hA1])
      unfold positiveWelfare
      rw [hPA, Fin.prod_univ_two, vA0, vA1]
      norm_num
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    rcases h01 (B 0) with h0 | h0 <;> rcases h01 (B 1) with h1 | h1 <;>
      rcases h01 (B 2) with h2 | h2
    · -- All goods to agent `0`: agent `1` is empty.
      have hv0 : value exV B 0 = 3 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, e00, e01, e02]
        norm_num
      have hv1 : value exV B 1 = 0 := by
        rw [hval]
        simp only [h0, h1, h2, m01, ite_false]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hz1 : ¬ 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = {0} := by
        ext k
        fin_cases k <;> simp [mem_positiveAgents, hp0, hz1]
      have hw : positiveWelfare exV B = value exV B 0 := by
        unfold positiveWelfare
        rw [hPB, Finset.prod_singleton]
      rw [hw, hv0, hwA]
      norm_num
    · -- `B = exA`.
      have hv0 : value exV B 0 = 2 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, m10, ite_false,
          e00, e01]
        norm_num
      have hv1 : value exV B 1 = 3 := by
        rw [hval]
        simp only [h0, h1, h2, m01, ite_false, ite_true, e12]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hp0, hp1])
      have hw : positiveWelfare exV B = value exV B 0 * value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Fin.prod_univ_two]
      rw [hw, hv0, hv1, hwA]
      norm_num
    · -- Agent `0` gets goods `0` and `2`; agent `1` gets good `1`.
      have hv0 : value exV B 0 = 2 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, m10, ite_false,
          e00, e02]
        norm_num
      have hv1 : value exV B 1 = 1 := by
        rw [hval]
        simp only [h0, h1, h2, m01, ite_false, ite_true, e11]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hp0, hp1])
      have hw : positiveWelfare exV B = value exV B 0 * value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Fin.prod_univ_two]
      rw [hw, hv0, hv1, hwA]
      norm_num
    · -- Agent `0` gets good `0`; agent `1` gets goods `1` and `2`.
      have hv0 : value exV B 0 = 1 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, m10, ite_false, e00]
        norm_num
      have hv1 : value exV B 1 = 4 := by
        rw [hval]
        simp only [h0, h1, h2, m01, ite_false, ite_true, e11,
          e12]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hp0, hp1])
      have hw : positiveWelfare exV B = value exV B 0 * value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Fin.prod_univ_two]
      rw [hw, hv0, hv1, hwA]
      norm_num
    · -- Agent `0` gets goods `1` and `2`; agent `1` gets good `0`.
      have hv0 : value exV B 0 = 2 := by
        rw [hval]
        simp only [h0, h1, h2, m10, ite_false, ite_true, e01,
          e02]
        norm_num
      have hv1 : value exV B 1 = 1 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, m01, ite_false, e10]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hp0, hp1])
      have hw : positiveWelfare exV B = value exV B 0 * value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Fin.prod_univ_two]
      rw [hw, hv0, hv1, hwA]
      norm_num
    · -- Agent `0` gets good `1`; agent `1` gets goods `0` and `2`.
      have hv0 : value exV B 0 = 1 := by
        rw [hval]
        simp only [h0, h1, h2, m10, ite_false, ite_true, e01]
        norm_num
      have hv1 : value exV B 1 = 4 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, m01, ite_false, e10,
          e12]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hp0, hp1])
      have hw : positiveWelfare exV B = value exV B 0 * value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Fin.prod_univ_two]
      rw [hw, hv0, hv1, hwA]
      norm_num
    · -- Agent `0` gets good `2`; agent `1` gets goods `0` and `1`.
      have hv0 : value exV B 0 = 1 := by
        rw [hval]
        simp only [h0, h1, h2, m10, ite_false, ite_true, e02]
        norm_num
      have hv1 : value exV B 1 = 2 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, m01, ite_false, e10,
          e11]
        norm_num
      have hp0 : 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = Finset.univ :=
        Finset.eq_univ_of_forall (fun k => by
          fin_cases k <;> simp [mem_positiveAgents, hp0, hp1])
      have hw : positiveWelfare exV B = value exV B 0 * value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Fin.prod_univ_two]
      rw [hw, hv0, hv1, hwA]
      norm_num
    · -- All goods to agent `1`: agent `0` is empty.
      have hv0 : value exV B 0 = 0 := by
        rw [hval]
        simp only [h0, h1, h2, m10, ite_false]
        norm_num
      have hv1 : value exV B 1 = 5 := by
        rw [hval]
        simp only [h0, h1, h2, ite_true, e10, e11, e12]
        norm_num
      have hz0 : ¬ 0 < value exV B 0 := by rw [hv0]; norm_num
      have hp1 : 0 < value exV B 1 := by rw [hv1]; norm_num
      have hPB : positiveAgents exV B = {1} := by
        ext k
        fin_cases k <;> simp [mem_positiveAgents, hz0, hp1]
      have hw : positiveWelfare exV B = value exV B 1 := by
        unfold positiveWelfare
        rw [hPB, Finset.prod_singleton]
      rw [hw, hv1, hwA]
      norm_num

theorem swap_pos_remainder :
    (value exV exA 1 + exV 1 0) * (value exV exA 0 - exV 0 0)
        ≤ value exV exA 1 * value exV exA 0 ∧
      exV 1 0 * (value exV exA 0 - exV 0 0)
        ≤ value exV exA 1 * exV 0 0 ∧
      (0 < exV 0 0 → 0 < value exV exA 0 - exV 0 0 →
        exV 1 0 / exV 0 0 ≤ value exV exA 1 / (value exV exA 0 - exV 0 0)) :=
  localSwap_inequality_of_isMaxNashWelfare exV exA exV_nonneg exA_max exA_pos
    1 0 m10 0 g0_mem

theorem swap_zero_remainder :
    (value exV exA 0 + exV 0 2) * (value exV exA 1 - exV 1 2)
        ≤ value exV exA 0 * value exV exA 1 ∧
      exV 0 2 * (value exV exA 1 - exV 1 2)
        ≤ value exV exA 0 * exV 1 2 ∧
      (0 < exV 1 2 → 0 < value exV exA 1 - exV 1 2 →
        exV 0 2 / exV 1 2 ≤ value exV exA 0 / (value exV exA 1 - exV 1 2)) :=
  localSwap_inequality_of_isMaxNashWelfare exV exA exV_nonneg exA_max exA_pos
    0 1 m01 2 g2_mem

-- Both sides of the positive-remainder instance evaluate numerically.
example : (value exV exA 1 + exV 1 0) * (value exV exA 0 - exV 0 0) = 4 ∧
    value exV exA 1 * value exV exA 0 = 6 := by
  rw [vA1, e10, vA0, e00]
  norm_num

-- The positive-remainder ratio bound is `1 ≤ 3`.
example : exV 1 0 / exV 0 0 = 1 ∧
    value exV exA 1 / (value exV exA 0 - exV 0 0) = 3 := by
  rw [e10, e00, vA1, vA0]
  norm_num

-- The zero-remainder instance has a vanishing swapped factor.
example : value exV exA 1 - exV 1 2 = 0 ∧
    (value exV exA 0 + exV 0 2) * (value exV exA 1 - exV 1 2) = 0 := by
  rw [vA1, e12, vA0, e02]
  norm_num

end

end MathlibExtTest.GameTheory.LocalSwapInequality
