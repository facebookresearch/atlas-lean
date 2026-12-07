/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Sketching.TensorEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Finite tests for gapped subsequence counts and the iid symmetric substitution law -/

namespace Cslib.Bioinformatics.Sketching.TensorEmbedding.Tests

open Finset

-- Enumerating the two positions as the minimum and maximum avoids evaluating a proof
-- of well-foundedness in merge sort. This bridge is proved for every word, not a fixture.
private def lo {n : ℕ} (I : Positions n 2) :=
  I.val.min' (card_pos.mp (by rw [(mem_powersetCard.mp I.property).2]; decide))

private def hi {n : ℕ} (I : Positions n 2) :=
  I.val.max' (card_pos.mp (by rw [(mem_powersetCard.mp I.property).2]; decide))

private theorem count_two {n s : ℕ} (w : Fin n → Fin s) (u : Fin 2 → Fin s) : count w u =
    (univ.filter fun I : Positions n 2 => w (lo I) = u 0 ∧ w (hi I) = u 1).card := by
  unfold count
  congr 1
  apply filter_congr
  intro I _
  have l : positions I 0 = lo I := Finset.orderEmbOfFin_zero _ (by decide)
  have h : positions I 1 = hi I := Finset.orderEmbOfFin_last _ (by decide)
  constructor
  · intro e
    exact ⟨l ▸ congrFun e 0, h ▸ congrFun e 1⟩
  · rintro ⟨e, f⟩
    funext j
    fin_cases j <;> first | exact l.symm ▸ e | exact h.symm ▸ f

private def a : Fin 4 → Fin 2 := ![0, 1, 1, 0]
private def b : Fin 4 → Fin 2 := ![1, 0, 0, 1]

-- Different at every site, but their order-two tensors are identical. The two occurrences
-- of 01 in the first word are distinct position choices, not distinct output words.
private theorem histogram_collision : (∀ i, a i ≠ b i) ∧
    (∀ u : Fin 2 → Fin 2, count a u = count b u) ∧
    count a ![0, 0] = 1 ∧ count a ![0, 1] = 2 ∧ count a ![1, 0] = 2 ∧ count a ![1, 1] = 1 := by
  simp_rw [count_two]
  decide +kernel

private theorem shifted_overlap :
    sameRank (![0, 1] : Fin 2 → Fin 3) ![1, 2] = 0 ∧
      (({0, 1} : Finset (Fin 3)) ∩ {1, 2}).card = 1 := by decide +kernel

private theorem shifted_collision :
    (∑ x : Fin 3 → Fin 2 × Fin 2, wordMass 1 x *
      (if (fun j : Fin 2 => (x j.castSucc).1) = (fun j : Fin 2 => (x j.succ).2)
        then 1 else 0)) = 1 / 4 := by
  let I : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono Fin.castSucc Fin.strictMono_castSucc
  let J : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ
  have k : sameRank I J = 0 := by decide +kernel
  have result := cross_collision (s := 2) (by decide) (⟨1, by simp⟩ : Set.Icc (0 : ℝ) 1) I J
  rw [k] at result
  change (∑ x : Fin 3 → Fin 2 × Fin 2, wordMass 1 x *
    (if (fun j => (x (I j)).1) = (fun j => (x (J j)).2) then 1 else 0)) = _
  norm_num at result ⊢
  exact result

private theorem endpoints : siteMass 1 ((0, 0) : Fin 3 × Fin 3) = 0 ∧
    siteMass 1 ((0, 1) : Fin 3 × Fin 3) = 1 / 6 ∧
    siteMass 0 ((0, 1) : Fin 3 × Fin 3) = 0 := by norm_num [siteMass]

-- Enumerate actual word pairs and use the production count function, independently of every
-- overlap theorem. For the binary alphabet at rate 1/3 a matching site has joint mass 2/6,
-- a differing site 1/6. Clearing 6^3 gives an executable integer calculation.
private def numerator : ℤ :=
  ∑ x : Fin 3 → Fin 2 × Fin 2,
    (∏ i, if (x i).1 = (x i).2 then 2 else 1) * ∑ u : Fin 2 → Fin 2,
      ((count (fun i => (x i).1) u : ℤ) - count (fun i => (x i).2) u) ^ 2

private theorem numerator_value : numerator = 1008 := by
  unfold numerator
  simp_rw [count_two]
  decide +kernel

private theorem actual_expectation : expectedSquaredDistance 3 2 2 (1/3) = 14/3 := by
  have hmass (z : Fin 2 × Fin 2) : siteMass (1/3) z =
      (if z.1 = z.2 then (2 : ℝ) else 1) / 6 := by
    by_cases h : z.1 = z.2 <;> norm_num [siteMass, h]
  have h : (numerator : ℝ) = 1008 := by rw [numerator_value]; norm_num
  unfold numerator at h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_ite, Int.cast_ofNat,
    Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one] at h
  unfold expectedSquaredDistance wordMass
  simp only [hmass, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, squaredDistance,
    div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [h]
  norm_num

private theorem no_positions : expectedSquaredDistance 1 2 2 (1/3) = 0 :=
  expectedSquaredDistance_of_lt (by decide) (by decide) ⟨1/3, by constructor <;> norm_num⟩

private theorem empty_input : expectedSquaredDistance 0 1 3 1 = 0 :=
  expectedSquaredDistance_of_lt (by decide) (by decide) ⟨1, by simp⟩

private theorem first_order : expectedSquaredDistance 5 1 3 1 = 10 := by
  convert expectedSquaredDistance_one 5 (s := 3) (by decide) ⟨1, by simp⟩ using 1
  norm_num

end Cslib.Bioinformatics.Sketching.TensorEmbedding.Tests
