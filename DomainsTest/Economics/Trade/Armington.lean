/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.Armington
import Mathlib.Tactic

/-!
# Tests for the Armington model

Two countries with `σ = 2`, labor endowments `L`, unit wages and the trade cost `t ≥ 1` between
them: each price index is `t / (t + 1)`, so is each domestic expenditure share, and the real income
of country `j` is `Lⱼ (t + 1) / t`. With unit endowments, lowering the trade cost from `2` to `1`
moves the domestic share from `2/3` to `1/2` and raises real income by the factor
`(1/2 ÷ 2/3)^(1/(1-2)) = 4/3`. Doubling `L₀` instead doubles country `0`'s real income and leaves
its domestic share unchanged, so the welfare formula needs `L₀` unchanged.
-/

namespace DomainsTest.Economics.Trade.Armington

open Domains.Economics.Trade.Armington

-- The state with given endowments, wages and trade costs, whose other variables are given by trade
-- balance and the formulas for the price indices and the imports.
noncomputable def mkState {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 1 < σ) (L w : ι → ℝ)
    (τ : ι → ι → ℝ) (hL : ∀ i, 0 < L i) (hw : ∀ i, 0 < w i) (hτ : ∀ i j, 1 ≤ τ i j) :
    State ι σ where
  one_lt_sigma := hσ
  L := L
  w := w
  τ := τ
  Y j := w j * L j
  P j := (∑ i, (w i * τ i j) ^ (1 - σ)) ^ (1 / (1 - σ))
  X i j := (w i * τ i j / (∑ k, (w k * τ k j) ^ (1 - σ)) ^ (1 / (1 - σ))) ^ (1 - σ) * (w j * L j)
  L_pos := hL
  w_pos := hw
  one_le_τ := hτ
  P_eq _ := rfl
  X_eq _ _ := rfl
  Y_eq _ := rfl

-- Two countries with `σ = 2`, endowments `L`, unit wages and the trade cost `t` between them.
noncomputable def twoCountry (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t) :
    State (Fin 2) 2 :=
  mkState one_lt_two L (fun _ => 1) (fun i j => if i = j then 1 else t) hL (fun _ => one_pos)
    (fun i j => by split_ifs <;> linarith)

theorem twoCountry_w (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t) (i : Fin 2) :
    (twoCountry L hL t ht).w i = 1 := rfl

theorem twoCountry_τ_self (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t) (j : Fin 2) :
    (twoCountry L hL t ht).τ j j = 1 := by
  simp [twoCountry, mkState]

theorem twoCountry_Y (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t) (j : Fin 2) :
    (twoCountry L hL t ht).Y j = L j := by
  simp [twoCountry, mkState]

theorem rpow_one_sub_two (x : ℝ) : x ^ ((1 : ℝ) - 2) = x⁻¹ := by
  norm_num [Real.rpow_neg_one]

theorem one_div_one_sub_two : (1 : ℝ) / (1 - 2) = -1 := by norm_num

theorem twoCountry_P (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t) (j : Fin 2) :
    (twoCountry L hL t ht).P j = t / (t + 1) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h : ∀ x : ℝ, 0 < x → (1 + x⁻¹) ^ ((1 : ℝ) / (1 - 2)) = x / (x + 1) := fun x hx => by
    rw [one_div_one_sub_two, Real.rpow_neg_one]
    field_simp
  fin_cases j
  · simp only [twoCountry, mkState, Fin.sum_univ_two, rpow_one_sub_two]
    simpa using h t ht0
  · simp only [twoCountry, mkState, Fin.sum_univ_two, rpow_one_sub_two]
    simpa [add_comm] using h t ht0

theorem twoCountry_expenditureShare (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t)
    (j : Fin 2) : (twoCountry L hL t ht).expenditureShare j j = t / (t + 1) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h := (twoCountry L hL t ht).expenditureShare_self_rpow j
  rw [one_div_one_sub_two, Real.rpow_neg_one, twoCountry_P, twoCountry_w, twoCountry_τ_self,
    one_mul] at h
  rw [← inv_inv ((twoCountry L hL t ht).expenditureShare j j), h]
  field_simp

theorem twoCountry_realIncome (L : Fin 2 → ℝ) (hL : ∀ i, 0 < L i) (t : ℝ) (ht : 1 ≤ t)
    (j : Fin 2) : (twoCountry L hL t ht).realIncome j = L j * (t + 1) / t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [State.realIncome, MathlibExt.Economics.Macro.NominalRealDeflator.realValue, twoCountry_P,
    twoCountry_Y]
  field_simp

-- Lowering the trade cost from `2` to `1` raises real income by the factor `4/3`.
example : (twoCountry (fun _ => 1) (fun _ => one_pos) 1 le_rfl).realIncome 0 /
    (twoCountry (fun _ => 1) (fun _ => one_pos) 2 one_le_two).realIncome 0 = 4 / 3 := by
  rw [State.realIncome_div_realIncome (twoCountry (fun _ => 1) (fun _ => one_pos) 2 one_le_two)
    (twoCountry (fun _ => 1) (fun _ => one_pos) 1 le_rfl) 0 rfl
    (by rw [twoCountry_τ_self, twoCountry_τ_self]), twoCountry_expenditureShare,
    twoCountry_expenditureShare, one_div_one_sub_two, Real.rpow_neg_one]
  norm_num

theorem pos_two_one : ∀ i, 0 < (![2, 1] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num

-- Doubling `L₀` doubles real income but leaves the domestic share unchanged.
example : ¬ (twoCountry ![2, 1] pos_two_one 2 one_le_two).realIncome 0 /
      (twoCountry (fun _ => 1) (fun _ => one_pos) 2 one_le_two).realIncome 0 =
    ((twoCountry ![2, 1] pos_two_one 2 one_le_two).expenditureShare 0 0 /
      (twoCountry (fun _ => 1) (fun _ => one_pos) 2 one_le_two).expenditureShare 0 0) ^
      ((1 : ℝ) / (1 - 2)) := by
  rw [twoCountry_realIncome, twoCountry_realIncome, twoCountry_expenditureShare,
    twoCountry_expenditureShare, one_div_one_sub_two, Real.rpow_neg_one]
  norm_num

end DomainsTest.Economics.Trade.Armington
