/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MixtureBlockVarentropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Real Finset

-- One tagged component emits a deterministic letter; the other emits fair bits.
-- With a fair selector, the surprisal has two levels separated by n log 2.
example (n : ℕ) :
    let W : (Fin n → Unit) ⊕ (Fin n → Bool) → ℝ :=
      Sum.elim (fun _ => 1/2) (fun _ => (1/2)*(1/2)^n)
    let μ := log 2 + (n:ℝ)*log 2/2
    (∑ z, W z * (-log (W z)-μ)^2) = ((n:ℝ)*log 2)^2/4 := by
  intro W μ
  have h := (mixture_block_varentropy (fun _ : Unit => (1:ℝ)) (fun _ : Bool => (1/2:ℝ))
    (fun _ => zero_lt_one) (by intro; norm_num) (by simp) (by norm_num) (1/2)
    ⟨by norm_num,by norm_num⟩ n).2.2
  have logHalf : log (1/2:ℝ) = -log 2 := by rw [one_div,log_inv]
  simp only [Fintype.sum_bool, Fintype.sum_unique, log_one, neg_zero, mul_zero, neg_neg,
    logHalf, sub_zero, one_mul, show (1:ℝ)-1/2=1/2 by norm_num,
    prod_const_one,prod_const,card_univ,Fintype.card_fin] at h
  convert h using 1
  · apply sum_congr rfl; intro z _
    dsimp only [μ,W] at *; ring
  · rw [div_self (by norm_num : (1/2:ℝ) ≠ 0),log_one]; ring
