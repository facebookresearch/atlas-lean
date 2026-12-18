/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Fourier.BooleanCubeFKN
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private abbrev Seed := Fin 3 × Bool
private def bit (j : Fin 3) (r : Seed) := if r.1 = j then !r.2 else r.2
private def view {n : ℕ} (j : Fin 3) (r : Fin n → Seed) : BoolCube n := fun i => bit j (r i)

private noncomputable def naeReject {n : ℕ} (f : BoolCube n → ℝ) : ℝ :=
  𝔼 r : Fin n → Fin 3 × Bool,
    let a := fun (j : Fin 3) => f (fun i => if (r i).1 = j then !(r i).2 else (r i).2)
    if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0

private lemma gram {n : ℕ} (j k : Fin 3) (ne : j ≠ k) (S T : Finset (Fin n)) :
    (𝔼 r, cubeChi n S (view j r) * cubeChi n T (view k r)) =
      if S = T then (-1 / 3 : ℝ)^S.card else 0 := by
  let m (i : Fin n) (r : Seed) := (if i ∈ S then cubeVal (bit j r) else 1) *
    (if i ∈ T then cubeVal (bit k r) else 1)
  have eq (r : Fin n → Seed) : cubeChi n S (view j r) * cubeChi n T (view k r) =
      ∏ i, m i (r i) := by simp only [m,prod_mul_distrib,prod_ite_mem_eq,cubeChi,view]
  have fac : (𝔼 r : Fin n → Seed, ∏ i, m i (r i)) = ∏ i, 𝔼 u, m i u := by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
  have single (v : Fin 3) : (𝔼 u : Seed, cubeVal (bit v u)) = 0 := by
    fin_cases v <;> norm_num [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
      Fin.sum_univ_three,Fintype.sum_bool,bit,cubeVal]
  have pair : (𝔼 u : Seed, cubeVal (bit j u) * cubeVal (bit k u)) = -1 / 3 := by
    fin_cases j <;> fin_cases k <;> first | exact (ne rfl).elim | norm_num
      [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,
        bit,cubeVal]
  simp_rw [eq]; rw [fac]; split_ifs with h
  · subst T
    have e i : (𝔼 u, m i u) = if i ∈ S then -1 / 3 else 1 := by
      by_cases hi : i ∈ S <;> simp [m,hi,pair]
    simp_rw [e]; simp [div_pow]
  · obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by by_contra! eq; exact h (Finset.ext eq)
    apply prod_eq_zero (mem_univ i); by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
      simp_all [m]

private lemma corr {n : ℕ} (f : BoolCube n → ℝ) (j k : Fin 3) (ne : j ≠ k) :
    (𝔼 r, f (view j r) * f (view k r)) = ∑ S, (-1 / 3 : ℝ)^S.card * boolFourierCoeff n f S ^ 2 := by
  let a := boolFourierCoeff n f
  have exp (r) : f (view j r) * f (view k r) = ∑ S, ∑ T, (a S * a T) *
      (cubeChi n S (view j r) * cubeChi n T (view k r)) := by
    conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi f (view j r),
      ← sum_boolFourierCoeff_mul_cubeChi f (view k r),sum_mul]
    simp_rw [mul_sum]; apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _
    dsimp [a]; ring
  simp_rw [exp,expect_sum_comm, ← mul_expect,gram j k ne]
  apply sum_congr rfl; intro S _; simp [mul_ite,a]; ring

private lemma reject_formula {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    naeReject f = (1 + 3 * ∑ S, (-1 / 3 : ℝ)^S.card * boolFourierCoeff n f S ^ 2) / 4 := by
  let v (j : Fin 3) (r : Fin n → Seed) := f (view j r)
  have eq (r) : (if v 0 r = v 1 r ∧ v 1 r = v 2 r then (1 : ℝ) else 0) =
      (1 + v 0 r * v 1 r + v 1 r * v 2 r + v 2 r * v 0 r) / 4 := by
    rcases hf (view 0 r) with a|a <;> rcases hf (view 1 r) with b|b <;>
      rcases hf (view 2 r) with c|c <;> norm_num [v,a,b,c]
  change (𝔼 r, if v 0 r = v 1 r ∧ v 1 r = v 2 r then (1 : ℝ) else 0) = _
  simp_rw [eq, ← expect_div,expect_add_distrib,Fintype.expect_const]
  simp only [v,corr f 0 1 (by decide),corr f 1 2 (by decide),corr f 2 0 (by decide)]; ring

/-- **The not-all-equal test detects both signs of dictatorship.**
There is a universal positive constant $C$. For every $n>0$ and sign-valued truth table
on the $n$-cube, choose independently at each coordinate a fair common bit and one uniform
exceptional position among three; reverse that bit in the exceptional position. Let $p$
be the probability that the three resulting function values all agree. The sum of squared
singleton Fourier coefficients is at least $1-9p/2$, and some coordinate or its negation
disagrees with the table on a fraction at most $Cp$ of the inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 7.5, p. 176, and Corollary 2.60, p. 60. -/
theorem nae_signed_dictator : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ f : BoolCube n → ℝ,
    (∀ x, f x = 1 ∨ f x = -1) →
    let p := 𝔼 r : Fin n → Fin 3 × Bool,
      let v := fun j : Fin 3 => f (fun i => if (r i).1=j then !(r i).2 else (r i).2)
      if v 0=v 1 ∧ v 1=v 2 then (1:ℝ) else 0
    1-9*p/2 ≤ ∑ S : Finset (Fin n) with S.card=1, boolFourierCoeff n f S^2 ∧
      ∃ i : Fin n, boolDist f (fun x => cubeVal (x i)) ≤ C*p ∨
        boolDist f (fun x => -cubeVal (x i)) ≤ C*p := by
  obtain ⟨c,hc⟩ := fkn_theorem
  refine ⟨(1+|c|)*9/2,by positivity,fun n hn f sign => ?_⟩
  let a := boolFourierCoeff n f
  let W := ∑ S : Finset (Fin n) with S.card=1, a S^2
  have norm : ∑ S, a S^2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have one x : f x^2=1 := by
      rcases sign x with h|h <;> simp [h]
    simp [one]
  intro p
  have formula := reject_formula f sign
  change p = (1+3*∑ S, (-1/3:ℝ)^S.card*a S^2)/4 at formula
  have lower (d : ℕ) (hd : d ≠ 1) : -1/27 ≤ (-1/3:ℝ)^d := by
    by_cases h : d < 3
    · interval_cases d <;> norm_num at *
    · have bound := pow_le_pow_of_le_one (a := (1/3:ℝ)) (by norm_num) (by norm_num) (by omega : 3≤d)
      have abs := neg_abs_le ((-1/3:ℝ)^d); rw [abs_pow] at abs; norm_num at bound abs ⊢; linarith
  have each S : -(a S^2)/27 - (8/27)*(if S.card=1 then a S^2 else 0) ≤ (-1/3:ℝ)^S.card*a S^2 := by
    by_cases h : S.card=1
    · rw [h]; simp; ring_nf; rfl
    · simp only [h,ite_false,mul_zero,sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_right (lower _ h) (sq_nonneg (a S))]
  have mass := sum_le_sum (s := univ) (fun S _ => each S)
  simp only [sum_sub_distrib,div_eq_mul_inv, ← sum_mul,sum_neg_distrib, ← mul_sum,
    ← sum_filter,norm] at mass
  change -1*27⁻¹ - (8*27⁻¹)*W ≤ _ at mass
  have w : 1-9*p/2 ≤ W := by linarith
  obtain ⟨i,hi⟩ := hc n hn f sign (9*p/2) w
  have pos : 0 ≤ p := by apply expect_nonneg; intro r _; dsimp only; split <;> norm_num
  have big : c*(9*p/2) ≤ (1+|c|)*9/2*p := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) pos]
  exact ⟨w,i,hi.imp (·.trans big) (·.trans big)⟩

end BooleanCube
