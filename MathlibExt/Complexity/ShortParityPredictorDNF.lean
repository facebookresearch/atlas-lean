/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open BooleanCube

private lemma cube_box {n} (K : Finset (Fin n)) (a : BoolCube n) :
    (univ.filter fun x : BoolCube n => ∀ i ∈ K, x i = a i).card = 2^Kᶜ.card := by
  classical
  let B (i : Fin n) : Finset Bool := if i ∈ K then {a i} else univ
  have eq : univ.filter (fun x : BoolCube n => ∀ i ∈ K, x i = a i) = Fintype.piFinset B := by
    ext x; simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]; constructor
    · intro h i; by_cases e : i ∈ K <;> simp [B,e,h]
    · intro h i hi; simpa [B,hi] using h i
  rw [eq,Fintype.card_piFinset]
  calc _ = ∏ i, if i ∈ Kᶜ then 2 else 1 := by
         apply prod_congr rfl; intro i _; by_cases e : i ∈ K <;> simp [B,e]
       _ = _ := by rw [← prod_filter,show univ.filter (fun i => i ∈ Kᶜ) = Kᶜ by ext; simp]; simp

/-- **A weak parity predictor for a small DNF.** On $n$ uniform sign bits, let a disjunction
consist of $s>0$ terms. A term requires agreement with an assigned sign pattern on a subset
of coordinates. Label inputs by $+1$ when the formula is true and by $-1$ otherwise. There
is a set $S$ with $2^{|S|}\le4s$ whose parity coefficient has magnitude at least $1/(4s)$.
Consequently one of the two signed parity predictors on $S$ has accuracy at least
$1/2+1/(8s)$, including the possibility of a constant predictor. This is an existence
statement, not a search-time bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 4.4(a–b), pp. 107–108, asks for a parity of degree at most $\log_2
s+O(1)$ and correlation magnitude $\Omega(1/s)$ and a weak-learning algorithm. The finite
cutoff, correlation constant and accuracy bound for the predictor are proved here. -/
theorem short_dnf_parity_predictor {n s : ℕ} (hs : 0 < s) (K : Fin s → Finset (Fin n))
    (a : Fin s → BoolCube n) :
    let f := fun x : BoolCube n => if ∃ j, ∀ i ∈ K j, x i = a j i then (1:ℝ) else -1
    ∃ S : Finset (Fin n), 2^S.card ≤ 4*s ∧ 1 ≤ 4*s*|boolFourierCoeff n f S| ∧
      ∃ b : Bool, 1/2+1/(8*s) ≤ 𝔼 x, if f x = cubeVal b*cubeChi n S x then (1:ℝ) else 0 := by
  classical
  intro f; let c := boolFourierCoeff n f; let m := 𝔼 x, f x
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  have witness : ∃ S : Finset (Fin n), 2^S.card ≤ 4*s ∧ 1 ≤ 4*s*|c S| := by
    by_cases h : 1 ≤ 4*s*|m|
    · exact ⟨∅,by simp; omega,by simpa only [c, ← expect_eq_boolFourierCoeff_empty] using h⟩
    let test (j) (x : BoolCube n) := if ∀ i ∈ K j, x i = a j i then (1:ℝ) else 0
    have dom (x) : (1+f x)/2 ≤ ∑ j, test j x := by
      dsimp only [f]; split
      · rename_i yes; obtain ⟨j,hj⟩ := yes
        have le := single_le_sum (f := fun j => test j x)
          (fun j _ => by dsimp [test]; split <;> norm_num) (mem_univ j)
        calc (1+(1:ℝ))/2 = 1 := by norm_num
             _ = test j x := (ite_eq_left hj).symm
             _ ≤ _ := le
      · norm_num; exact sum_nonneg fun _ _ => by dsimp [test]; split <;> norm_num
    have av := expect_le_expect (s := univ) fun x _ => dom x
    simp only [div_eq_mul_inv, ← expect_mul,expect_add_distrib,Fintype.expect_const,
      expect_sum_comm] at av
    have lo : 1/4 ≤ (1+m)/2 := by
      have ss : 1 ≤ (s:ℝ) := by exact_mod_cast hs
      nlinarith [le_abs_self (-m),abs_neg m,mul_nonneg (sub_nonneg.mpr ss) (abs_nonneg m)]
    have termMass (j) : (𝔼 x, test j x) = 1/(2:ℝ)^(K j).card := by
      rw [expect_eq_sum_div_two_pow]; dsimp only [test]; rw [sum_boole,cube_box]
      have add := card_compl_add_card (K j); simp only [Fintype.card_fin] at add
      push_cast; rw [show (2:ℝ)^n = 2^((K j)ᶜ.card)*2^(K j).card by rw [← pow_add,add]]; field_simp
    have ex : ∃ j, (2:ℝ)^(K j).card ≤ 4*s := by
      by_contra! hn
      have lt := sum_lt_sum_of_nonempty
        (show (univ : Finset (Fin s)).Nonempty from ⟨⟨0,hs⟩,mem_univ _⟩)
        (fun j _ => show (𝔼 x, test j x) < 1/(4*s) by
          rw [termMass]; exact one_div_lt_one_div_of_lt (by positivity) (hn j))
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        show (s:ℝ)*(1/(4*s)) = 1/4 by field_simp] at lt
      change (1+m)*2⁻¹ ≤ _ at av; linarith
    obtain ⟨j,size⟩ := ex
    have expand (x : BoolCube n) : (2:ℝ)^(K j).card * test j x =
        ∑ S ∈ (K j).powerset, cubeChi n S (a j)*cubeChi n S x := by
      simp only [cubeChi, ← prod_mul_distrib, ← prod_one_add]; dsimp only [test]; split
      · rename_i e; simp only [mul_one]; symm
        calc _ = ∏ _i ∈ K j, (2:ℝ) := by
               apply prod_congr rfl; intro i hi; rw [e i hi,cubeVal_mul_self]; norm_num
             _ = _ := by simp
      · rename_i e; obtain ⟨i,hi⟩ := not_forall.mp e; obtain ⟨mem,diff⟩ := not_imp.mp hi
        rw [mul_zero]; symm; apply prod_eq_zero mem; cases u : a j i <;> cases v : x i <;> simp_all
    have sup := (K j).powerset.exists_max_image (fun S => |c S|) (powerset_nonempty _)
    obtain ⟨S,mem,mx⟩ := sup
    have eq (x) : f x * ((2:ℝ)^(K j).card * test j x) = (2:ℝ)^(K j).card * test j x := by
      by_cases e : ∀ i ∈ K j, x i = a j i
      · simp [test,f,show ∃ j, ∀ i ∈ K j, x i = a j i from ⟨j,e⟩]
      · simp [test,e]
    have avg : (∑ T ∈ (K j).powerset, cubeChi n T (a j)*c T) = 1 := by
      have u := congrArg (fun g : BoolCube n → ℝ => 𝔼 x, g x) (funext eq)
      change (𝔼 x, f x * ((2:ℝ)^(K j).card * test j x)) = _ at u
      conv at u => lhs; enter [2,x]; rw [expand,mul_sum]
      rw [expect_sum_comm] at u
      have assoc (T x) : f x*(cubeChi n T (a j)*cubeChi n T x) =
          cubeChi n T (a j)*(f x*cubeChi n T x) := by ring
      simp_rw [assoc, ← mul_expect, ← boolFourierCoeff_eq_expect] at u
      simpa [termMass,c] using u
    have val := abs_sum_le_sum_abs (fun T => cubeChi n T (a j)*c T) (K j).powerset
    rw [avg,abs_one] at val
    have ab T : |cubeChi n T (a j)|=1 := by
      rcases cubeChi_eq_one_or_neg_one T (a j) with h|h <;> simp [h]
    simp only [abs_mul,ab,one_mul] at val
    have lt := sum_le_sum (s := (K j).powerset) fun T hT => mx T hT
    simp only [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at lt
    exact ⟨S,(Nat.pow_le_pow_right (by decide) (card_le_card (mem_powerset.mp mem))).trans
        (by exact_mod_cast size),
      val.trans (lt.trans (mul_le_mul_of_nonneg_right size (abs_nonneg _)))⟩
  obtain ⟨S,len,big⟩ := witness; refine ⟨S,len,big,?_⟩
  let b := decide (0 ≤ c S); refine ⟨b,?_⟩
  have signed : cubeVal b*c S = |c S| := by
    by_cases h : 0 ≤ c S
    · simp [b,h,abs_of_nonneg h]
    · simp [b,h,abs_of_neg (lt_of_not_ge h)]
  have eq x : (if f x = cubeVal b*cubeChi n S x then (1:ℝ) else 0) =
      (1+cubeVal b*(f x*cubeChi n S x))/2 := by
    have ff : f x = 1 ∨ f x = -1 := by dsimp [f]; split <;> simp
    rcases ff with q|q <;> rcases cubeChi_eq_one_or_neg_one S x with t|t <;>
      cases u : b <;> norm_num [q,t,u]
  simp_rw [eq]
  simp only [div_eq_mul_inv, ← expect_mul,expect_add_distrib,Fintype.expect_const,
    ← mul_expect, ← boolFourierCoeff_eq_expect]
  change _ ≤ (1+cubeVal b*c S)*2⁻¹; rw [signed]; field_simp; nlinarith

end BooleanCube
