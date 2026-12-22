/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BalancedTribesInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Exact balance at tribes input lengths without a large individual influence.**
For positive block count $s$ and width $w$, take the usual unbiased independent input
bits, and suppose $(1-2^{-w})^s\ge1/2>(1-2^{-w})^{s+1}$. There is a Boolean rule
accepting exactly half the inputs whose acceptance set contains every original tribes
acceptance. Its edit fraction is exactly the excess rejection probability over one half.
On $n=sw$ bits every single flip has probability at most $4\log(4n)/n$ of changing the
repaired output. Logs are natural.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.7, p. 108, asks for unbiased functions of low individual
influence at tribes input lengths. The finite repair, edit cost and explicit coordinate bound
are proved here. -/
theorem exact_balanced_tribes_repair (u v : ℕ) :
    let s := u+1; let w := v+1; let n := s*w; let p := 1/(2:ℝ)^w; let q := 1-p
    let I := Fin s → BoolCube w
    let f := fun x : I => decide (∃ i,x i=fun _ => true)
    let toggle := fun (i : Fin s) (j : Fin w) (x : I) => Function.update x i (flipCoord (x i) j)
    1/2≤q^s → q^(s+1)<1/2 → ∃ g : I → Bool, (∀ x,f x=true → g x=true) ∧
      (𝔼 x, if g x then (1:ℝ) else 0)=1/2 ∧ (𝔼 x,if f x≠g x then (1:ℝ) else 0)=q^s-1/2 ∧
      ∀ i j,(𝔼 x,if g (toggle i j x)≠g x then (1:ℝ) else 0)≤4*log (4*n)/n := by
  classical
  intro s w n p q I f toggle left right
  have ps : 0<s := Nat.succ_pos _; have pw : 0<w := Nat.succ_pos _
  have pp : 0<p := one_div_pos.mpr (by positivity)
  have pq : 0<q := sub_pos.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) pw.ne'))
  have q1 : q≤1 := by dsimp only [q]; linarith
  let N := Fintype.card I
  have card : N=2^n := by
    dsimp only [N,I,n]; rw [Fintype.card_fun,card_boolCube,Fintype.card_fin,←pow_mul,Nat.mul_comm]
  have ne : 0<n := Nat.mul_pos ps pw
  have twice : N/2*2=N := by rw [card,show n=(n-1)+1 by omega,pow_succ]; omega
  let R := univ.filter (fun x : I => f x=false)
  have count (A : Finset I) : (𝔼 x : I,if x∈A then (1:ℝ) else 0)=A.card/N := by
    rw [Fintype.expect_eq_sum_div_card]; simp [N]
  obtain ⟨orig,piv,_⟩ := tribes_pivotality u v
  have rej : (R.card:ℝ)/N=q^s := by
    rw [←count]
    change (𝔼 x,if f x then (0:ℝ) else 1)=q^s at orig
    rw [←orig]; apply expect_congr rfl; intro x _; cases h : f x <;> simp [R,h]
  have pn : 0<(N:ℝ) := by rw [card]; positivity
  have half : N/2≤R.card := by
    have b := (le_div_iff₀ pn).mp (left.trans_eq rej.symm)
    have s : ((N/2:ℕ):ℝ)*2=N := by exact_mod_cast twice
    exact_mod_cast (show ((N/2:ℕ):ℝ)≤R.card by linarith)
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq half
  let g := fun x => decide (x∉S)
  have edits : ((R\S).card:ℝ)/N=q^s-1/2 := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sz,sub_div,rej]
    have z : ((N/2:ℕ):ℝ)/N=1/2 := (div_eq_iff pn.ne').mpr (by
      have a : ((N/2:ℕ):ℝ)*2=N := by exact_mod_cast twice
      linarith)
    rw [z]
  have edit x : f x≠g x ↔ x∈R\S := by
    by_cases h : x∈S
    · have r := sub h; simpa [g,h,R] using (show f x=false from (mem_filter.mp r).2)
    · cases e : f x <;> simp [e,g,h,R]
  have dist : (𝔼 x,if f x≠g x then (1:ℝ) else 0)=q^s-1/2 := by simp_rw [edit]; rw [count,edits]
  refine ⟨g,?_,?_,dist,?_⟩
  · intro x h; apply decide_eq_true
    exact fun z => Bool.noConfusion (h.symm.trans (mem_filter.mp (sub z)).2)
  · change (𝔼 x,if decide (x∉S) then (1:ℝ) else 0)=1/2
    have c : ((Sᶜ).card:ℝ)/N=1/2 := by
      rw [card_compl,sz]; have z : N-N/2=N/2 := by omega
      change ((N-N/2:ℕ):ℝ)/N=1/2; rw [z]; apply (div_eq_iff pn.ne').mpr
      have h : ((N/2:ℕ):ℝ)*2=N := by exact_mod_cast twice
      linarith
    simpa using (count Sᶜ).trans c
  · intro i j
    let T := toggle i j
    have inv : Function.Involutive T := by intro x; funext t; by_cases e : t=i <;> simp [T,toggle,e]
    let err := fun x => if f x≠g x then (1:ℝ) else 0
    have same : (𝔼 x,err (T x))=𝔼 x,err x := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]; congr 1
      exact Equiv.sum_comp inv.toPerm err
    have point x : (if g (T x)≠g x then (1:ℝ) else 0) ≤
        (if f (T x)≠f x then 1 else 0)+err (T x)+err x := by dsimp only [err]; split_ifs <;> grind
    have le := expect_le_expect (s := univ) (fun x _ => point x)
    rw [expect_add_distrib,expect_add_distrib,same,dist] at le
    have origP : (𝔼 x,if f (T x)≠f x then (1:ℝ) else 0)=2*p*q^u := piv i j
    rw [origP] at le
    have editSmall : q^s-1/2≤p := by
      rw [pow_succ] at right; have z := mul_le_of_le_one_left pp.le (pow_le_one₀ pq.le q1 : q^s≤1)
      dsimp only [q] at right; linarith only [right,z,show q^s*(1-p)=q^s*q by rfl]
    have sp : (s:ℝ)*p≤log 2 := by
      have h := log_le_log (by norm_num : (0:ℝ)<1/2) left
      rw [log_pow,log_div one_ne_zero (by norm_num),log_one] at h
      have z := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pq) (Nat.cast_nonneg (α := ℝ) s)
      dsimp only [q] at z; linarith only [h,z]
    have halfPow : (2:ℝ)^w≤4*s := by
      have b := one_add_mul_le_pow (show -2≤ -p by dsimp only [q] at pq; linarith) (s+1)
      change _≤(1+ -p)^(s+1) at b; rw [←sub_eq_add_neg] at b; change _≤q^(s+1) at b
      have h := b.trans_lt right; push_cast at h; dsimp only [p] at h; field_simp at h
      nlinarith only [h,show (1:ℝ)≤s by exact_mod_cast ps]
    have logarithm := log_le_log (pow_pos (by norm_num : (0:ℝ)<2) w) halfPow
    rw [log_pow] at logarithm
    have natBound : s≤n := by change s≤s*w; exact Nat.le_mul_of_pos_right _ pw
    have sn : (s:ℝ)≤n := by exact_mod_cast natBound
    have bn : (n:ℝ)*p≤log (4*n) := by
      change ((s*w:ℕ):ℝ)*p≤_; push_cast
      have b := mul_le_mul_of_nonneg_left sp (Nat.cast_nonneg (α := ℝ) w)
      exact (show (s:ℝ)*w*p≤(w:ℝ)*log 2 by linarith only [b]).trans
        (logarithm.trans (log_le_log (by positivity) (by linarith)))
    apply (le_div_iff₀ (Nat.cast_pos.mpr ne)).mpr
    have low := mul_le_of_le_one_right (mul_nonneg two_pos.le pp.le) (pow_le_one₀ pq.le q1 : q^u≤1)
    calc _ ≤ (4*p)*(n:ℝ) := mul_le_mul_of_nonneg_right
          (by linarith only [le,low,editSmall]) (Nat.cast_nonneg _)
      _ ≤ _ := by linarith only [bn]

end BooleanCube
