/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma independent_blocks {s w} (g : Fin s → BoolCube w → ℝ) :
    (𝔼 x : Fin s → BoolCube w, ∏ j, g j (x j)) = ∏ j, 𝔼 u, g j u := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]

/-- **Uniform influence of a tribes circuit.** Partition independent uniform bits into $s+1$
blocks of width $w+1$. The disjunction of block conjunctions is true when some block is all
true. Put $p=2^{-(w+1)}$. Its probability of being false is $(1-p)^{s+1}$. Each bit has
influence $2p(1-p)^s$, meaning the probability that toggling that bit changes the output.
Total influence, the sum over all positions, is $(s+1)(w+1)2p(1-p)^s$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.2, pp. 96–97: Fact 4.10 (the probability of acceptance, for every
width and size) and the proof of Proposition 4.13 (the probability that a bit is pivotal,
written there for the size of Definition 4.11); the influence for other sizes and the total
influence are derived here. -/
theorem tribes_pivotality (s w : ℕ) :
    let ones : BoolCube (w+1) := fun _ => true
    let f := fun (x : Fin (s+1) → BoolCube (w+1)) => decide (∃ i, x i = ones)
    let p := 1/(2:ℝ)^(w+1)
    let inf := fun i j => 𝔼 x,
      if f (Function.update x i (flipCoord (x i) j)) ≠ f x then (1:ℝ) else 0
    (𝔼 x, if f x then (0:ℝ) else 1) = (1-p)^(s+1) ∧
      (∀ i j, inf i j = 2*p*(1-p)^s) ∧
      (∑ i, ∑ j, inf i j) = (s+1:ℝ)*(w+1)*2*p*(1-p)^s := by
  classical
  intro ones f p inf
  let miss (v : BoolCube (w+1)) : ℝ := if v = ones then 0 else 1
  have pm : (𝔼 v, miss v) = 1-p := by
    have eq v : miss v = 1-(if v = ones then 1 else 0) := by by_cases h : v=ones <;> simp [miss,h]
    simp only [eq,expect_sub_distrib,Fintype.expect_const]; congr 1
    rw [expect_eq_sum_div_two_pow]; simp [p]
  have prod (x) : (if f x then (0:ℝ) else 1) = ∏ i, miss (x i) := by
    by_cases yes : ∃ i, x i = ones
    · obtain ⟨i,hi⟩ := yes; rw [prod_eq_zero (mem_univ i) (by simp [miss,hi])]
      simp [f,show ∃ i, x i = ones from ⟨_,hi⟩]
    · push Not at yes; simp [miss,yes,f]
  have pivot (i : Fin (s+1)) (j : Fin (w+1)) : inf i j = 2*p*(1-p)^s := by
    let near (u : BoolCube (w+1)) : Prop := ∀ l, l ≠ j → u l = true
    let h (k : Fin (s+1)) (u : BoolCube (w+1)) : ℝ :=
      if k = i then (if near u then 1 else 0) else miss u
    have local_eq (u : BoolCube (w+1)) : flipCoord u j = ones ↔ near u ∧ u j = false := by
      unfold flipCoord; rw [Function.update_eq_iff, and_comm]; simp [near, ones]
    have all_true_iff (u : BoolCube (w+1)) : u = ones ↔ near u ∧ u j = true := by
      rw [funext_iff, and_comm, (and_forall_ne j (p := fun l => u l = true)).symm]
    have eq x : (if f (Function.update x i (flipCoord (x i) j)) ≠ f x then (1:ℝ) else 0) =
        ∏ k, h k (x k) := by
      by_cases other : ∃ k, k ≠ i ∧ x k = ones
      · obtain ⟨k,ne,val⟩ := other; rw [prod_eq_zero (mem_univ k) (by simp [h,miss,ne,val])]
        have o : f x := by simp [f,show ∃ k, x k = ones from ⟨k,val⟩]
        have t : f (Function.update x i (flipCoord (x i) j)) := by
          apply decide_eq_true (p := ∃ k, _); exact ⟨k,by simp [ne,val]⟩
        simp [o,t]
      · push Not at other
        -- Since no block other than `i` is all-true (`other`), replacing block `i` by `v`
        -- leaves an all-true block iff `v` is all-true.
        have exists_all_true_update_iff (v : BoolCube (w+1)) :
            (∃ k, Function.update x i v k = ones) ↔ v = ones := by
          rw [Function.exists_update_iff x (fun _ u => u = ones)]
          exact or_iff_left fun ⟨k,ne,hk⟩ => other k ne hk
        have aa : (∃ k, x k = ones) ↔ x i = ones := by
          simpa only [Function.update_eq_self] using exists_all_true_update_iff (x i)
        have bb : (∃ k, Function.update x i (flipCoord (x i) j) k = ones) ↔
            flipCoord (x i) j = ones := exists_all_true_update_iff (flipCoord (x i) j)
        rw [prod_eq_single i]
        · have red : f x = decide (near (x i) ∧ x i j = true) := by
            unfold f; exact decide_eq_decide.mpr (aa.trans (all_true_iff _))
          have red' : f (Function.update x i (flipCoord (x i) j)) =
              decide (near (x i) ∧ x i j = false) := by
            unfold f; exact decide_eq_decide.mpr (bb.trans (local_eq _))
          rw [red,red']
          by_cases ok : near (x i) <;> cases e : x i j <;> simp [h,ok]
        · intro k _ ne; simp [h,miss,ne,other k ne]
        · simp
    have near_count : (univ.filter near).card = 2 := by
      let E : Bool ≃ ↥(univ.filter near) := {
        toFun := fun b => ⟨Function.update ones j b,mem_filter.mpr ⟨mem_univ _,
          fun k hk => by simp [hk,ones]⟩⟩
        invFun := fun x => x.val j
        left_inv := fun b => Function.update_self ..
        right_inv := by intro x; apply Subtype.ext; funext k; by_cases e : k=j
                        · simp [e]
                        · simp [e,ones,(mem_filter.mp x.property).2 k e] }
      simpa only [Fintype.card_coe,Fintype.card_bool] using (Fintype.card_congr E).symm
    have q : (𝔼 v, if near v then (1:ℝ) else 0) = 2*p := by
      rw [expect_eq_sum_div_two_pow,sum_boole,near_count]; simp [p,div_eq_mul_inv]
    dsimp only [inf]; simp_rw [eq]; rw [independent_blocks h]
    have m k : (𝔼 u, h k u) = if k = i then 2*p else 1-p := by by_cases e : k=i <;> simp [h,e,q,pm]
    simp_rw [m]; rw [← mul_prod_erase univ _ (mem_univ i)]; simp [prod_congr rfl fun k hk =>
      ite_eq_right (mem_erase.mp hk).1]
  refine ⟨?_,pivot,?_⟩
  · simp_rw [prod,independent_blocks,pm]; simp
  · simp only [pivot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]; ring

/-- **A quantitative balance window for tribes.** Let $w$ and $s$ be natural numbers with
$w\ge1$. Write $p=2^{-w}$ and $q=1-p$, and assume $q^s\ge1/2>q^{s+1}$. Then
$H=2spq^s/q$ satisfies $q\log 2-p<H\le(\log 2)/q^2$, where the logarithm is natural.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.2, pp. 96–97: the condition on $s$ is the choice of size for width
$w$ in Definition 4.11, and Proposition 4.13 states the total influence of that tribes function
asymptotically, as $(\ln n)(1\pm o(1))$ with $n=sw$; these bounds are derived here. -/
theorem tribes_balanced_window (w s : ℕ) (hw : 0 < w) :
    let p := 1/(2:ℝ)^w
    let q := 1-p
    1/2 ≤ q^s → q^(s+1) < 1/2 →
      q*Real.log 2-p < 2*s*p*q^s/q ∧ 2*s*p*q^s/q ≤ Real.log 2/q^2 := by
  intro p q left right
  have pp : 0 < p := by dsimp [p]; positivity
  have pl : p < 1 := by
    rw [show p = ((2:ℝ)^w)⁻¹ from one_div _]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hw.ne')
  have qp : 0 < q := sub_pos.mpr pl
  have q1 : q ≤ 1 := by dsimp [q]; linarith
  have qpow : 0 < q^s := pow_pos qp _
  have l := Real.log_le_log (by norm_num : (0:ℝ)<1/2) left
  have r := Real.log_lt_log (pow_pos qp _) right
  rw [Real.log_pow,Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub] at l r
  push_cast at r
  have low := Real.log_le_sub_one_of_pos qp
  have high := Real.one_sub_inv_le_log_of_pos qp
  have h1 : p ≤ -Real.log q := by dsimp only [q] at low ⊢; linarith
  have h2 : -Real.log q ≤ p/q := by
    apply (le_div_iff₀ qp).mpr
    have eq : q⁻¹*q = 1 := inv_mul_cancel₀ qp.ne'
    have e : q = 1-p := rfl
    nlinarith only [eq,e,mul_le_mul_of_nonneg_right high qp.le]
  have sp : s*p ≤ Real.log 2 := by nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s)]
  have sp' : q*Real.log 2-p < s*p := by
    have z : Real.log 2 < (s+1:ℝ)*(p/q) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s+1:ℝ) by positivity)]
    rw [← mul_div_assoc,lt_div_iff₀ qp] at z; linarith
  have spr : 0 ≤ s*p := mul_nonneg (Nat.cast_nonneg _) pp.le
  constructor
  · apply sp'.trans_le; apply (le_div_iff₀ qp).mpr
    nlinarith [mul_le_mul_of_nonneg_left q1 spr,mul_le_mul_of_nonneg_left left spr]
  · rw [div_le_div_iff₀ qp (sq_pos_of_pos qp)]; rw [pow_succ] at right
    have e : (2*(s:ℝ)*p*q^s)*q^2 = ((s*p)*(2*(q^s*q)))*q := by ring
    rw [e]; apply mul_le_mul_of_nonneg_right _ qp.le
    exact (mul_le_of_le_one_right spr (by linarith)).trans sp

end BooleanCube
