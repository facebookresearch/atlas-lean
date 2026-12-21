/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Hidden input priors from a directory of conditional outputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. These are multiple
conditional averages of unobserved channel rows with no knowledge of their mixing weights.
-/

@[expose] public section
namespace MathlibExt.Probability.WithheldInputChannelHoleRigidity
open Finset

/-- **Output share after forbidding a single input and drawing afresh.** On a
finite input alphabet the joint traffic $F_{ij}$ includes the prior mass $w_i$
of input $i$. The forbidden row contributes nothing; the other rows are divided
by the surviving prior mass. No prior or output marginal is itself a reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan averages answers from sampled addresses. Here
the input distribution and the joint input-output traffic are unknown, and every probe excludes
one row. -/
noncomputable def deck {I J : Type*} [Fintype I] (w : I → ℝ) (F : I → J → ℝ) (i : I) (j : J) :=
  ((∑ l, F l j)-F i j) / (1 - w i)

private theorem extremum {I J : Type*} [Fintype I] (w W : I → ℝ) (f F : I → J → ℝ)
    (pos : ∀ i, 0 < 1 - w i ∧ 0 < 1 - W i) (nn : ∀ i j, 0 ≤ f i j ∧ 0 ≤ F i j)
    (live : ∀ j, 0 < ∑ i, f i j) (hole : ∀ i, ∃ j, F i j = 0)
    (sz : 1 < Fintype.card I) (obs : ∀ i j, deck w f i j = deck W F i j)
    (a b c : I) (bc : b ≠ c) (s : ℝ) (sa : 1 - W a = s * (1 - w a))
    (small : ∀ i, s * (1 - w i) ≤ 1 - W i) : s * (1 - w b) = 1 - W b ∨ s * (1 - w c) = 1 - W c := by
  classical
  obtain ⟨j,zero⟩ := hole a; let m := ∑ i,f i j; let M := ∑ i,F i j
  have pm : 0<m := live j; have ps : 0<s := pos_of_mul_pos_left (sa ▸ (pos a).2) (pos a).1.le
  have rem i : f i j≤m := single_le_sum (fun i _ ↦ (nn i j).1) (mem_univ i)
  have exp i : M-F i j=((1-W i)/(1-w i))*(m-f i j) := by
    have e := obs i j; change (m-f i j)/(1-w i)=(M-F i j)/(1-W i) at e
    field_simp [(pos i).1.ne',(pos i).2.ne'] at e ⊢; linear_combination -e
  have bound i : s*(m-f i j)≤M-F i j := by
    rw [exp]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pos i).1).mpr (small i)) (sub_nonneg.mpr (rem
        i))
  have top : M≤s*m := by
    have h := exp a
    rw [zero,sub_zero,sa,mul_div_cancel_right₀ _ (pos a).1.ne'] at h
    nlinarith only [h,mul_nonneg ps.le (nn a j).1]
  have rev : (∑ i,(M-F i j))≤∑ i,s*(m-f i j) := by
    rw [←mul_sum,sum_sub_distrib,sum_sub_distrib]; simp only [sum_const,card_univ,nsmul_eq_mul]
    change (Fintype.card I:ℝ)*M-M≤s*((Fintype.card I:ℝ)*m-m)
    have hn : 1<(Fintype.card I:ℝ) := by exact_mod_cast sz
    nlinarith only [mul_nonneg (sub_pos.mpr hn).le (sub_nonneg.mpr top)]
  have tight := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ ↦ bound i)).mp (le_antisymm (sum_le_sum
      (fun i _ ↦ bound i)) rev)
  have full i (ne : s*(1-w i)≠1-W i) : f i j=m := by
    have e := (tight i (mem_univ _)).trans (exp i); have strict := lt_of_le_of_ne (small i) ne
    by_contra diff
    exact (mul_lt_mul_of_pos_right ((lt_div_iff₀ (pos i).1).mpr strict) (sub_pos.mpr
        (lt_of_le_of_ne (rem i) diff))).ne e
  by_contra! ne; have bfull := full b ne.1; have cfull := full c ne.2
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i ↦ f i j) (subset_univ ({b,c}:Finset I)) (fun
      i _ _ ↦ (nn i j).1)
  rw [sum_pair bc] at h; change f b j+f c j≤m at h; linarith only [h,bfull,cfull,pm]

/-- **One forbidden output per candidate row is sufficient without known anchor labels.**
There are finitely many inputs, at least three, and strictly interior normalized
priors. Both nonnegative joint tables have positive output marginals and every
row of each has a zero somewhere, possibly in completely different columns in
the two fits. All single-row exclusion readings then fix the priors and joint
tables. With two inputs even deterministic disjoint outputs can hide a different
prior. If there are no row holes, a common output profile hides any interior
prior even with many inputs. The result does not require a square channel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a black-box mean. This inverse uses
only conditional output distributions and does not presume known input weights. -/
theorem identify {I J : Type*} [Fintype I] (a b c : I) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (w W : I → ℝ) (f F : I → J → ℝ) (unit : (∑ i, w i) = 1 ∧ (∑ i, W i) = 1)
    (pri : ∀ i, w i ∈ Set.Ioo (0 : ℝ) 1 ∧ W i ∈ Set.Ioo (0 : ℝ) 1) (nn : ∀ i j, 0 ≤ f i j ∧ 0 ≤ F
        i j)
    (pm : ∀ j, 0 < (∑ i, f i j) ∧ 0 < (∑ i, F i j)) (holes : ∀ i, (∃ j, f i j = 0) ∧ ∃ j, F i j =
        0) :
    ((∀ i j, deck w f i j = deck W F i j) ↔ w = W ∧ f = F) ∧
      (∀ (y : J → ℝ) i j,deck w (fun i j ↦ w i*y j) i j=deck W (fun i j ↦ W i*y j) i j) ∧
      (let u := fun t : Bool ↦ if t then (1/3:ℝ) else 2/3;
       let v := fun t : Bool ↦ if t then (1/4:ℝ) else 3/4
       ∀ i j : Bool,deck u (fun i j ↦ if i=j then u i else 0) i j=deck v (fun i j ↦ if i=j then v
           i else 0) i j) := by
  classical
  have sz := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial I from ⟨a,b,ab⟩)
  have pos i := And.intro (sub_pos.mpr (pri i).1.2) (sub_pos.mpr (pri i).2.2)
  refine ⟨⟨?_,by rintro ⟨rfl,rfl⟩; simp⟩,?_,?_⟩
  · intro obs; let r := fun i ↦ (1-W i)/(1-w i); have rp i : 0<r i := div_pos (pos i).2 (pos i).1
    have val i : r i*(1-w i)=1-W i := div_mul_cancel₀ _ (pos i).1.ne'
    obtain ⟨i,_,low⟩ := exists_min_image (univ : Finset I) r ⟨a,mem_univ _⟩
    obtain ⟨k,_,high⟩ := exists_max_image (univ : Finset I) r ⟨a,mem_univ _⟩
    have lows t : r i≤r t := low t (mem_univ _); have highs t : r t≤r k := high t (mem_univ _)
    have flat : r i=r k := by
      by_contra diff; have ik : i≠k := fun z ↦ diff (congrArg r z)
      obtain ⟨j,ij,kj⟩ : ∃ j,i≠j ∧ k≠j := by
        by_cases h : i=a <;> by_cases t : k=a <;> by_cases l : i=b <;> by_cases m : k=b
        all_goals first
          | exact ⟨a,by grind,by grind⟩
          | exact ⟨b,by grind,by grind⟩
          | exact ⟨c,by grind,by grind⟩
      have mincase := extremum w W f F pos nn (fun j ↦ (pm j).1) (fun t ↦ (holes t).2) sz obs i k
          j kj (r i) (val i).symm (fun t ↦ (le_div_iff₀ (pos t).1).mp (lows t))
      have invbound t : (1/r k)*(1-W t)≤1-w t := by
        rw [←val t]
        field_simp [(rp k)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (highs t)) (pos t).1.le]
      have invval : 1-w k=(1/r k)*(1-W k) := by rw [←val k]; field_simp [(rp k).ne']
      have maxcase := extremum W w F f (fun t ↦ (pos t).symm) (fun t l ↦ (nn t l).symm) (fun j ↦
          (pm j).2) (fun t ↦ (holes t).1) sz (fun t l ↦ (obs t l).symm) k i j ij (1/r k) invval
          invbound
      have mn t (z : r i*(1-w t)=1-W t) : r i=r t := mul_right_cancel₀ (pos t).1.ne' (z.trans
          (val t).symm)
      have mx t (z : (1/r k)*(1-W t)=1-w t) : r t=r k := by
        rw [←val t] at z
        field_simp [(rp k).ne'] at z
        apply mul_right_cancel₀ (pos t).1.ne'
        linear_combination z
      rcases mincase with u|u <;> rcases maxcase with v|v <;> grind
    have all t : r t=r i := le_antisymm ((highs t).trans flat.ge) (lows t)
    have e := sum_congr (s₁:=univ) rfl (fun t _ ↦ val t); simp_rw [all] at e
    rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,unit.1,unit.2] at e
    have denom : 0<(∑ _ : I,(1:ℝ))-1 := by
      simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,sub_pos] using (show
          (1:ℝ)<(Fintype.card I:ℝ) by exact_mod_cast sz)
    have one : r i=1 := by apply mul_right_cancel₀ denom.ne'; linear_combination e
    have wEq : w=W := funext fun t ↦ by
      have z := val t
      rw [all,one,one_mul] at z
      linarith only [z]
    subst W; refine ⟨rfl,?_⟩; funext t j; have h k := (div_left_inj₀ (pos k).1.ne').mp (obs k j)
    have total := sum_congr (s₁:=univ) rfl (fun k _ ↦ h k)
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at total
    have hn : 1<(Fintype.card I:ℝ) := by exact_mod_cast sz
    have equal : (∑ k,f k j)=∑ k,F k j := by
      apply mul_left_cancel₀ (sub_pos.mpr hn).ne'
      linear_combination total
    linarith only [h t,equal]
  · intro y i j
    dsimp only [deck]
    rw [←sum_mul,←sum_mul,unit.1,unit.2,one_mul]
    field_simp [(pos i).1.ne',(pos i).2.ne']
  · intro u v i j; cases i <;> cases j <;> norm_num [deck,u,v,Fintype.sum_bool]

end MathlibExt.Probability.WithheldInputChannelHoleRigidity
