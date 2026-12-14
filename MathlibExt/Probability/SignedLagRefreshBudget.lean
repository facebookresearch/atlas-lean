/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Common refresh capacity from signed autocorrelation modes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds contraction under powers of a regular
walk. The universal obstruction and reversible realization from signed lag powers are local.
-/

@[expose] public section

namespace MathlibExt.Probability.SignedLagRefreshBudget
open Finset

private def op {S : Type*} [Fintype S] (K : S → S → ℝ) (f : S → ℝ) (i : S) := ∑ j,K i j*f j

/-- **Even-lag correlations bound the hidden walk's common refresh probability.**
A finite hidden transition table dominates the same nonnegative destination masses in
all rows, totaling $1-a$ with $0≤a≤1$. A score of magnitude at most one has mean zero
under a specified starting probability law. Its product with the score after $2n$
steps has mean equal, at every such lag, to a specified finite sum of positive weights
times signed rates to power $2n$. Every rate has magnitude at most $a$. The algebra also
    permits signed common lower bounds. Neither a
stationary starting law nor a reversible competitor is required. Cancellation at odd
lags cannot increase the admissible common refresh mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds regular-walk contraction at
successive powers. The constraint on any hidden realization of the observed even lags is proved
here. -/
theorem obstruction {S I : Type*} [Fintype S] [Fintype I] (K : S → S → ℝ) (d p f : S → ℝ)
    (a : ℝ) (w r : I → ℝ) (mass : ∑ j, d j = 1 - a)
    (rows : ∀ i, ∑ j, K i j = 1) (minor : ∀ i j, d j ≤ K i j) (pp : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (bound : ∀ i, |f i| ≤ 1) (mean : ∑ i, p i * f i = 0) (wp : ∀ i, 0 < w i)
    (data : ∀ n : ℕ,(∑ i,p i*f i*((fun g i ↦ ∑ j,K i j*g j)^[2*n] f) i)=∑ j,w j*r j^(2*n)) :
    ∀ j,|r j|≤a := by
  classical
  obtain ⟨s⟩ : Nonempty S := by by_contra! empty; let _ := empty; simp at norm
  have remn i : (∑ j,(K i j-d j))=a := by rw [sum_sub_distrib,rows,mass]; ring
  have ap : 0≤a := remn s ▸ sum_nonneg (fun j _ ↦ sub_nonneg.mpr (minor s j))
  have pieces (n : ℕ) : ∃ c : ℝ, ∀ i,|((op K)^[n] f) i-c|≤a^n := by
    induction n with
    | zero => exact ⟨0,by simpa using bound⟩
    | succ n ih =>
      obtain ⟨c,err⟩ := ih; let u := (op K)^[n] f
      refine ⟨c+∑ j,d j*(u j-c),?_⟩; intro i
      have iden : op K u i-(c+∑ j,d j*(u j-c))=∑ j,(K i j-d j)*(u j-c) := by
        dsimp [op]; simp_rw [sub_mul,mul_sub,sum_sub_distrib,←sum_mul,rows]; ring
      rw [Function.iterate_succ_apply',iden]; apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ j,(K i j-d j)*a^n := sum_le_sum (fun j _ ↦ by
          rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (minor i j))]
          exact mul_le_mul_of_nonneg_left (err j) (sub_nonneg.mpr (minor i j)))
        _ = _ := by rw [←sum_mul,remn,pow_succ]; ring
  have moment (n : ℕ) : (∑ j,w j*r j^(2*n))≤a^(2*n) := by
    obtain ⟨c,err⟩ := pieces (2*n); rw [←data]; change (∑ i,p i*f i*((op K)^[2*n] f) i)≤_
    have iden : (∑ i,p i*f i*(((op K)^[2*n] f) i-c))=(∑ i,p i*f i*((op K)^[2*n] f) i) := by
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mean,zero_mul,sub_zero]
    rw [←iden]; apply le_trans (sum_le_sum (g := fun i ↦ p i*a^(2*n)) ?_) _
    · intro i _; rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (pp i)
      apply (le_abs_self _).trans; rw [abs_mul]
      exact (mul_le_mul (bound i) (err i) (abs_nonneg _) zero_le_one).trans (by simp)
    · rw [←sum_mul,norm,one_mul]
  intro j; by_contra! larger
  have rp : 0 < |r j| := ap.trans_lt larger
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (wp j) (show (a/|r j|)^2<1 by
    have z := (div_lt_one rp).mpr larger
    have y := div_nonneg ap rp.le
    nlinarith only [mul_pos (sub_pos.mpr z) (show 0<1+a/|r j| by linarith)])
  rw [←pow_mul,div_pow,div_lt_iff₀ (pow_pos rp _)] at hn
  have even (x : ℝ) : |x|^(2*n)=x^(2*n) := by rw [pow_mul,pow_mul,sq_abs]
  rw [even] at hn
  have nonneg (i : I) : 0 ≤ w i * r i ^ (2*n) := by
    rw [← even]
    exact mul_nonneg (wp i).le (pow_nonneg (abs_nonneg _) _)
  have one := single_le_sum (s := univ) (fun i _ ↦ nonneg i) (mem_univ j)
  exact (not_lt_of_ge (one.trans (moment n))) hn

private def sign (b : Bool) : ℝ := if b then 1 else -1

/-- **One reversible binary-marked walk attains the signed lag profile at the refresh boundary.**
Take a nonempty finite list of modes with positive masses summing to one. Choose a
retention budget $a$ in $[0,1]$ at least as large as each signed rate's magnitude.
There is a finite stochastic walk on a mode and a bit, reversible for the law giving
each sign half its mode mass. Every row contains at least $1-a$ times this same law.
The stationary mean of the product of the initial sign with its sign at step $n$ is
the supplied mixture of rate powers, at every lag including odd lags. No distinctness
or sign restriction on the modes is needed. In particular the largest absolute rate
itself is feasible, even when both signs of that rate occur and the odd readings cancel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies powers of regular walks. This
reversible realization at the exact refresh boundary for a signed correlation sequence is local.
-/
theorem realize {I : Type*} [Fintype I] (w r : I → ℝ) (a : ℝ) (wp : ∀ i, 0 < w i)
    (norm : ∑ i, w i = 1) (a1 : a ≤ 1) (cap : ∀ i, |r i| ≤ a) :
    let p := fun s : I × Bool ↦ w s.1/2
    let f := fun s : I × Bool ↦ if s.2 then (1:ℝ) else -1
    ∃ K : (I × Bool) → (I × Bool) → ℝ,
      (∀ i,∑ j,K i j=1) ∧ (∀ i j,0≤K i j ∧ (1-a)*p j≤K i j) ∧ (∀ i j,p i*K i j=p j*K j i) ∧
      ∀ n : ℕ,(∑ i,p i*f i*((fun g i ↦ ∑ j,K i j*g j)^[n] f) i)=∑ j,w j*r j^n := by
  classical
  intro p f
  let T := fun (x y : I × Bool) ↦ if y.1=x.1 then (a+sign x.2*sign y.2*r x.1)/2 else 0
  let K := fun x y ↦ (1-a)*p y+T x y
  have prob : (∑ x,p x)=1 := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool,p]
    convert norm using 1; apply sum_congr rfl; intro i _; ring
  have pair (i : I) (b : Bool) : (∑ y,T (i,b) y)=a := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool,T];
    have loc (j : I) : (if j=i then (a+sign b*sign true*r i)/2 else 0)+(if j=i then (a+sign
        b*sign false*r i)/2 else 0)=if j=i then a else 0 := by
      split_ifs <;> norm_num [sign]; ring
    simp_rw [loc]; simp
  have mult (u : I → ℝ) (x : I × Bool) :
      op K (fun y ↦ u y.1*sign y.2) x=(r x.1*u x.1)*sign x.2 := by
    rcases x with ⟨i,b⟩; dsimp only [op,K]; simp_rw [add_mul,sum_add_distrib]
    have avg : (∑ y : I × Bool,p y*(u y.1*sign y.2))=0 := by
      rw [Fintype.sum_prod_type]; simp [p,sign]
    simp_rw [mul_assoc,←mul_sum,avg,mul_zero,zero_add]; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,T,ite_mul,zero_mul]
    have loc (j : I) : (if j=i then (a+sign b*sign true*r i)/2*(u j*sign true) else 0)+(if j=i
        then (a+sign b*sign false*r i)/2*(u j*sign false) else 0)=if j=i then r i*u j*sign b
        else 0 := by
      cases b <;> split_ifs <;> norm_num [sign] <;> ring
    simp_rw [loc]; simp [mul_assoc]
  have it (n : ℕ) : (op K)^[n] f=fun x ↦ r x.1^n*sign x.2 := by
    induction n with
    | zero => funext x; simp [f,sign]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [mult (fun i ↦ r i^n), pow_succ]
      ring
  refine ⟨K,?_,?_,?_,?_⟩
  · rintro ⟨i,b⟩; dsimp only [K]; rw [sum_add_distrib,←mul_sum,prob,pair]; ring
  · rintro ⟨i,b⟩ ⟨j,c⟩; have tpos : 0≤T (i,b) (j,c) := by
      dsimp only [T]
      split_ifs <;> cases b <;> cases c <;> norm_num [sign] <;> linarith only [(abs_le.mp (cap
          i)).1,(abs_le.mp (cap i)).2]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr a1) (div_nonneg (wp j).le (by norm_num)))
        tpos,le_add_of_nonneg_right tpos⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩; dsimp only [K,p,T]; by_cases h : i=j
    · subst j; simp only [ite_true]; ring
    · simp [h,Ne.symm h]; ring
  · intro n; change (∑ i,p i*f i*((op K)^[n] f) i)=_; rw [it,Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _; simp [p,f,sign]; ring

end MathlibExt.Probability.SignedLagRefreshBudget
