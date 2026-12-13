/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Total-rate ambiguity of anonymous first and second alarms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent bounded observations. This exponential
race and its inverse from a relative measurement are studied here.
-/

@[expose] public section

namespace MathlibExt.Probability.SecondAlarmRatioInventory
open Finset Polynomial

/-- **Ratio of second-alarm to first-alarm Laplace readings in a finite exponential race.**
At total rate $L$, let $q$ range over the distinct rates left after the winner exits;
$m_q$ clocks each have individual rate $L-q$. Their combined chance of winning is
$m_q(L-q)/L$. The subsequent wait has exponential rate $q$, independent of the first
wait given the winning clock. A common independent reporting delay multiplies both
Laplace readings by the same factor, so it disappears from this ratio. Only positive
transform arguments will be used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent random choices. The two-alarm relative
transform is the local observation model. -/
noncomputable def ratio (L : ℝ) (S : Finset ℝ) (m : ℝ → ℕ) (z : ℝ) :=
  ∑ q ∈ S, ((m q : ℝ)*(L-q)/L*q)/(z+q)

private theorem residue (S T : Finset ℝ) (a b : ℝ → ℝ) (pos : ∀ i ∈ S ∪ T, 0 < i)
    (eq : ∀ z : ℝ, 0 < z → (∑ i∈S,a i/(z+i))=∑ i∈T,b i/(z+i)) (p : ℝ) (hp : p∈S) :
    a p=if p∈T then b p else 0 := by
  classical
  let U := S ∪ T
  let w := fun i ↦ (if i∈S then a i else 0)-(if i∈T then b i else 0)
  let P := ∑ i∈U,C (w i)* ∏ j∈U.erase i,(X+C j : ℝ[X])
  have lift (A : Finset ℝ) (f : ℝ → ℝ) (sub : A⊆U) (z : ℝ) :
      (∑ i∈U,(if i∈A then f i else 0)/(z+i))=∑ i∈A,f i/(z+i) := by
    simp only [ite_div,zero_div,sum_ite_mem,inter_eq_right.mpr sub]
  have poly : P=0 := by
    apply eq_zero_of_infinite_isRoot; apply (Set.Ioi_infinite (0:ℝ)).mono; intro z hz
    have h : (∑ i∈U,w i/(z+i))=0 := by
      simp only [w,sub_div,sum_sub_distrib,lift S a subset_union_left,lift T b
          subset_union_right,eq z hz,sub_self]
    change P.eval z=0; simp only [P,eval_finsetSum,eval_mul,eval_prod,eval_add,eval_X,eval_C]
    rw [←mul_zero (∏ j∈U,(z+j)),←h,mul_sum]; apply sum_congr rfl; intro i hi
    rw [←mul_prod_erase U (fun j ↦ z+j) hi]
    field_simp [show z+i≠0 by linarith [pos i hi,(show 0<z from hz)]]
  have h := congrArg (fun f : ℝ[X] ↦ f.eval (-p)) poly
  simp only [P,eval_finsetSum,eval_mul,eval_prod,eval_add,eval_X,eval_C,eval_zero] at h
  have pu : p∈U := mem_union_left _ hp
  rw [sum_eq_single_of_mem p pu (fun i hi ne ↦ by
    rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,pu⟩) (show -p+p=0 by ring),mul_zero])] at h
  have nz : (∏ j∈U.erase p,(-p+j))≠0 := prod_ne_zero_iff.mpr (fun j hj ↦ by
    have nj := (mem_erase.mp hj).1; exact fun e ↦ nj (by linarith))
  simpa [w,hp] using sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right nz)

/-- **Anonymous alarm ratios allow infinitely many total rates exactly for one rate class.**
Take any finite roster of independent exponential clocks with positive rates and at least
two clocks. Read only the ratio of second-alarm to first-alarm transforms at all positive
arguments. A rival can change every multiplicity, including the total number of clocks.
The set of compatible total rates is finite exactly when the original roster has two or
more distinct individual rates. With only one rate class even the aggregate rate has
infinitely many alternatives. Neither alarm reports the winning names.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies sums of independent random variables. The finiteness
criterion with an unknown clock count and only a relative survey is proved here. -/
theorem finite_iff (L : ℝ) (S : Finset ℝ) (m : ℝ → ℕ) (total : 0 < L)
    (rates : ∀ q ∈ S, 0 < q ∧ q < L ∧ 0 < m q) (mass : (∑ q ∈ S, (m q : ℝ) * (L - q)) = L) :
    let fits := {K : ℝ | ∃ T : Finset ℝ, ∃ n : ℝ → ℕ, 0<K ∧
      (∀ q∈T,0<q ∧ q<K ∧ 0<n q) ∧ (∑ q∈T,(n q:ℝ)*(K-q))=K ∧
      ∀ z : ℝ, 0 < z → ratio L S m z=ratio K T n z}
    fits.Finite ↔ 1<S.card := by
  classical
  intro fits
  constructor
  · intro fin; by_contra! small
    have ne : S.Nonempty := by by_contra! e; simp [e] at mass; linarith
    obtain ⟨q,rfl⟩ := card_eq_one.mp (show S.card=1 by have v := card_pos.mpr ne; omega)
    have qp := (rates q (mem_singleton_self _)).1; simp only [sum_singleton] at mass
    let f := fun j : ℕ ↦ q+q/((j:ℝ)+1)
    have inj : Function.Injective f := by
      intro j k h; change q+q/((j:ℝ)+1)=q+q/((k:ℝ)+1) at h
      have div := add_left_cancel h
      have e := (div_eq_div_iff (by positivity) (by positivity)).1 div
      exact_mod_cast (show (j:ℝ)=(k:ℝ) by nlinarith [mul_left_cancel₀ qp.ne' e])
    apply (Set.infinite_range_of_injective inj) (fin.subset ?_)
    rintro _ ⟨j,rfl⟩; have jf : 0<(j:ℝ)+1 := by positivity
    have more : q<f j := by dsimp [f]; linarith [div_pos qp jf]
    have bal : ((j+2:ℕ):ℝ)*(f j-q)=f j := by dsimp [f]; push_cast; field_simp; ring
    refine ⟨{q},fun _ ↦ j+2,qp.trans more,fun r hr ↦ ?_,by simpa using bal,?_⟩
    · rw [mem_singleton.mp hr]; exact ⟨qp,more,show 0<j+2 by omega⟩
    · intro z _
      simp only [ratio,sum_singleton,mass,bal,div_self total.ne',div_self (qp.trans more).ne']
  · intro large; obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp large
    wlog pq : p<q generalizing p q
    · exact this q hq p hp diff.symm (lt_of_le_of_ne (le_of_not_gt pq) diff.symm)
    let w := (m p:ℝ)*(L-p)/L
    have wp : 0<w := div_pos (mul_pos (by exact_mod_cast (rates p hp).2.2) (sub_pos.mpr (rates
        p hp).2.1)) total
    obtain ⟨N,cap⟩ := exists_nat_gt (w*q/(q-p))
    let f := fun j : ℕ ↦ (j:ℝ)*p/((j:ℝ)-w)
    apply ((Set.finite_le_nat N).image f).subset
    rintro K ⟨T,n,pos,rr,_,obs⟩
    let A := fun i ↦ (m i:ℝ)*(L-i)/L*i; let B := fun i ↦ (n i:ℝ)*(K-i)/K*i
    have rg (i) (hi : i∈S) : i∈T ∧ A i=B i := by
      have us : ∀ j∈S ∪ T,0 < j := by
        intro j hj
        rcases mem_union.mp hj with v|v <;> first | exact (rates j v).1 | exact (rr j v).1
      have e := residue S T A B us obs i hi; by_cases z : i∈T
      · exact ⟨z,by simpa [z] using e⟩
      · have a : 0<A i := mul_pos (div_pos (mul_pos (by exact_mod_cast (rates i hi).2.2)
          (sub_pos.mpr (rates i hi).2.1)) total) (rates i hi).1
        exact False.elim (a.ne' (by simpa [z] using e))
    have pk := (rr p (rg p hp).1).2.1; have qk := (rr q (rg q hq).1).2.1
    have val : w=(n p:ℝ)*(K-p)/K := mul_right_cancel₀ (rates p hp).1.ne' (rg p hp).2
    have id := (eq_div_iff pos.ne').1 val
    have jp : 0<(n p:ℝ) := by exact_mod_cast (rr p (rg p hp).1).2.2
    have pc := (rates p hp).1
    have strictly : w<(n p:ℝ) := by apply (mul_lt_mul_iff_left₀ pos).1; nlinarith [mul_pos jp pc]
    have upper : (n p:ℝ)<w*q/(q-p) := by
      apply (lt_div_iff₀ (sub_pos.mpr pq)).2
      nlinarith [mul_pos (sub_pos.mpr strictly) (sub_pos.mpr qk)]
    refine ⟨n p,show n p≤N by exact_mod_cast (upper.trans cap).le,?_⟩
    dsimp [f]; apply (div_eq_iff (sub_pos.mpr strictly).ne').2; linarith only [id]

end MathlibExt.Probability.SecondAlarmRatioInventory
