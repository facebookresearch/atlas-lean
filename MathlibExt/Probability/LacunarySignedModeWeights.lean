/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Lacunary lag panels for a signed spectrum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan describes symmetric walk modes. The separate radius and
orientation inventory from even and odd observations is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.LacunarySignedModeWeights
open Finset

/-- **Even- and odd-lag readings of a finite paired-radius walk spectrum.** The two
masses $p_r,n_r$ are attached to modes $+r,-r$. Index $k$ means lag $2k$ in the
first arm and lag $2k+1$ in the second. There is no atom at radius zero. For a walk
autocorrelation these masses can be squared projections of the measured observable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan describes the orthogonal mode decomposition of symmetric walk
matrices. The paired-radius finite-lag readouts are defined here. -/
def lag (S : Finset ℝ) (p n : ℝ → ℝ) (k : ℕ) :=
  (∑ r∈S,((p r+n r)*(r^2)^k),∑ r∈S,(r*(p r-n r)*(r^2)^k))

private theorem annihilate (S : Finset ℝ) (pos : ∀ r ∈ S, 0 < r) (v : ℝ → ℝ)
    (z : ∀ k < S.card, (∑ r ∈ S, (v r * (r ^ 2) ^ k)) = 0) : ∀ r∈S,v r=0 := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => simp
  | @insert x T fresh ih =>
    have small k (hk : k<T.card) : (∑ r∈T,((v r*(r^2-x^2))*(r^2)^k))=0 := by
      have h := z k (by rw [card_insert_of_notMem fresh]; omega)
      have g := z (k+1) (by rw [card_insert_of_notMem fresh]; omega)
      rw [sum_insert fresh] at h g
      have row r : v r*(r^2-x^2)*(r^2)^k=v r*(r^2)^(k+1)-x^2*(v r*(r^2)^k) := by ring
      simp only [row,sum_sub_distrib,←mul_sum]; linear_combination g-x^2*h
    have rest r (hr : r∈T) : v r=0 := by
      have a := ih (fun r h ↦ pos r (mem_insert_of_mem h)) _ small r hr
      apply (mul_eq_zero.mp a).resolve_right; intro e
      have h := sub_eq_zero.mp e
      have eq := (pow_left_inj₀ (pos r (mem_insert_of_mem hr)).le (pos x (mem_insert_self ..)).le
        (by decide : 2≠0)).mp h
      exact fresh (eq ▸ hr)
    intro r hr; rcases mem_insert.mp hr with rfl|h
    · have h := z 0 (by simp); rw [sum_insert fresh] at h
      simpa only [pow_zero,mul_one,sum_eq_zero (fun r h ↦ rest r h),add_zero] using h
    · exact rest r h

/-- **The longer even panel locates radii; the shorter odd panel separates both signs.**
The radii in each candidate are positive with strictly positive total mass there.
Even observations are given from index zero through the sum of the support sizes
minus one. Odd observations need only the first reference-support-size indices.
These panels force equal supports and both masses at every occupied radius. At
three fixed radii, the concrete positive-mass perturbation in the last clause leaves
all even readings and the first two odd readings unchanged but changes the third.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan analyzes symmetric walks by signed eigenvalues. The lacunary
positive-radius identification threshold and its missing-odd-lag example are derived here. -/
theorem recover (A B : Finset ℝ) (p n q m : ℝ → ℝ)
    (pa : ∀ r ∈ A, 0 < r ∧ 0 < p r + n r) (pb : ∀ r ∈ B, 0 < r ∧ 0 < q r + m r) :
    (((∀ k<A.card+B.card,(lag A p n k).1=(lag B q m k).1) ∧
      (∀ k<A.card,(lag A p n k).2=(lag B q m k).2)) ↔ A=B ∧ ∀ r∈A,p r=q r ∧ n r=m r) ∧
      (let U : Finset ℝ := {1/4,1/2,3/4}
       let h := fun r : ℝ ↦ if r=1/4 then 5 else if r=1/2 then -4 else 1
       let obs := fun k ↦ lag U (fun _ ↦ 6) (fun _ ↦ 6) k
       let alt := fun k ↦ lag U (fun r ↦ 6+h r) (fun r ↦ 6-h r) k
       (∀ k,(obs k).1=(alt k).1) ∧ obs 0=alt 0 ∧ obs 1=alt 1 ∧ obs 2≠alt 2) := by
  classical
  constructor
  · constructor
    · rintro ⟨ev,od⟩; let U := A∪B
      let w := fun r ↦ (if r∈A then p r+n r else 0)-(if r∈B then q r+m r else 0)
      have extSum (T : Finset ℝ) (sub : T⊆U) (g : ℝ → ℝ) k :
          (∑ r∈U,((if r∈T then g r else 0)*(r^2)^k))=∑ r∈T,(g r*(r^2)^k) := by
        simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
      have sep := annihilate U
        (fun r hr ↦ (mem_union.mp hr).elim (fun h ↦ (pa _ h).1) (fun h ↦ (pb _ h).1)) w (by
        intro k hk; have e := ev k (lt_of_lt_of_le hk (card_union_le A B)); dsimp only [w]
        simp only [sub_mul,sum_sub_distrib,extSum A subset_union_left,extSum B subset_union_right]
        exact sub_eq_zero.mpr e)
      have eq : A=B := by
        ext r; constructor
        · intro a; by_contra b; have h := sep r (mem_union_left _ a)
          simp only [w,ite_eq_left a,ite_eq_right b,sub_zero] at h
          exact (pa r a).2.ne' h
        · intro b; by_contra a; have h := sep r (mem_union_right _ b)
          simp only [w,ite_eq_right a,ite_eq_left b,zero_sub,neg_eq_zero] at h
          exact (pb r b).2.ne' h
      subst B
      have odd := annihilate A (fun r hr ↦ (pa _ hr).1) (fun r ↦ r*((p r-n r)-(q r-m r))) (by
        intro k hk; have e := od k hk; change (∑ r∈A,_)=(∑ r∈A,_) at e
        rw [←sub_eq_zero,←sum_sub_distrib] at e; convert e using 1
        apply sum_congr rfl; intros; ring)
      refine ⟨rfl,?_⟩; intro r hr; have a := sep r (mem_union_left _ hr)
      simp only [w,ite_eq_left hr] at a
      have b := (mul_eq_zero.mp (odd r hr)).resolve_left (pa _ hr).1.ne'; constructor <;> linarith
    · rintro ⟨rfl,h⟩; constructor <;> intro k _ <;> apply sum_congr rfl <;> intro r hr <;>
        rw [(h _ hr).1,(h _ hr).2]
  · dsimp only; constructor
    · intro k; dsimp only [lag]; apply sum_congr rfl; intro r _; ring
    · norm_num [lag,Finset.sum_insert]

end MathlibExt.Probability.LacunarySignedModeWeights
