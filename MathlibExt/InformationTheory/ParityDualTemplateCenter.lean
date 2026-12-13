/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Dual bounds for a fixed-weight template center

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The count-distance objective with penalties and the sharp parity-dependent subset bound are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ParityDualTemplateCenter
open Finset

/-- **Penalized count distance from a fixed-weight center to a block indicator.**
The templates are indicators of disjoint blocks partitioning the sites. A center
of weight $t$ selects $x_i$ of the $m_i$ sites in block $i$. Its disagreement count
therefore equals $t+m_i-2x_i$ against template $i$; add the named penalty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The fixed-composition count-distance score with block penalties is defined here. -/
def bill {I : Type*} (m fee x : I → ℤ) (t : ℤ) (i : I) := t+m i+fee i-2*x i

/-- **A subset-price dual gives both parity bottlenecks and the attained integer radius.**
All block sizes are nonnegative integers, the template family is finite and nonempty,
and the fixed weight lies between zero and total capacity. Penalties may be signed.
For parity $p$ put $s_i=\lceil(t+m_i+f_i-p)/2\rceil$. The smallest half-budget $k$
allowing every bill at most $2k+p$ is the maximum of the single-site capacity
obstructions and the rounded subset averages below. Taking the cheaper parity gives
the least feasible overall bound, with an integral center attaining feasibility.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses relative distance for codeword comparisons. The
parity-separated minimax center for penalized disjoint templates is derived here. -/
theorem dual {I : Type*} [Fintype I] [Nonempty I] (m fee : I → ℤ) (t : ℤ)
    (nn : ∀ i, 0 ≤ m i) (quota : 0 ≤ t ∧ t ≤ ∑ i, m i) :
    let s := fun p i ↦ (t+m i+fee i-p+1)/2
    let cap := fun p ↦ univ.sup' univ_nonempty (fun i ↦ s p i-m i)
    let cut := fun p (S : Finset I) ↦ if S.Nonempty then -((t-∑ i∈S,s p i)/(S.card:ℤ)) else cap p
    let price := fun p ↦ max (cap p) (univ.sup' univ_nonempty (cut p))
    let ok := fun B ↦ ∃ x : I → ℤ,(∑ i,x i)=t ∧ ∀ i,0≤x i ∧ x i≤m i ∧ bill m fee x t i≤B
    (∀ p k : ℤ,ok (2*k+p) ↔ price p≤k) ∧ IsLeast {B | ok B} (min (2*price 0) (2*price 1+1)) := by
  classical
  intro s cap cut price ok
  have fill (S : Finset I) (c : I → ℤ) (pos : ∀ i,0≤c i) (n : ℤ) (hn : 0≤n)
      (bound : n≤∑ i∈S,c i) : ∃ x : I → ℤ,(∑ i∈S,x i)=n ∧ ∀ i∈S,0≤x i ∧ x i≤c i := by
    induction S using Finset.induction_on generalizing n with
    | empty => simp only [sum_empty] at bound; exact ⟨fun _ ↦ 0,by simp; omega,by simp⟩
    | @insert i S fresh ih =>
      rw [sum_insert fresh] at bound; let y := min n (c i)
      have le : 0≤∑ j∈S,c j := sum_nonneg (fun j _ ↦ pos j)
      obtain ⟨x,val,h⟩ := ih (n-y) (by dsimp [y]; omega) (by dsimp [y]; omega)
      refine ⟨Function.update x i y,?_,?_⟩
      · rw [sum_insert fresh,Function.update_self]; have same : ∀ j∈S,Function.update x i y j=x j :=
          fun j hj ↦ Function.update_of_ne (by rintro rfl; contradiction) ..
        rw [sum_congr rfl same,val]; ring
      · intro j hj; rcases mem_insert.mp hj with rfl|hS
        · rw [Function.update_self]; exact ⟨le_min hn (pos _),min_le_right ..⟩
        · rw [Function.update_of_ne (by rintro rfl; contradiction)]; exact h _ hS
  have split p k : ok (2*k+p) ↔ price p≤k := by
    let low := fun i ↦ max 0 (s p i-k)
    have localBound i (v : ℤ) : (0≤v ∧ t+m i+fee i-2*v≤2*k+p) ↔ low i≤v := by dsimp [low,s]; omega
    have primal : ok (2*k+p) ↔ (∀ i,low i≤m i) ∧ (∑ i,low i)≤t := by
      constructor
      · rintro ⟨x,sum,h⟩; have lb i := (localBound i (x i)).mp ⟨(h i).1,(h i).2.2⟩
        exact ⟨fun i ↦ (lb i).trans (h i).2.1,sum ▸ sum_le_sum (fun i _ ↦ lb i)⟩
      · rintro ⟨fits,mass⟩; obtain ⟨x,sum,h⟩ := fill univ (fun i ↦ m i-low i)
          (fun i ↦ sub_nonneg.mpr (fits i)) (t-∑ i,low i) (by omega)
          (by rw [sum_sub_distrib]; omega)
        refine ⟨fun i ↦ x i+low i,by rw [sum_add_distrib,sum]; ring,?_⟩; intro i
        obtain ⟨p1,p2⟩ := h i (mem_univ i)
        change x i≤m i-low i at p2
        obtain ⟨w,z⟩ := (localBound i (x i+low i)).mpr (by omega)
        exact ⟨w,(le_sub_iff_add_le.mp p2),z⟩
    rw [primal]; change _ ↔ max (cap p) (univ.sup' univ_nonempty (cut p))≤k
    simp only [max_le_iff,sup'_le_iff,mem_univ,true_implies]
    have one : cap p≤k ↔ ∀ i,low i≤m i := by
      simp only [cap,sup'_le_iff,mem_univ,true_implies]; dsimp only [low]
      constructor <;> intro h i <;> specialize h i <;> have v := nn i <;> omega
    have ceilBound (S : Finset I) (hS : S.Nonempty) : cut p S≤k ↔ (∑ i∈S,(s p i-k))≤t := by
      have pc : (0:ℤ)<S.card := by exact_mod_cast card_pos.mpr hS
      dsimp only [cut]; rw [ite_eq_left hS,neg_le,Int.le_ediv_iff_mul_le pc,sum_sub_distrib]
      simp only [sum_const,nsmul_eq_mul]; constructor <;> intro h <;> nlinarith only [h]
    constructor
    · rintro ⟨fits,mass⟩; refine ⟨one.mpr fits,?_⟩; intro S; by_cases hS : S.Nonempty
      · apply (ceilBound S hS).mpr; apply le_trans (sum_le_sum (fun i _ ↦ le_max_right 0 (s p i-k)))
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ ↦ le_max_left ..)).trans
          mass
      · dsimp only [cut]; rw [ite_eq_right hS]; exact one.mpr fits
    · rintro ⟨c,h⟩; refine ⟨one.mp c,?_⟩; let S := univ.filter (fun i ↦ 0<s p i-k)
      have form : (∑ i,low i)=∑ i∈S,(s p i-k) := by
        dsimp only [S]; rw [sum_filter]; apply sum_congr rfl; intro i _
        dsimp [low]; split <;> omega
      rw [form]; by_cases hS : S.Nonempty
      · exact (ceilBound S hS).mp (h S)
      · rw [not_nonempty_iff_eq_empty.mp hS,sum_empty]; exact quota.1
  refine ⟨split,?_,?_⟩
  · rcases le_total (2*price 0) (2*price 1+1) with h|h
    · rw [min_eq_left h]; simpa using (split 0 _).mpr (le_refl (price 0))
    · rw [min_eq_right h]; exact (split 1 _).mpr le_rfl
  · intro B h; change ok B at h; have eq : B=2*(B/2)+B%2 := by omega
    rw [eq] at h; have lo := (split _ _).mp h
    rcases (show B%2=0 ∨ B%2=1 by omega) with z|z <;> rw [z] at lo <;> omega

end MathlibExt.InformationTheory.ParityDualTemplateCenter
