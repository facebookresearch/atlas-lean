/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Cutoff for stopping on the penultimate success of independent unequal bits.**
Index trials backwards, starting with the last, and let $r_j>0$ be their success odds.
A choice of a successful bit wins if exactly one later bit succeeds. For a tail of $k$
trials, let $S_k$ be the sum of its odds, $C_k$ the sum of their pair products and $D_k$
the product of the factors $1+r_j$. At an observed success before this tail, stopping is
optimal exactly when $C_k\le S_k$. Once $C_k>S_k$, every larger tail also calls for
continuation. The optimal win probability is the largest $C_j/D_j$ among terminal
suffixes, attained by taking the first success in a maximizing suffix. All comparisons
allow ties, including the empty suffix where neither action can win.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, places individual biases on independent bit
coordinates. The odds-pair cutoff for selecting a success followed by exactly one more is proved
here. -/
theorem penultimate_success_cutoff (r : ℕ → ℝ) (pr : ∀ j, 0 < r j) :
    let S := fun k => ∑ j∈range k,r j
    let C := fun k => ∑ j∈range k,r j*S j
    let D := fun k => ∏ j∈range k,(1+r j)
    let V : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (0:ℝ) (fun k v => v+r k*max (S k) v)
    (∀ k,(V k≤S k ↔ C k≤S k) ∧ (S k<C k → S (k+1)<C (k+1))) ∧
      ∀ k,IsGreatest {z | ∃ j≤k,z=C j/D j} (V k/D k) := by
  intro S C D V
  have s k : S (k+1)=S k+r k := sum_range_succ ..
  have c k : C (k+1)=C k+r k*S k := sum_range_succ ..
  have d k : D (k+1)=D k*(1+r k) := prod_range_succ ..
  have v k : V (k+1)=V k+r k*max (S k) (V k) := rfl
  have ps k : 0≤S k := sum_nonneg (fun i _ => (pr i).le)
  have pd k : 0<D k := prod_pos (fun i _ => by linarith only [pr i])
  have sq k : C k≤(S k)^2 := by
    induction k with
    | zero => simp [S,C]
    | succ k ih => rw [c,s]; nlinarith only [ih,mul_nonneg (pr k).le (ps k),sq_nonneg (r k)]
  have forward k (gt : S k<C k) : S (k+1)<C (k+1) := by
    have h : 1<S k := by
      by_contra! le; nlinarith only [sq k,gt,mul_nonneg (ps k) (sub_nonneg.mpr le)]
    rw [s,c]; nlinarith only [gt,mul_pos (pr k) (sub_pos.mpr h)]
  have bound k : C k≤V k := by
    induction k with
    | zero => simp [V,C]
    | succ k ih =>
      rw [c,v]; exact add_le_add ih (mul_le_mul_of_nonneg_left (le_max_left ..) (pr k).le)
  have openTail k (h : C k≤S k) : V k=C k := by
    induction k with
    | zero => simp [C,V]
    | succ k ih =>
      have le : C k≤S k := le_of_not_gt (fun g => (forward k g).not_ge h)
      rw [v,c,ih le,max_eq_left le]
  refine ⟨fun k => ⟨⟨fun le => (bound k).trans le,fun le => (openTail k le).le.trans le⟩,
    forward k⟩,?_⟩
  intro k; induction k with
  | zero =>
    refine ⟨⟨0,le_rfl,rfl⟩,?_⟩; rintro _ ⟨j,h,rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ k ih =>
    by_cases h : C k≤S k
    · have e : V (k+1)=C (k+1) := by rw [v,c,openTail k h,max_eq_left h]
      have up : V k/D k≤V (k+1)/D (k+1) := by
        rw [e,openTail k h,c,d,div_le_div_iff₀ (pd _) (mul_pos (pd _) (by linarith only [pr k]))]
        nlinarith only [mul_nonneg (mul_nonneg (pd k).le (pr k).le) (sub_nonneg.mpr h)]
      refine ⟨⟨k+1,le_rfl,by rw [e]⟩,?_⟩
      rintro z ⟨j,hj,rfl⟩; rcases Nat.lt_or_eq_of_le hj with lt|rfl
      · exact (ih.2 ⟨j,by omega,rfl⟩).trans up
      · rw [e]
    · have gt : S k<V k := (lt_of_not_ge h).trans_le (bound k)
      have stay : V (k+1)/D (k+1)=V k/D k := by
        rw [v,d,max_eq_right gt.le]
        field_simp [(pd k).ne',(show 0<1+r k by linarith only [pr k]).ne']
      rw [stay]; obtain ⟨j,hj,e⟩ := ih.1; refine ⟨⟨j,by omega,e⟩,?_⟩
      rintro _ ⟨i,hi,rfl⟩; rcases Nat.lt_or_eq_of_le hi with lt|rfl
      · exact ih.2 ⟨i,by omega,rfl⟩
      · rw [←stay]; exact div_le_div_of_nonneg_right (bound _) (pd _).le

end MathlibExt.Probability
