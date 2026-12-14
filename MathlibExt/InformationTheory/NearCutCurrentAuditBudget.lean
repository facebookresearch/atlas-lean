/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InformationTheory

private def box (f : ℕ → ℕ → ℤ) (k l : ℕ) := ∑ i ∈ Finset.range k,∑ j ∈ Finset.range l,f i j
private def pulse (c i : ℕ) : ℤ := (if i+1=c then 1 else 0)-(if i=c then 1 else 0)
private def tile (k l i j : ℕ) := pulse k i*pulse l j-pulse l i*pulse k j

private theorem pulse_sum {c : ℕ} (pc : 0 < c) (t : ℕ) :
    (∑ i ∈ Finset.range t,pulse c i)=if t=c then 1 else 0 := by
  induction t with
  | zero => simp [Nat.ne_of_lt pc]
  | succ t ih => rw [Finset.sum_range_succ,ih]; dsimp [pulse]; ring

private theorem tile_box {k l : ℕ} (pk : 0 < k) (pl : 0 < l) (s t : ℕ) :
    box (tile k l) s t=(if s=k ∧ t=l then 1 else 0)-(if s=l ∧ t=k then 1 else 0) := by
  simp only [box,tile,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,pulse_sum pk,
    pulse_sum pl]; split_ifs <;> simp_all

private theorem cell_of_box (f : ℕ → ℕ → ℤ) (i j : ℕ) :
    f i j=box f (i+1) (j+1)-box f i (j+1)-box f (i+1) j+box f i j := by
  dsimp only [box]; rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=fun t =>
    ∑ u ∈ Finset.range j,f t u)]; rw [Finset.sum_range_succ (f:=f i)]; ring

/-- **Only neighboring threshold pairs need direction tags in a banded flow audit.**
An ordered finite state space has $n$ states numbered from zero. A nonnegative integer flow
table has equal incoming and outgoing totals at each state and no jump longer than $b$ sites.
The single-endpoint marginal counts are known. For every two prefix thresholds the meter gives
the forward rectangle count plus its reverse. A selected menu of ordered threshold pairs also
gives the forward count. All compatible tables are identifiable precisely when, for each pair
of distinct internal cuts less than $b$ apart, at least one orientation belongs to the menu.
Each missing such pair hides a stationary alternative with unchanged marginals even if every
other unordered cut pair is oriented. No tag is required at distance exactly $b$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.32, p. 181, for finite-state Markov observations.
Proved here: directional completeness for cumulative banded flows and a localized obstruction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem near_cut_current_audit_budget (n b : ℕ) (E : ℕ → ℕ → Prop) :
    let C := fun (f : ℕ → ℕ → ℤ) k l => ∑ i ∈ Finset.range k,∑ j ∈ Finset.range l,(f i j : ℤ)
    let good := fun (f : ℕ → ℕ → ℤ) => (∀ i < n,∀ j < n,0≤f i j ∧ (i+b < j ∨ j+b < i → f i j=0)) ∧
      ∀ i < n,(∑ j ∈ Finset.range n,f i j)=∑ j ∈ Finset.range n,f j i
    (∀ f g,good f → good g → (∀ k≤n,C f k n=C g k n ∧ C f n k=C g n k) →
      (∀ k≤n,∀ l≤n,C f k l+C f l k=C g k l+C g l k) →
      (∀ k≤n,∀ l≤n,E k l → C f k l=C g k l) → ∀ i < n,∀ j < n,f i j=g i j) ↔
    ∀ k l,0 < k → k < l → l < n → l < k+b → E k l ∨ E l k := by
  classical
  have loc (k i) (p : pulse k i≠0) : i+1=k ∨ i=k := by
    by_contra! h; simp [pulse,h.1,h.2] at p
  have small (k i) : pulse k i=0 ∨ pulse k i=1 ∨ pulse k i= -1 := by
    dsimp [pulse]; split_ifs <;> norm_num
  have bound (k l i j) : -1≤pulse k i*pulse l j ∧ pulse k i*pulse l j≤1 := by
    rcases small k i with e|e|e <;> rw [e] <;> rcases small l j with f|f|f <;> rw [f] <;> norm_num
  constructor
  · intro recover k l pk kl ln near; by_contra! missing; have pl : 0 < l := by omega
    let G := fun i j : ℕ => if i+b < j ∨ j+b < i then (0:ℤ) else 2
    let F := fun i j => G i j+tile k l i j
    have gs (i j) : G i j=G j i := by dsimp [G]; split_ifs <;> omega
    have off (i j : ℕ) (h : i+b < j ∨ j+b < i) : tile k l i j=0 := by
      have van (a c s t : ℕ) (close : a<c ∧ c<a+b) (out : s+b<t ∨ t+b<s) :
          pulse a s*pulse c t=0 := by
        by_contra nz; have u := loc a s (left_ne_zero_of_mul nz)
        have v := loc c t (right_ne_zero_of_mul nz); omega
      dsimp [tile]; rw [van k l i j ⟨kl,near⟩ h,mul_comm (pulse l i),
        van k l j i ⟨kl,near⟩ h.symm,sub_self]
    have g0 (i j : ℕ) : 0≤G i j ∧ (i+b < j ∨ j+b < i → G i j=0) := by
      dsimp [G]; split_ifs with o
      · exact ⟨le_rfl,fun _ => rfl⟩
      · exact ⟨by norm_num,fun h => (o h).elim⟩
    have mat (i j : ℕ) : 0≤F i j ∧ (i+b < j ∨ j+b < i → F i j=0) := by
      by_cases o : i+b < j ∨ j+b < i
      · simp [F,(g0 i j).2 o,off i j o]
      · have u := bound k l i j; have v := bound l k i j
        simp only [F,G,ite_eq_right o,tile]; exact ⟨by omega,fun h => (o h).elim⟩
    have st (i : ℕ) : (∑ j ∈ Finset.range n,G i j)=∑ j ∈ Finset.range n,G j i :=
      Finset.sum_congr rfl fun j _ => gs i j
    have sf (i : ℕ) : (∑ j ∈ Finset.range n,F i j)=∑ j ∈ Finset.range n,F j i := by
      simp only [F,tile,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.sum_mul,pulse_sum pk,pulse_sum pl,st i,ite_eq_right (show n≠k by omega),
        ite_eq_right (show n≠l by omega),mul_zero,zero_mul]
    have rect (s t) : box F s t=box G s t+box (tile k l) s t := by
      simp [F,box,Finset.sum_add_distrib]
    have actual := recover F G ⟨fun i _ j _ => mat i j,fun i _ => sf i⟩
      ⟨fun i _ j _ => g0 i j,fun i _ => st i⟩ (by
        intro s hs; change box F s n=box G s n ∧ box F n s=box G n s
        simp [rect,tile_box pk pl,show n≠k by omega,show n≠l by omega]) (by
        intro s hs t ht; change box F s t+box F t s=box G s t+box G t s
        rw [rect,rect,tile_box pk pl,tile_box pk pl]; split_ifs <;> omega) (by
        intro s hs t ht ed; change box F s t=box G s t; rw [rect,tile_box pk pl]
        split_ifs with h h <;> first | omega | grind)
    have h : box F k l=box G k l := by
      apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
      exact actual i (by have := Finset.mem_range.mp hi; omega)
        j (by have := Finset.mem_range.mp hj; omega)
    rw [rect,tile_box pk pl] at h; simp [kl.ne] at h
  · intro cover f g hf hg margins unordered tags
    have far (F : ℕ → ℕ → ℤ) (zero : ∀ i < n,∀ j < n,i+b < j → F i j=0) {k l : ℕ}
        (kn : k≤n) (ln : l≤n) (sep : k+b≤l) : box F k l=box F k n := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono ln) <;> intros
      all_goals first | rfl | apply zero i (by have := Finset.mem_range.mp hi; omega)
      all_goals simp_all
      omega
    have symm' {k l : ℕ} (kn : k≤n) (ln : l≤n) (eq : box f k l=box g k l) :
        box f l k=box g l k := by
      have h := unordered k kn l ln; change box f k l+box f l k=box g k l+box g l k at h; omega
    have up {k l : ℕ} (kn : k≤n) (ln : l≤n) (ord : k≤l) : box f k l=box g k l := by
      by_cases zz : k=0; · subst k; simp [box]
      by_cases diag : k=l
      · subst l; have h := unordered k kn k kn
        change box f k k+box f k k=box g k k+box g k k at h; omega
      by_cases edge : l=n; · subst l; exact (margins k kn).1
      by_cases outside : k+b≤l
      · rw [far f (fun i ii j jj e => (hf.1 i ii j jj).2 (Or.inl e)) kn ln outside,
          far g (fun i ii j jj e => (hg.1 i ii j jj).2 (Or.inl e)) kn ln outside]
        exact (margins k kn).1
      rcases cover k l (by omega) (by omega) (by omega) (by omega) with e|e
      · exact tags k kn l ln e
      · exact symm' ln kn (tags l ln k kn e)
    have all' (k l) (kn : k≤n) (ln : l≤n) : box f k l=box g k l := by
      rcases le_total k l with h|h
      · exact up kn ln h
      · exact symm' ln kn (up ln kn h)
    intro i hi j hj; rw [cell_of_box f i j,cell_of_box g i j,all' _ _ hi hj,all' _ _ hi.le hj,
      all' _ _ hi hj.le,all' _ _ hi.le hj.le]

end InformationTheory
