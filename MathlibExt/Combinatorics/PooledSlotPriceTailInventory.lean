/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Capacity-price measurements of finite load tails

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, storage at hash addresses, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses hash
addresses and frequency moments. The slot-price experiment and sharp inventory inversion are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PooledSlotPriceTailInventory
open Finset

/-- **Best net service value at a uniform per-slot price.** Each integer tail
height counts scenarios using that slot. Prices and gains are in scenario-count units. With
nonincreasing heights within each bucket, all strictly profitable slots form a valid prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, storage at hash addresses, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan describes
storage of keys at hash addresses. The common slot price and pooled net-benefit readout are
defined here. -/
def profit {I : Type*} (S : Finset I) (K : ℕ) (h : I → ℕ → ℤ) (p : ℤ) :=
  ∑ i ∈ S,∑ k ∈ range K,max 0 (h i k-p)

/-- **A price second difference counts the slots at exactly one tail height.**
Assume a finite number of bins and a finite number of potential slots at each bin. Their
integer tail counts decrease weakly with the slot index. The reported profit is achievable
by prefix purchases and no other purchase can improve it. A three-price difference recovers
the pooled multiplicity of every height. Comparing the whole table with an audit that disables
a named bucket gives its height histogram; monotonicity gives the slot heights in order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, storage at hash addresses, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan considers keys
sharing finite storage. The purchase rule, finite price differences and named tail reconstruction
are proved here. -/
theorem inventory {I : Type*} [Fintype I] [DecidableEq I] (K : ℕ) (h : I → ℕ → ℤ)
    (ord : ∀ i, Antitone (h i)) :
    let gain := fun (P : I → Finset ℕ) (p : ℤ) ↦ ∑ i,∑ j ∈ P i,(h i j-p)
    let legal := fun (P : I → Finset ℕ) ↦ ∀ i,P i⊆range K ∧ ∀ a b,a ≤ b → b∈P i → a∈P i
    let delta := fun (v : ℤ → ℤ) t ↦ v (t-1)-2*v t+v (t+1)
    let height := fun (f : ℕ → ℤ) t ↦ ((range K).filter (fun j ↦ f j=t)).card
    (∀ p,IsGreatest {v | ∃ P,legal P ∧ v=gain P p} (profit univ K h p)) ∧
      (∀ S t,delta (profit S K h) t=∑ i ∈ S,(height (h i) t:ℤ)) ∧
      (∀ i t,delta (profit univ K h) t-delta (profit (univ.erase i) K h) t=height (h i) t) ∧
      ∀ f g : ℕ → ℤ,Antitone f → Antitone g → (∀ t,height f t=height g t) →
        ∀ k,k < K → f k=g k := by
  classical
  intro gain legal delta height
  have dif (S : Finset I) t : delta (profit S K h) t=∑ i ∈ S,(height (h i) t:ℤ) := by
    dsimp [delta,profit,height]; rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib,card_filter,Nat.cast_sum]
    apply sum_congr rfl; intro j _; by_cases eq : h i j=t <;> simp [eq,max_def]; split_ifs <;> omega
  refine ⟨?_,dif,?_,?_⟩
  · intro p; let P := fun i ↦ (range K).filter (fun j ↦ p < h i j)
    have ok : legal P := by
      intro i; refine ⟨filter_subset ..,?_⟩; intro a b le mem; obtain ⟨cap,gt⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt (mem_range.mp cap)),gt.trans_le (ord i le)⟩
    constructor
    · refine ⟨P,ok,?_⟩; apply sum_congr rfl; intro i _; dsimp only [P]; rw [sum_filter]
      apply sum_congr rfl; intro j _; split_ifs <;> omega
    · rintro z ⟨Q,good,rfl⟩; apply sum_le_sum; intro i _
      apply le_trans (sum_le_sum (fun j _ ↦ le_max_right 0 (h i j-p)))
      exact sum_le_sum_of_subset_of_nonneg (good i).1 (fun _ _ _ ↦ le_max_left ..)
  · intro i t; rw [dif,dif]
    have e := sum_erase_add univ (fun j ↦ (height (h j) t:ℤ)) (mem_univ i); omega
  · intro f g hf hg same k cap; have forward (f g : ℕ → ℤ) (hf : Antitone f) (hg : Antitone g)
        (same : ∀ t,height f t=height g t) : f k ≤ g k := by
      by_contra! rev; let T := (range K).image f ∪ (range K).image g
      have counts (v : ℕ → ℤ) (inside : ∀ j∈range K,v j∈T) :
          ∑ t ∈ T,(if g k < t then height v t else 0)=
            ((range K).filter (fun j ↦ g k < v j)).card := by
        dsimp only [height]; simp_rw [card_filter]; rw [← sum_filter]; rw [sum_comm]
        apply sum_congr rfl; intro j hj; simp [inside j hj]
      have eq := (counts f (fun j hj ↦ mem_union_left _ (mem_image_of_mem f hj))).symm.trans
        ((by simp_rw [same] : _=_).trans
          (counts g (fun j hj ↦ mem_union_right _ (mem_image_of_mem g hj))))
      have sub1 : range (k+1)⊆(range K).filter (fun j ↦ g k < f j) := by
        intro j hj; have le : j ≤ k := by simpa using mem_range.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt cap),rev.trans_le (hf le)⟩
      have sub2 : (range K).filter (fun j ↦ g k < g j)⊆range k := by
        intro j hj; apply mem_range.mpr; by_contra! le
        exact (not_lt_of_ge (hg le)) (mem_filter.mp hj).2
      have a := card_le_card sub1; have b := card_le_card sub2; rw [card_range] at a b; omega
    exact le_antisymm (forward f g hf hg same) (forward g f hg hf (fun t ↦ (same t).symm))

end MathlibExt.Combinatorics.PooledSlotPriceTailInventory
