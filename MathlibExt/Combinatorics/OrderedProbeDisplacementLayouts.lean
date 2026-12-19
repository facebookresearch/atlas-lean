/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal forward-probe displacement layouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. Vadhan discusses collision-free static lookup. This
deterministic placement problem fixes the occupied slots and disallows backward movement; it makes
no claim about online insertion dynamics.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OrderedProbeDisplacementLayouts
open Finset

/-- **Squared displacement of stored keys.** A permutation indicates which sorted home
address supplies the key at each occupied slot. Forward feasibility requires every assigned
home to lie at or before its slot. Summing squared displacements differs from summing probe
counts: it penalizes uneven displacements at a fixed total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. Vadhan describes finite dictionary addressing. This
layout score is for a nonwrapping ordered run of occupied positions. -/
noncomputable def cost {n : ℕ} (slot home : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :=
  ∑ i,(slot i-home (σ i))^2

/-- **Ordered homes minimize quadratic displacements without losing feasibility.** Assume
both home and slot addresses are nondecreasing, and one bijection places every key forward.
Pairing by rank is then also feasible. The total displacement is invariant under any
assignment, but its squared counterpart is least under rank pairing. Equality for another
permutation holds exactly when its home sequence and the slot sequence are similarly ordered:
a strict increase in one may not be paired with a strict decrease in the other. The address
scale can be any real grid. This says nothing about the order of online insertions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. The source chooses an injective static address map.
The feasibility and displacement optimization for a preselected set of slots are derived here. -/
theorem ordered {n : ℕ} (slot home : Fin n → ℝ) (ss : Monotone slot) (sh : Monotone home)
    (σ : Equiv.Perm (Fin n)) (forward : ∀ i, home (σ i) ≤ slot i) :
    (∀ i,home i ≤ slot i) ∧ (∑ i,(slot i-home (σ i)))=∑ i,(slot i-home i) ∧
      cost slot home (Equiv.refl _) ≤ cost slot home σ ∧
      (cost slot home (Equiv.refl _)=cost slot home σ ↔ Monovary slot (home ∘ σ)) := by
  constructor
  · intro i; by_contra! h
    let L := univ.filter (fun j : Fin n ↦ j ≤ i); let T := univ.filter (fun j : Fin n ↦ j < i)
    have sub : L.image σ ⊆ T := by
      intro j hj; obtain ⟨k,hk,rfl⟩ := mem_image.mp hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      have less := (forward k).trans_lt ((ss (mem_filter.mp hk).2).trans_lt h)
      exact lt_of_not_ge (fun le ↦ not_le_of_gt less (sh le))
    have lt : T ⊂ L := by
      apply ssubset_iff_subset_ne.mpr; constructor
      · intro j hj; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.le⟩
      · intro eq; have hit : i ∈ L := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
        rw [← eq] at hit; exact lt_irrefl _ (mem_filter.mp hit).2
    have c := card_le_card sub; rw [card_image_of_injective L σ.injective] at c
    exact (not_lt_of_ge c) (card_lt_card lt)
  · have invariant := Equiv.sum_comp σ home
    have expansion (τ : Equiv.Perm (Fin n)) : cost slot home τ=
        (∑ i,(slot i)^2)+(∑ i,(home i)^2)-2*(∑ i,slot i*home (τ i)) := by
      unfold cost
      simp_rw [show ∀ i,(slot i-home (τ i))^2=(slot i)^2+(home (τ i))^2-2*(slot i*home (τ i)) by
        intro i; ring,
        sum_sub_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp τ (fun i ↦ (home i)^2)]
    have order := ss.monovary sh
    have le := order.sum_mul_comp_perm_le_sum_mul (σ := σ)
    have eq := order.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)
    constructor
    · rw [sum_sub_distrib,sum_sub_distrib,invariant]
    · rw [expansion,expansion]; simp only [Equiv.refl_apply]; refine ⟨by linarith,⟨?_,?_⟩⟩
      · intro h; apply eq.mp; linarith
      · intro h; rw [eq.mpr h]

end MathlibExt.Combinatorics.OrderedProbeDisplacementLayouts
