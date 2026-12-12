/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Minimum financing cost of wages that rule out early exit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DeferredWageEnvelope
open Finset

/-- **Participation at every remaining horizon.** Index pay dates backwards: date zero
is the last payment. When dates $0$ through $i$ remain, quitting gives the worker $u_i$
in present-value units. Wages are nonnegative in those same units, so a schedule $w$
prevents a strictly profitable exit if its first $i+1$ entries sum to at least $u_i$ at
every such horizon. Equality permits the worker to stay; no individual payment cap is imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts future payoffs.
The wage requirements at successive exit opportunities are defined here. -/
def Retains (n : ℕ) (u w : ℕ → ℝ) := (∀ i < n, 0 ≤ w i) ∧ ∀ i < n, u i ≤ ∑ j ∈ range (i + 1), w j

/-- **Price each new reservation layer at its cheapest feasible date.** In reverse time
let $A_0=0$ and $A_{i+1}=\max(A_i,u_i)$. For nonnegative, possibly irregular financing
prices $c_j$, put $p_i=\min_{j≤i}c_j$. The minimum total cost is the sum over $i<n$ of
$p_i(A_{i+1}-A_i)$. It is attained by assigning the entire new layer to any cheapest
remaining date. Contributions assigned to the same date add. The result allows negative
outside options, repeated reservation levels, zero prices and ties between pay dates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, introduces discounted returns.
The least-cost retention schedule with distinct financing prices is proved here. -/
theorem finance (n : ℕ) (u c : ℕ → ℝ) (prices : ∀ i, 0 ≤ c i) :
    let A := fun i => Nat.rec 0 (fun k v => max v (u k)) i
    let a := fun i => A (i + 1) - A i
    let p := fun i => (range (i + 1)).inf' (by simp) c
    let cost := fun w : ℕ → ℝ => ∑ j ∈ range n, c j * w j
    let B := ∑ i ∈ range n, p i * a i
    IsLeast {b | ∃ w, Retains n u w ∧ cost w=b} B ∧
      ∀ f : ℕ → ℕ, (∀ i < n, f i ≤ i ∧ c (f i)=p i) →
        let w := fun j => ∑ i ∈ range n, if f i=j then a i else 0
        Retains n u w ∧ cost w=B := by
  classical
  intro A a p cost B
  have step i : A (i + 1)=max (A i) (u i) := rfl
  have an i : 0 ≤ a i := sub_nonneg.mpr (le_max_left ..)
  have sumA i : (∑ j ∈ range i, a j)=A i := by
    dsimp [a]; rw [sum_range_sub]; change _ - 0=_; ring
  have pn i : 0 ≤ p i := (le_inf'_iff ..).2 (fun j _ => prices j)
  have small i j (h : j ≤ i) : p i ≤ c j := inf'_le c (mem_range.mpr (by omega))
  have dec i : p (i + 1) ≤ p i :=
    (le_inf'_iff ..).2 (fun j h => small _ _ (by have := mem_range.mp h; omega))
  have place (f : ℕ → ℕ) (pick : ∀ i < n, f i ≤ i ∧ c (f i)=p i) :
      let w := fun j => ∑ i ∈ range n, if f i=j then a i else 0
      Retains n u w ∧ cost w=B := by
    intro w; refine ⟨⟨fun j _ => sum_nonneg (fun i _ => by split_ifs <;> simp [an]), ?_⟩, ?_⟩
    · intro k kn; dsimp [w]; rw [sum_comm]; simp_rw [sum_ite_eq]
      apply (show u k ≤ A (k + 1) from le_max_right ..).trans; rw [← sumA (k + 1)]
      calc
        _ = ∑ i ∈ range (k + 1), if f i ∈ range (k + 1) then a i else 0 := by
          apply sum_congr rfl; intro i hi; have z := mem_range.mp hi
          simp [show f i < k + 1 by have h := (pick i (by omega)).1; omega]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono kn)
          (fun i _ _ => by split_ifs <;> simp [an])
    · dsimp [cost, w, B]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i hi
      have h := pick i (mem_range.mp hi)
      have fi : f i ∈ range n := mem_range.mpr (by have := mem_range.mp hi; omega)
      simp_rw [mul_ite, mul_zero]; rw [sum_ite_eq, ite_eq_left fi, h.2]
  refine ⟨⟨?_, ?_⟩, place⟩
  · have pick i := exists_mem_eq_inf' (s := range (i + 1)) (by simp) c
    choose f mem eq using pick
    have v := place f (fun i _ => ⟨by have := mem_range.mp (mem i); omega, (eq i).symm⟩)
    exact ⟨_, v⟩
  · rintro _ ⟨w, ok, rfl⟩
    let S := fun k => ∑ i ∈ range k, w i
    have sz k (kn : k ≤ n) : A k ≤ S k := by
      induction k with
      | zero => simp [S, A]
      | succ k ih =>
        have s := ih (by omega); rw [step]; refine max_le ?_ (ok.2 k (by omega))
        dsimp [S] at s ⊢; rw [sum_range_succ]; linarith [ok.1 k (by omega)]
    have slack k (kn : k ≤ n) : p k * (S k - A k) ≤ ∑ i ∈ range k, p i * (w i - a i) := by
      induction k with
      | zero => simp [S, A]
      | succ k ih =>
        have z := ih (by omega)
        have h := mul_le_mul_of_nonneg_right (dec k) (sub_nonneg.mpr (sz _ kn))
        rw [sum_range_succ]; have ss : S (k + 1)=S k + w k := sum_range_succ ..
        dsimp [a]; rw [ss] at h ⊢; linarith only [z, h]
    have z := slack n le_rfl
    have ge := mul_nonneg (pn n) (sub_nonneg.mpr (sz n le_rfl))
    have b := sum_le_sum (s := range n) (fun i hi => mul_le_mul_of_nonneg_right (small i i le_rfl)
        (ok.1 i (mem_range.mp hi)))
    simp_rw [mul_sub] at z; rw [sum_sub_distrib] at z; dsimp [B, cost]; linarith only [z, ge, b]

end MathlibExt.GameTheory.DeferredWageEnvelope
