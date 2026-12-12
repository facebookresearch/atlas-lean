/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Counterfactual pivot prices with elastic procurement quantity -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ElasticProcurementCutoff
open Finset

/-- **Surplus from a unit procurement order.** Each supplier can deliver one interchangeable
unit. List asks $c_0,c_1,\ldots$ from cheapest to dearest, and the buyer's marginal benefits
$v_0,v_1,\ldots$ from largest to smallest. The best surplus at quantity $q$ is the value of
the first $q$ units less the first $q$ asks. The empty order has surplus zero. Only indices
below the available supplier count are used in comparing feasible orders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.1.2, p. 268, illustrates procurement,
and §15.3, p. 269, uses social surplus. The elastic order surplus is defined here. -/
def surplus (v c : ℕ → ℝ) (q : ℕ) := ∑ j ∈ range q, (v j - c j)

private theorem peak (v c : ℕ → ℝ) (vd : Antitone v) (cu : Monotone c) (q : ℕ)
    (early : ∀ j < q, c j ≤ v j) (late : v q ≤ c q) : ∀ t, surplus v c t ≤ surplus v c q := by
  have inc n (h : n < q) : surplus v c n ≤ surplus v c (n + 1) := by
    dsimp [surplus]; rw [sum_range_succ]; linarith [early n h]
  have dec n (h : q ≤ n) : surplus v c (n + 1) ≤ surplus v c n := by
    dsimp [surplus]; rw [sum_range_succ]; linarith [vd h, cu h]
  intro t; rcases le_total t q with le|le
  · have reach (k : ℕ) (hk : t + k ≤ q) : surplus v c t ≤ surplus v c (t + k) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (by omega)).trans (inc (t + k) (by omega))
    simpa [Nat.add_sub_of_le le] using reach (q - t) (by omega)
  · induction t, le using Nat.le_induction with
    | base => exact le_rfl
    | succ t lt ih => exact (dec _ lt).trans ih

/-- **Elastic procurement pivot cutoff.** Assume there are more than $k+1$ suppliers and
that the buyer purchases the first $k+1$: marginal unit $k$ is worth at least its ask, and
unit $k+1$ is worth at most its ask. Equalities need no strict tie convention once this
allocation is selected. Remove any selected supplier $i$. An optimal counterfactual order
has $k$ units if the next ask is at least $v_k$, and $k+1$ units if it is lower. Both are
optimal on equality. The selected supplier's pivot payment, its ask plus the surplus loss
from removing it, is $\min(v_k,c_{k+1})$, independent of its rank within the winners.
This is a payment per delivered unit, not the sum paid to all suppliers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.1.2, p. 268, concerns a supplier
auction, and §15.3, p. 269, describes pivot pricing. The elastic cutoff is proved here. -/
theorem cutoff (v c : ℕ → ℝ) (vd : Antitone v) (cu : Monotone c) (N k i : ℕ)
    (room : k + 1 < N) (selected : i ≤ k) (take : c k ≤ v k) (stop : v (k + 1) ≤ c (k + 1)) :
    let alt := fun j => c (if j < i then j else j + 1)
    let q := if v k ≤ c (k + 1) then k else k + 1
    (∀ t ≤ N, surplus v c t ≤ surplus v c (k + 1)) ∧ q < N ∧
      (∀ t < N, surplus v alt t ≤ surplus v alt q) ∧
      (v k=c (k + 1) → surplus v alt k=surplus v alt (k + 1)) ∧
      c i + (surplus v c (k + 1) - surplus v alt q)=min (v k) (c (k + 1)) := by
  intro alt q
  have au : Monotone alt := by intro x y h; apply cu; split_ifs <;> omega
  have early j (h : j ≤ k) := (cu h).trans (take.trans (vd h))
  have prior j (h : j < k) : alt j ≤ v j := by
    dsimp [alt]; split_ifs with e
    · exact early j h.le
    · exact (cu (by omega : j + 1 ≤ k)).trans (take.trans (vd h.le))
  have ck : alt k=c (k + 1) := by simp [alt, not_lt.mpr selected]
  have after : v (k + 1) ≤ alt (k + 1) := by
    simp only [alt, show ¬ (k + 1 < i) by omega, ite_false]
    exact stop.trans (cu (by omega))
  have best : ∀ t, surplus v alt t ≤ surplus v alt q := by
    dsimp only [q]; split_ifs with low
    · exact peak _ _ vd au k prior (ck ▸ low)
    · apply peak _ _ vd au (k + 1) _ after
      intro j hj; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h|rfl
      · exact prior j h
      · rw [ck]; exact le_of_not_ge low
  have sums (t : ℕ) (le : i ≤ t) : (∑ j ∈ range t, alt j) + c i=∑ j ∈ range (t + 1), c j := by
    induction t, le using Nat.le_induction with
    | base =>
      rw [sum_range_succ]; congr 1; apply sum_congr rfl; intro j hj; simp [alt, mem_range.mp hj]
    | succ t le ih =>
      rw [sum_range_succ (n := t), sum_range_succ (n := t + 1)]
      have h : alt t=c (t + 1) := by simp [alt, not_lt.mpr le]
      linarith
  have rem : c i + (surplus v c (k + 1) - surplus v alt k)=v k := by
    dsimp [surplus]; simp only [sum_sub_distrib]; rw [sum_range_succ v]; linarith [sums k selected]
  have step : surplus v alt (k + 1)=surplus v alt k + (v k - c (k + 1)) := by
    simp only [surplus, sum_range_succ, ck]
  refine ⟨fun t _ => peak _ _ vd cu _ (fun j h => early j (by omega)) stop t, ?_,
    fun t _ => best t, ?_, ?_⟩
  · dsimp [q]; split_ifs <;> omega
  · intro eq; rw [step, eq, sub_self, add_zero]
  · dsimp [q]; split_ifs with h
    · rw [min_eq_left h]; exact rem
    · rw [min_eq_right (le_of_not_ge h), step]; linarith

end MathlibExt.GameTheory.ElasticProcurementCutoff
