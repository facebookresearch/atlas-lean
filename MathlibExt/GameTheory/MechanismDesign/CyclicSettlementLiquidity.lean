/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Opening cash for gross payments on a ring -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicSettlementLiquidity
open Finset

/-- **Gross cash needed before a cycle of payments.** Each participant owes $x_i≥0$ to
its successor. A predecessor's payment can be spent only when its scheduled time is
strictly earlier, so simultaneous payments cannot fund each other in the same batch.
With nonnegative opening balances and no other receipts, the minimum required at a node
is the unpaid part of its obligation, or the full amount if its predecessor has not paid.
The system's opening cash is the sum of these individual minimum balances.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, specifies assets
and claims. The timed gross-payment ring and its liquidity requirement are defined here. -/
def cash {n : ℕ} (x : Fin (n + 1) → ℝ) (r : Fin (n + 1) → ℕ) :=
  let prev := fun i : Fin (n + 1) => if i.val=0 then Fin.last n else ⟨i.val - 1, by omega⟩
  ∑ i, if r (prev i) < r i then max 0 (x i - x (prev i)) else x i

/-- **A sharp liquidity bound and every optimal settlement schedule.** Let $V$ sum the
positive increases in obligation size around a nonempty payment cycle and let $m$ be the
smallest obligation. Any schedule costs $V$ plus one charge for each node that pays no
later than its predecessor; that charge is the smaller of their two obligations. Minimum
opening cash is $V+m$, attainable with distinct payment times starting at a smallest
obligation. A schedule minimizes cash exactly when one such break costs $m$ and every
other break costs zero. With positive obligations there can therefore be only one break;
zero obligations allow further breaks. A cycle of length one uses the same convention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns available
funds and claims. The cycle's liquidity charge and all optimal schedules are proved here. -/
theorem liquidity {n : ℕ} (x : Fin (n + 1) → ℝ) (non : ∀ i, 0 ≤ x i) :
    let pred := fun i : Fin (n + 1) => if i.val=0 then Fin.last n else ⟨i.val - 1, by omega⟩
    let V := ∑ i, max 0 (x i - x (pred i)); let m := univ.inf' univ_nonempty x
    let fee := fun (r : Fin (n + 1) → ℕ) i => if r i ≤ r (pred i) then min (x i) (x (pred i)) else 0
    (∀ r, cash x r=V+∑ i, fee r i) ∧ IsLeast {q | ∃ r, cash x r=q} (V + m) ∧
      (∃ r : Fin (n + 1) → ℕ, Function.Injective r ∧ cash x r=V + m) ∧ ∀ r,
        cash x r=V + m ↔ ∃ k, r k ≤ r (pred k) ∧ fee r k=m ∧ ∀ i, i ≠ k → fee r i=0 := by
  classical
  intro pred V m fee
  have decomp r : cash x r=V+∑ i, fee r i := by
    dsimp only [cash, V]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    change (if r (pred i) < r i then _ else _)=_; dsimp only [fee]
    by_cases h : r i ≤ r (pred i)
    · rw [ite_eq_left h, ite_eq_right h.not_gt]; grind [non i, non (pred i)]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h)]; ring
  have pos r i : 0 ≤ fee r i := by
    dsimp [fee]; split_ifs
    · exact le_min (non _) (non _)
    · rfl
  have low i : m ≤ x i := inf'_le x (mem_univ i)
  have cheap r i (h : r i ≤ r (pred i)) : m ≤ fee r i := by
    dsimp [fee]; rw [ite_eq_left h]; exact le_min (low i) (low _)
  have ge r : V + m ≤ cash x r := by
    obtain ⟨i, _, first⟩ := exists_min_image univ r univ_nonempty; rw [decomp]
    have l := cheap r i (first (pred i) (mem_univ _))
    have h := single_le_sum (fun j (_ : j ∈ univ) => pos r j) (mem_univ i)
    linarith
  obtain ⟨k, _, km⟩ := exists_mem_eq_inf' univ_nonempty x
  change m=x k at km
  let rank := fun i : Fin (n + 1) => if k.val ≤ i.val then i.val - k.val else n + 1 - k.val + i.val
  have inj : Function.Injective rank := by
    intro i j h; apply Fin.ext; dsimp [rank] at h; split_ifs at h <;> omega
  have earlier i (diff : i ≠ k) : rank (pred i) < rank i := by
    have ne : i.val ≠ k.val := fun e => diff (Fin.ext e)
    dsimp [rank, pred]; split_ifs <;> simp_all only [Fin.val_last] <;> omega
  have fk : fee rank k=m := by
    have zero : rank k=0 := by simp [rank]
    dsimp only [fee]; rw [zero, ite_eq_left (Nat.zero_le _),← km, min_eq_left (low _)]
  have other i (ne : i ≠ k) : fee rank i=0 := by simp [fee, (earlier i ne).not_ge]
  have sumOne (r : Fin (n + 1) → ℕ) j (hj : fee r j=m) (off : ∀ i, i ≠ j → fee r i=0) :
      ∑ i, fee r i=m := by
    rw [← hj]; exact sum_eq_single j (fun i _ ne => off i ne) (by simp)
  have att : cash x rank=V + m := by rw [decomp, sumOne _ _ fk other]
  refine ⟨decomp,⟨⟨rank, att⟩, by rintro _ ⟨r, rfl⟩; exact ge r⟩,⟨rank, inj, att⟩, ?_⟩
  intro r; constructor
  · intro eq; obtain ⟨j, _, first⟩ := exists_min_image univ r univ_nonempty
    have br := first (pred j) (mem_univ _)
    have sum : ∑ i, fee r i=m := by linarith only [eq, decomp r]
    have lb := cheap r j br; have ub := single_le_sum (fun i (_ : i ∈ univ) => pos r i) (mem_univ j)
    have same : fee r j=m := by linarith only [sum, lb, ub]
    refine ⟨j, br, same, ?_⟩; intro i ne
    have z := sum_erase_add univ (fee r) (mem_univ j)
    have er : ∑ x ∈ univ.erase j, fee r x=0 := by linarith only [sum, same, z]
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => pos r i)).1 er i (mem_erase.mpr ⟨ne, mem_univ _⟩)
  · rintro ⟨j, _, h, off⟩; rw [decomp, sumOne r j h off]

end MathlibExt.GameTheory.CyclicSettlementLiquidity
