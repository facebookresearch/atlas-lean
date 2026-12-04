/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CriticalBid
import Mathlib.Tactic.NormNum

/-! # Exercises on binary service and critical bids -/

open Set MathlibExt.GameTheory.MechanismDesign.CriticalBid

/-- With a cutoff at three the agent either pays three or pays nothing at a tie,
depending on the allocation. A higher winning bid still pays only three. -/
example : (allocation (Ici 3) 3, payment (Ici 3) 3, payment (Ici 3) 5) = (1, 3, 3) ∧
    (allocation (Ioi 3) 3, payment (Ioi 3) 3, payment (Ioi 3) 5) = (0, 0, 3) := by
  norm_num [allocation, payment, cutoff, csInf_Ioi, csInf_Ici]

/-- A type worth five that understates its value as two loses two units of utility. -/
example : (5 * allocation (Ioi 3) 5 - payment (Ioi 3) 5) -
    (5 * allocation (Ioi 3) 2 - payment (Ioi 3) 2) = 2 := by
  norm_num [allocation, payment, cutoff, csInf_Ioi]

/-- The Myerson formula charges zero at a losing tie, but the full cutoff above it. -/
example : myersonPayment (allocation (Ioi 3)) 3 = 0 ∧
    myersonPayment (allocation (Ioi 3)) 5 = 3 := by
  have hn : Ioi (3 : ℝ) ⊆ Ici 0 := fun _ ht ↦ le_trans (by norm_num : (0 : ℝ) ≤ 3) ht.le
  rw [myersonPayment_eq (IsUpperSet.Ioi 3) hn (by norm_num : (0 : ℝ) ≤ 3),
    myersonPayment_eq (IsUpperSet.Ioi 3) hn (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num [payment, cutoff, csInf_Ioi]

/-- No winner and all nonnegative bids winning are both zero-payment cases, but the
allocations at zero distinguish the two rules. -/
example : (allocation ∅ 0, payment ∅ 5) = (0, 0) ∧
    (allocation (Ici 0) 0, payment (Ici 0) 5) = (1, 0) := by
  norm_num [allocation, payment, cutoff, csInf_Ici]

/-- No payment rule can implement service reserved for the *low* bids. -/
example (p : (Fin 1 → ℝ) → Fin 1 → ℝ) :
    ¬DSIC (fun b i ↦ if b i ≤ 3 then 1 else 0) p := by
  intro h
  have hm := myerson_monotone h 0 (fun _ ↦ 0) (by simp)
    (z := 2) (z' := 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hm

namespace CriticalBidProfileTests

/-- One item; bidder zero wins a tie and bidder one must strictly exceed the rival. -/
private noncomputable def serve (r : Fin 2 → ℝ) (i : Fin 2) : Bool :=
  if i = 0 then decide (r 1 ≤ r 0) else decide (r 0 < r 1)

private theorem monotoneSlice (i : Fin 2) (r : Fin 2 → ℝ) :
    MonotoneOn (fun t ↦ serve (Function.update r i t) i) (Ici 0) := by
  intro s _ t _ hst
  fin_cases i
  · simp [serve, show (1 : Fin 2) ≠ 0 by decide]
    exact fun h ↦ decide_eq_true ((of_decide_eq_true h).trans hst)
  · simp [serve, show (0 : Fin 2) ≠ 1 by decide]
    exact fun h ↦ decide_eq_true ((of_decide_eq_true h).trans_le hst)

/-- Apply the multi-bidder theorem; the cutoff is computed on the opponents' fixed bids. -/
example : DSIC (fun r i ↦ if serve r i then 1 else 0)
    (fun r i ↦ payment (winningReports serve i r) (r i)) :=
  dsic serve fun i r _ ↦ monotoneSlice i r

example : winningReports serve 0 (fun _ ↦ 3) = Ici 3 ∧
    winningReports serve 1 (fun _ ↦ 3) = Ioi 3 := by
  constructor <;> ext t <;> simp [winningReports, serve, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide] <;> intro h <;> linarith

example (v b : ℝ) : v * allocation (Ici 3) b - payment (Ici 3) b ≤
    v * allocation (Ici 3) v - payment (Ici 3) v :=
  truthful (IsUpperSet.Ici _) (fun _ h ↦ le_trans (by norm_num : (0 : ℝ) ≤ 3) h) v b

example (v : ℝ) : 0 ≤ v * allocation (Ioi 3) v - payment (Ioi 3) v ∧ payment (Ioi 3) 0 = 0 :=
  individuallyRational_normalized (W := Ioi 3)
    (fun _ h ↦ le_trans (by norm_num : (0 : ℝ) ≤ 3) h.le) v

example : myersonPayment (allocation (Ici 3)) 3 = 3 ∧
    myersonPayment (allocation ∅) 4 = 0 ∧ myersonPayment (allocation (Ici 0)) 4 = 0 := by
  rw [myersonPayment_eq (IsUpperSet.Ici 3) (fun _ h ↦ le_trans (by norm_num) h) (by norm_num),
    myersonPayment_eq isUpperSet_empty (empty_subset _) (by norm_num),
    myersonPayment_eq (IsUpperSet.Ici 0) (Subset.rfl) (by norm_num)]
  norm_num [payment, cutoff, csInf_Ici]

end CriticalBidProfileTests
