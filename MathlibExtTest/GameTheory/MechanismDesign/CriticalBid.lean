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
