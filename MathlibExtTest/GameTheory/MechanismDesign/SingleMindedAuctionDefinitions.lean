/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleMindedAuctionDefinitions
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the single-minded auction definitions

Through the specification of `singleMindedAuctionDefinitions`, with goods `Fin 2` and bidders
`Fin 2`:

* an award that contains the true request is worth the true value, and an award that misses a
  good of the true request is worth nothing;
* a winner receives its reported request and a loser nothing;
* a truthful winner gets its value minus its payment, and a winner whose report omits a good of
  its true request gets minus its payment;
* the rule in which nobody wins and nobody pays is exact, and the rule in which every bidder wins
  is not exact when the two bidders report the same request;
* the rule in which every bidder always wins is strictly value monotone, with critical value `0`,
  and the rule in which nobody wins has no critical value;
* a rule in which bidder `0` wins only with the full request `{0, 1}` is not strictly value
  monotone, since the smaller request `{0}` loses at every bid.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleMindedAuctionDefinitions

open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.SingleMinded

-- The definitions for the goods `Fin 2` and the bidders `Fin 2`.
private noncomputable abbrev D : AuctionDefinitions (Fin 2) (Fin 2) :=
  singleMindedAuctionDefinitions (Fin 2) (Fin 2)

-- The request `{0}`.
private def r0 : Request (Fin 2) := ⟨{0}, Finset.singleton_nonempty 0⟩

-- The full request `{0, 1}`.
private def r01 : Request (Fin 2) := ⟨{0, 1}, ⟨0, by simp⟩⟩

-- An award that contains the true request is worth the true value.
example : D.value (r0, 3) {0, 1} = 3 := by
  rw [D.value_spec]
  simp [r0]

-- An award that misses a good of the true request is worth nothing.
example : D.value (r01, 3) {0} = 0 := by
  rw [D.value_spec]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

-- A winner receives its reported request and a loser nothing.
example (reports : Fin 2 → BidderType (Fin 2)) :
    D.award reports {0} 0 = (reports 0).1.val ∧ D.award reports {0} 1 = ∅ := by
  simp [D.award_spec]

-- A truthful winner gets its value minus its payment.
example (p : Fin 2 → ℝ) : D.utility (r0, 3) (fun _ ↦ (r0, 3)) {0} p 0 = 3 - p 0 := by
  rw [D.utility_spec]
  simp [Taxation.quasilinearUtility, D.value_spec, D.award_spec]

-- A winner whose report omits a good of its true request gets minus its payment.
example (p : Fin 2 → ℝ) : D.utility (r01, 3) (fun _ ↦ (r0, 3)) {0} p 0 = -p 0 :=
  D.utility_missing_good _ _ _ _ _ (by simp) (by decide)

-- Nobody wins and nobody pays: the rule is exact.
example : D.isExact (fun _ ↦ ∅) (fun _ _ ↦ 0) := by
  rw [D.isExact_spec]
  simp

-- Everybody wins: the rule is not exact when both bidders report `{0}`.
example : ¬ D.isExact (fun _ ↦ Finset.univ) (fun _ _ ↦ 0) := by
  rw [D.isExact_spec]
  intro h
  have := (h fun _ ↦ (r0, 1)).1 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
  simp [r0] at this

-- The rule in which every bidder always wins is strictly value monotone.
example : D.strictValueMonotone (fun _ ↦ Finset.univ) := by
  rw [D.strictValueMonotone_spec]
  intro i others S S' b b' hb _ hlt
  rw [D.winningBids_spec] at hb ⊢
  obtain ⟨hb0, -⟩ := hb
  exact ⟨by linarith, Finset.mem_univ _⟩

-- Its winning bids are the nonnegative reals, so its critical value is `0`.
example (i : Fin 2) (others : Taxation.OtherReports (fun _ : Fin 2 ↦ BidderType (Fin 2)) i)
    (S : Request (Fin 2)) : D.criticalValue (fun _ ↦ Finset.univ) i others S = some 0 := by
  have hW : D.winningBids (fun _ ↦ Finset.univ) i others S = Set.Ici 0 := by
    ext b
    rw [D.winningBids_spec]
    simp
  rw [D.criticalValue_nonempty _ _ _ _ (by rw [hW]; exact ⟨0, le_rfl⟩), hW, csInf_Ici]

-- The rule in which nobody wins has no critical value.
example (i : Fin 2) (others : Taxation.OtherReports (fun _ : Fin 2 ↦ BidderType (Fin 2)) i)
    (S : Request (Fin 2)) : D.criticalValue (fun _ ↦ ∅) i others S = none := by
  apply D.criticalValue_empty
  ext b
  rw [D.winningBids_spec]
  simp

-- Bidder `0` wins exactly when it reports the full request `{0, 1}`.
private def fullOnly (reports : Fin 2 → BidderType (Fin 2)) : Finset (Fin 2) :=
  if (reports 0).1.val = {0, 1} then {0} else ∅

-- A win with `{0, 1}` at bid `1` is not kept by `{0}` at the higher bid `2`.
example : ¬ D.strictValueMonotone fullOnly := by
  rw [D.strictValueMonotone_spec]
  intro h
  have hwin : (1 : ℝ) ∈ D.winningBids fullOnly 0 (fun _ _ ↦ (r0, 0)) r01 := by
    rw [D.winningBids_spec]
    exact ⟨by norm_num, by simp [fullOnly, r01]⟩
  have hkeep := h 0 (fun _ _ ↦ (r0, 0)) r01 r0 1 2 hwin (by simp [r0, r01]) (by norm_num)
  rw [D.winningBids_spec] at hkeep
  obtain ⟨_, hmem⟩ := hkeep
  simp [fullOnly, r0] at hmem
  revert hmem
  decide

end MathlibExtTest.GameTheory.MechanismDesign.SingleMindedAuctionDefinitions
