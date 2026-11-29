/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.LazySwitchChain

/-! Concrete checks for the lazy switch chain on four and on three vertices. -/

namespace MathlibExtTest.Probability.LazySwitchChain

open MathlibExt.Probability.LazySwitchChain
open scoped BigOperators ENNReal

noncomputable section

private def square : FourSet (Fin 4) := ⟨Finset.univ, by simp⟩

-- Delete 01 and 23; insert 02 and 13.
private def oldMate (v : Fin 4) : Fin 4 :=
  if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 3 else 2

private def newMate (v : Fin 4) : Fin 4 :=
  if v = 0 then 2 else if v = 2 then 0 else if v = 1 then 3 else 1

private def liftMate (m : Matching (Fin 4)) : Matching square.val :=
  ⟨fun u ↦ ⟨m.val u, by simp [square]⟩,
    fun u ↦ Subtype.ext (m.property.1 u), fun u h ↦ m.property.2 u (congrArg Subtype.val h)⟩

private def oldMatching : Matching (Fin 4) := ⟨oldMate, by
  change (∀ v, oldMate (oldMate v) = v) ∧ ∀ v, oldMate v ≠ v
  decide⟩

private def newMatching : Matching (Fin 4) := ⟨newMate, by
  change (∀ v, newMate (newMate v) = v) ∧ ∀ v, newMate v ≠ v
  decide⟩

private def squareProposal : Proposal (Fin 4) :=
  ⟨square, ⟨(liftMate oldMatching, liftMate newMatching), by
    intro h
    have hv := congrArg (fun m : Matching square.val ↦ (m.val ⟨0, by simp [square]⟩ : Fin 4)) h
    change (1 : Fin 4) = 2 at hv
    contradiction⟩⟩

private lemma deleted_adj (u v : Fin 4) : squareProposal.deleted.Adj u v ↔ oldMate u = v := by
  change (liftMate _).graphOn.Adj u v ↔ _
  rw [Matching.graphOn_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [square], h⟩⟩

private lemma inserted_adj (u v : Fin 4) : squareProposal.inserted.Adj u v ↔ newMate u = v := by
  change (liftMate _).graphOn.Adj u v ↔ _
  rw [Matching.graphOn_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [square], h⟩⟩

private lemma valid : squareProposal.Valid squareProposal.deleted := by
  refine ⟨le_rfl, SimpleGraph.disjoint_left.mpr ?_⟩
  intro u v hnew hold
  have h : ∀ w, oldMate w ≠ newMate w := by decide
  exact h u (((deleted_adj u v).1 hold).trans ((inserted_adj u v).1 hnew).symm)

private lemma switch_result :
    squareProposal.apply squareProposal.deleted = squareProposal.inserted := by
  simp [squareProposal.apply_of_valid valid]

example : (squareProposal.apply squareProposal.deleted).Adj 0 2 ∧
    ¬ (squareProposal.apply squareProposal.deleted).Adj 0 1 := by
  rw [switch_result, inserted_adj, inserted_adj]
  decide

open Classical in
example : ∀ v : Fin 4, (squareProposal.apply squareProposal.deleted).degree v = 1 := by
  intro v
  rw [squareProposal.degree_apply]
  change (liftMate _).graphOn.degree v = 1
  rw [Matching.graphOn_degree]
  simp [square]

-- The deletion requirement fails in the empty graph.
example : squareProposal.apply ⊥ = ⊥ := by
  apply squareProposal.apply_of_not_valid
  intro h
  have : squareProposal.deleted.Adj 0 1 := (deleted_adj 0 1).2 rfl
  exact h.1 this

-- The insertion requirement fails in the complete graph, though all deletions exist.
example : squareProposal.apply ⊤ = ⊤ := by
  apply squareProposal.apply_of_not_valid
  intro h
  have : squareProposal.inserted.Adj 0 2 := (inserted_adj 0 2).2 rfl
  exact (SimpleGraph.disjoint_left.mp h.2 0 2 this) (by decide)

open Classical in
private def before : Realization (fun _ : Fin 4 ↦ 1) :=
  ⟨squareProposal.deleted, fun v ↦ by
    change (liftMate _).graphOn.degree v = 1
    rw [Matching.graphOn_degree]
    simp [square]⟩

open Classical in
private def after : Realization (fun _ : Fin 4 ↦ 1) :=
  ⟨squareProposal.inserted, fun v ↦ by
    change (liftMate _).graphOn.degree v = 1
    rw [Matching.graphOn_degree]
    simp [square]⟩

example : Fintype.card (Proposal (Fin 4)) = 6 := by
  rw [card_proposal, Fintype.card_fin]
  decide

-- This off-diagonal transition receives at least the mass of the displayed proposal.
example : 1 / 12 ≤ kernel before after := by
  classical
  have h : 0 < proposalCount before after := by
    unfold proposalCount
    exact Finset.card_pos.mpr ⟨squareProposal, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subtype.ext switch_result⟩⟩
  have hne : before ≠ after := by
    intro h'
    have hp : squareProposal.deleted.Adj 0 1 := (deleted_adj 0 1).2 rfl
    have he : squareProposal.deleted = squareProposal.inserted := congrArg Subtype.val h'
    rw [he] at hp
    exact (by decide : ¬ newMate 0 = 1) ((inserted_adj 0 1).1 hp)
  rw [kernel, ite_eq_right hne, zero_add, Fintype.card_fin, Nat.choose_self, Nat.cast_one, mul_one]
  have hmass : (1 : ℝ) ≤ (proposalCount before after : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hmass (by norm_num)

example : (∑ H, kernel before H) = 1 := sum_kernel (by simp) before

example : Fintype.card (Proposal (Fin 3)) = 0 := by
  rw [card_proposal, Fintype.card_fin]
  decide

open Classical in
private def emptyThree : Realization (fun _ : Fin 3 ↦ 0) :=
  ⟨⊥, fun _ ↦ by
    rw [SimpleGraph.degree_eq_zero]
    intro _ h
    exact h⟩

example : kernel emptyThree emptyThree = 1 / 2 := by
  simp [kernel_of_lt_four (V := Fin 3) (by simp)]

example : (∑ H, kernel emptyThree H) = 1 / 2 := sum_kernel_of_lt_four (by simp) emptyThree

private instance : Nonempty (Realization (fun _ : Fin 4 ↦ 1)) := ⟨before⟩

example : uniformReference _ before = uniformReference _ after := by simp

end

end MathlibExtTest.Probability.LazySwitchChain
