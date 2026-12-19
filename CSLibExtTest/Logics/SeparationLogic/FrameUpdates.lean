/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.FrameUpdates

/-! The nondeterministic allocation quantifier and its finite-pool and no-frame boundaries. -/

namespace Cslib.ResourceAlgebra.FrameUpdateTests

open NameClaims

private abbrev emptyNat : NameClaims ℕ := ⟨0⟩

-- Two fresh claims are possible although there is no fixed two-name target that works
-- for all external frames. This distinguishes an update to a set from a disjunction of
-- deterministic updates to its members.
example : let U := (framePreservingUpdates (NameClaims ℕ)).val
    U.1 emptyNat (batchTargets emptyNat Set.univ 2) ∧
      ¬ ∃ b ∈ batchTargets emptyNat Set.univ 2, U.2 emptyNat b := by
  intro U
  refine ⟨(update_batch_iff ..).mpr (Or.inr (Or.inr Set.infinite_univ)), ?_⟩
  rintro ⟨b, ⟨F, _, card, eq⟩, deterministic⟩
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have sub := ((fixed_update_iff emptyNat b (by simp)).mp deterministic).2
  have kb : k ∈ b.names := by simpa [eq, emptyNat] using hk
  exact (Multiset.notMem_zero k) (sub kb)

-- A pool of two names is insufficient even for one claim. The adversarial frame can
-- occupy both. By contrast, an empty batch into the empty pool needs no fresh name.
example : let U := (framePreservingUpdates (NameClaims ℕ)).val
    ¬ U.1 emptyNat (batchTargets emptyNat {2, 5} 1) ∧ U.1 emptyNat (batchTargets emptyNat ∅ 0) := by
  intro U
  constructor
  · rw [update_batch_iff]; simp
  · exact (update_batch_iff ..).mpr (Or.inr (Or.inl rfl))

-- The absent frame rules out a duplicate in the target. Conversely an already-invalid
-- source has no compatible frame, so a positive update can even target the empty set.
example : let bad : NameClaims ℕ := ⟨0 ::ₘ 0 ::ₘ 0⟩
    ¬ (framePreservingUpdates _).val.2 emptyNat bad ∧
      (framePreservingUpdates _).val.1 bad (batchTargets bad ∅ 1) := by
  intro bad
  constructor
  · rw [fixed_update_iff _ _ (by simp)]; simp [bad]
  · exact (update_batch_iff ..).mpr (Or.inl (by simp [bad]))

-- The frame rule transports the entire target set, not a target chosen before the frame.
example (d : NameClaims ℕ) : (framePreservingUpdates _).val.1 (emptyNat * d)
    ((fun b => b * d) '' batchTargets emptyNat Set.univ 2) :=
  update_mul_frame ((update_batch_iff ..).mpr (Or.inr (Or.inr Set.infinite_univ))) d

-- Starting with a nonempty valid state, a deterministic update can drop a claim
-- but cannot replace it with a previously unclaimed name.
example : let a : NameClaims ℕ := ⟨{3, 5}⟩
    (framePreservingUpdates _).val.2 a ⟨{3}⟩ ∧
      ¬ (framePreservingUpdates _).val.2 a ⟨{7}⟩ := by
  intro a
  rw [fixed_update_iff a _ (by decide), fixed_update_iff a _ (by decide)]
  simp [a, Multiset.singleton_subset]

-- There need not be any compatible present frame. Omitting the absent frame would
-- erroneously permit an exclusive resource to update deterministically to an invalid one.
private inductive Slot where | sole | conflict

local instance : ResourceAlgebra Slot where
  mul _ _ := .conflict
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl
  Valid s := s = .sole
  pcore _ := 1
  pcore_mul h := (WithOne.coe_ne_one h.symm).elim
  pcore_idem h := (WithOne.coe_ne_one h.symm).elim
  pcore_mono h := (WithOne.coe_ne_one h.symm).elim
  valid_mul_left h := by cases h

example : (∀ c : Slot, Valid (Slot.sole * c) → Valid (Slot.conflict * c)) ∧
    ¬ (framePreservingUpdates Slot).val.2 Slot.sole Slot.conflict := by
  constructor
  · intro c h; cases h
  · intro upd
    rw [(framePreservingUpdates _).property.2, (framePreservingUpdates _).property.1] at upd
    obtain ⟨b, hb, ok⟩ := upd 1 (by rw [(mulFrame_cases _).1]; rfl)
    obtain rfl : b = Slot.conflict := hb
    rw [(mulFrame_cases _).1] at ok
    cases ok

end Cslib.ResourceAlgebra.FrameUpdateTests
