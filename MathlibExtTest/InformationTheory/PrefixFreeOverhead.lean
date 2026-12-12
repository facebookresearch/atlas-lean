/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixFreeOverhead
import MathlibExt.InformationTheory.PrefixFree

open InformationTheory Set

-- A prefix-free image is not enough: this map has zero output length for every input.
example : let E := fun _ : List Bool ↦ ([] : List Bool)
    IsPrefixFree (range E) ∧ ¬Function.Injective E ∧ ∀ w, (E w).length ≤ w.length := by
  dsimp only
  refine ⟨?_, ?_, fun _ ↦ Nat.zero_le _⟩
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _
    rfl
  · intro hinj
    exact (by decide : ([] : List Bool) ≠ [true]) (hinj rfl)

-- Conversely, the identity is lossless with zero overhead, but its range is not prefix-free.
example : Function.Injective (@id (List Bool)) ∧ ¬ IsPrefixFree (range (@id (List Bool))) := by
  refine ⟨Function.injective_id, fun hp ↦ ?_⟩
  have h := hp [] ⟨[], rfl⟩ [false] ⟨[false], rfl⟩ List.nil_prefix
  cases h

-- The ATLAS predicate on code *functions* already implies injectivity. For every allowance C,
-- violations occur at infinitely many different lengths, not just for different input words.
example {E : List Bool → List Bool} (hp : MathlibExt.InformationTheory.IsPrefixFree E) (C : ℕ) :
    {k : ℕ | ∃ w : List Bool, w.length = k ∧ k + Nat.log 2 (k + 1) + C < (E w).length}.Infinite := by
  have hr : IsPrefixFree (range E) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hpre
    exact congrArg E (hp.eq_of_isPrefix hpre)
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨w, hw, hlen⟩ := exists_length_gt_add_log_add_const hp.injective hr (b + 1) C
  have hle : w.length ≤ b := hb ⟨w, rfl, hlen⟩
  omega
