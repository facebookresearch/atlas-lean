/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.HereditaryUndecidability

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Cslib.Decidability
open Cslib.Logic.SentenceFragments

private theorem decidableEmpty : TM2Decidable (fun n : ℕ ↦ n ∈ (∅ : Set ℕ)) := by
  apply tm2Decidable_iff_computablePred.mpr
  apply ComputablePred.computable_iff.mpr
  exact ⟨fun _ ↦ false, Computable.const false, by funext n; simp⟩

-- A fragment containing no valid sentences has the empty set as a decidable intermediary.
-- No decision procedure or closure assumption about the fragment itself is needed.
example {L : Language} (A : FiniteAlphabet L) (U : L.Theory)
    (hu : Disjoint (∅ : L.Theory).consequences U) : ¬ HereditarilyUndecidable A U := by
  intro h
  apply h ∅ (fun _ hφ ↦ (Set.disjoint_left.mp hu hφ.1 hφ.2).elim) (Set.empty_subset _)
  exact ⟨∅, decidableEmpty, fun _ ↦ Iff.rfl⟩

-- The machine may accept the number zero: it is not the code of any sentence.
example {L : Language} (A : FiniteAlphabet L) : DecidesSentenceSet A ∅ := by
  refine ⟨{0}, tm2Decidable_iff_computablePred.mpr ?_, ?_⟩
  · apply PrimrecPred.computablePred
    exact Primrec.eq.comp Primrec.id (Primrec.const 0)
  · intro φ
    simp [A.codeSentence_ne_zero]

-- Separators are directed: a computable positive side separates itself from any disjoint side.
example (P N : Set ℕ) (hp : TM2Decidable (· ∈ P)) (hn : Disjoint P N) :
    ¬ RecursivelyInseparable P N := fun h ↦ h.2 P hp Set.Subset.rfl hn.symm

-- Conversely, a set with no decision procedure and its complement form a genuinely inseparable
-- pair; applying the identity map preserves both obligations, without a surjectivity hypothesis.
example (P : Set ℕ) (hp : ¬ TM2Decidable (· ∈ P)) : RecursivelyInseparable P Pᶜ :=
  ((inseparable_compl_iff P).mpr hp).map Computable.id (fun _ hx ↦ hx) (fun _ hx ↦ hx)
    (Set.disjoint_left.mpr fun _ hpos hneg ↦ hneg hpos)
