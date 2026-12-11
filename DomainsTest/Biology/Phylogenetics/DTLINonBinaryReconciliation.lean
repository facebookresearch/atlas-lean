/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.DTLINonBinaryReconciliation

/-! # Tests for DTLI histories: a gene cherry and a species trifurcation -/

@[expose] public section

namespace Phylogenetics.DTLI.Tests

private def star (α : Type) : Digraph (Option α) := ⟨fun p c => p = none ∧ c ≠ none⟩

private theorem rooted (α : Type) : (star α).IsRootedTree none := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨fun _ h => h.2 rfl, ?_, ?_⟩
  · intro v hv
    exact ⟨none, ⟨rfl, hv⟩, fun _ h => h.1⟩
  · intro v
    cases v with
    | none => exact .refl
    | some a => exact .single ⟨rfl, by simp⟩

private def sampledCherry : Input (Option Bool) (Option (Fin 3)) where
  geneFinite := inferInstance
  speciesFinite := inferInstance
  gene := star Bool
  species := star (Fin 3)
  geneRoot := none
  speciesRoot := none
  geneTree := rooted _
  speciesTree := rooted _
  binary := by dsimp [star]; decide
  branching := by dsimp [star]; decide
  sample := fun _ => ⟨some 0, fun _ h => Option.noConfusion h.1⟩

private def sameSpecies : History sampledCherry where
  location := fun _ => some 0
  sample_eq := fun _ => rfl
  event := fun _ => .duplication
  losses := fun _ => ∅

-- The species tree really contains a polytomy, even though the two genes in this example
-- were sampled from the same one of its three extant species.
example : ∀ k : Fin 3, sampledCherry.species.Adj none (some k) := fun _ => ⟨rfl, by simp⟩

-- The parent species has no children. Nevertheless each daughter has nonempty footprint.
example : sameSpecies.inherited none (some true) = {some 0} := by
  classical
  simp [History.inherited, sameSpecies, sampledCherry, star]

example : sameSpecies.SatisfiesDuplicationTest := by
  classical
  intro p a b ha hb hab
  simp [sameSpecies, History.inherited, sampledCherry, star]

-- With no transfer edges a temporal ordering exists without supplying dates.
example : ∃ σ, sameSpecies.timingGraph.IsTopologicalOrder σ := by
  apply sameSpecies.exists_timingOrder_of_noTransfer
  rintro g c ⟨_, h, _⟩
  exact Event.noConfusion h

example : sameSpecies.lossCount = 0 := by
  classical
  simp [History.lossCount, sameSpecies]

-- Two incoming edges annotated with a loss in the very same species count separately.
private def repeatedLoss : History sampledCherry :=
  { sameSpecies with losses := fun _ => {some 2} }

example : repeatedLoss.lossCount = 2 := by
  classical
  let e : {g : Option Bool // g ≠ sampledCherry.geneRoot} ≃ Bool :=
    { toFun := fun g => g.val.getD false
      invFun := fun b => ⟨some b, by simp [sampledCherry]⟩
      left_inv := by
        rintro ⟨_ | b, h⟩
        · exact (h rfl).elim
        · rfl
      right_inv := fun _ => rfl }
  calc
    repeatedLoss.lossCount = Fintype.card {g : Option Bool // g ≠ sampledCherry.geneRoot} := by
      simp [History.lossCount, repeatedLoss]
    _ = Fintype.card Bool := Fintype.card_congr e
    _ = 2 := by decide

end Phylogenetics.DTLI.Tests
