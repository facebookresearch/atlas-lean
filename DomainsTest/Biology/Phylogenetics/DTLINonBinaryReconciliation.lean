/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.DTLINonBinaryReconciliation
import Mathlib.Data.Fintype.Option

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
    | none => exact Relation.ReflTransGen.refl
    | some a => exact Relation.ReflTransGen.single ⟨rfl, by simp⟩

private def sampledCherry : Input (Option Bool) (Option (Fin 3)) where
  geneFinite := inferInstance
  speciesFinite := inferInstance
  gene := star Bool
  species := star (Fin 3)
  geneRoot := none
  speciesRoot := none
  geneTree := rooted _
  speciesTree := rooted _
  binary := by
    intro p hp
    obtain ⟨c, rfl, _⟩ := hp
    refine ⟨some false, some true, by decide, ?_⟩
    rintro (_ | b)
    · simp [star]
    · cases b <;> simp [star]
  branching := by
    intro p hp
    obtain ⟨c, rfl, _⟩ := hp
    exact ⟨some 0, some 1, by decide, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
  sample := fun _ => ⟨some 0, fun _ h => nomatch h.1⟩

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

-- The same-species annotation satisfies not just the overlap test but the event and loss rules.
example : sameSpecies ∈ History.candidates sampledCherry Set.univ := by
  classical
  constructor
  · intro p a b ha hb hab
    refine ⟨Set.mem_univ _, Or.inl ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl,
      fun _ h _ => h, Or.inl ?_⟩⟩
    refine ⟨⟨some 0, ?_, ?_⟩, rfl⟩ <;>
      simp [History.inherited, sameSpecies, sampledCherry, star]
  · intro c p edge s
    have noDescent (z : Option (Fin 3)) :
        ¬Relation.TransGen (star (Fin 3)).Adj (some 0) z := by
      intro h
      obtain ⟨_, step, _⟩ := Relation.TransGen.head'_iff.mp h
      exact nomatch step.1
    simp [History.LossOn, History.inherited, sameSpecies, sampledCherry, star]
    intro h
    exact (noDescent none h).elim

private def splitSamples : Input (Option Bool) (Option (Fin 3)) :=
  { sampledCherry with sample := fun l =>
      ⟨some (if l.val = some true then 1 else 0), fun _ h => nomatch h.1⟩ }

private def singleTransfer : History splitSamples where
  location := fun g => some (if g = some true then 1 else 0)
  event := fun _ => .transfer
  losses := fun _ => ∅
  sample_eq := fun _ => rfl

private theorem fromStarLeaf {α : Type} {i : α} {z : Option α}
    (h : Relation.ReflTransGen (star α).Adj (some i) z) : some i = z := by
  rcases Relation.ReflTransGen.cases_head_iff.mp h with hz | ⟨_, step, _⟩
  · exact hz
  · exact nomatch step.1

-- Of the two children of a transfer node only the child mapped to the other species switches.
example : singleTransfer.TransferEdge none (some true) := by
  refine ⟨⟨rfl, by decide⟩, rfl, ?_, ?_⟩
  · intro h
    exact (by decide : (some (0 : Fin 3)) ≠ some 1) (fromStarLeaf h)
  · intro h
    exact (by decide : (some (1 : Fin 3)) ≠ some 0) (fromStarLeaf h)

example : ¬singleTransfer.TransferEdge none (some false) := by
  rintro ⟨_, _, h, _⟩
  exact h Relation.ReflTransGen.refl

-- A gene cherry with two different samples can resolve part of a trifurcation for free.
private def coalescence : History splitSamples where
  location := fun g => g.map (fun b => if b then 1 else 0)
  sample_eq := by
    rintro ⟨_ | b, h⟩
    · exact (h (some false) ⟨rfl, by simp⟩).elim
    · cases b <;> rfl
  event := fun _ => .deepCoalescence
  losses := fun _ => ∅

private theorem inheritedLeaf (b : Bool) :
    coalescence.inherited none (some b) = {coalescence.location (some b)} := by
  classical
  have fork : ¬∀ s, ¬splitSamples.species.Adj (coalescence.location none) s :=
    fun h => h (some 0) ⟨rfl, by simp⟩
  ext s
  simp only [History.inherited, ite_eq_right fork, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, l, _, path, above⟩
    rcases Relation.ReflTransGen.cases_head_iff.mp path with rfl | ⟨_, step, _⟩
    · cases s with
      | none => exact (hs.2 rfl).elim
      | some k => exact fromStarLeaf above
    · exact nomatch step.1.1
  · rintro rfl
    refine ⟨⟨rfl, by simp [coalescence]⟩, some b, ?_,
      Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    intro d ht
    exact nomatch ht.1

example : coalescence.LocalEvent none (some false) (some true) .deepCoalescence := by
  classical
  refine Or.inl ⟨Relation.ReflTransGen.single ⟨rfl, by decide⟩,
    Relation.ReflTransGen.single ⟨rfl, by decide⟩, ?_,
    Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩⟩
  · rintro (_ | k) hl hr
    · exact Relation.ReflTransGen.refl
    · have h : (some (0 : Fin 3)) = some 1 := (fromStarLeaf hl).symm.trans (fromStarLeaf hr)
      exact ((by decide : (some (0 : Fin 3)) ≠ some 1) h).elim
  · rw [inheritedLeaf, inheritedLeaf]
    simp [coalescence]
  · let three : Finset (Option (Fin 3)) := {some 0, some 1, some 2}
    calc
      2 < three.card := by decide
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        simp only [three, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, by decide⟩⟩)

example (d l t : ℝ) : coalescence.cost d l t = 0 := by
  classical
  simp [History.cost, History.eventCount, History.lossCount, coalescence]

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
