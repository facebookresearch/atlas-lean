/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.IntermediateGenomes
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-!
# Tests for intermediate genomes in the circular breakpoint graph
-/

namespace DomainsTest.Biology.ComputationalBiology.IntermediateGenomes

open Domains.Biology.ComputationalBiology.IntermediateGenomes

/-! One `AB`-cycle `0 - 1 - 2 - 3 - 0`: `A = {01, 23}` and `B = {12, 03}`. The genome `C` has
the crossing chords `{0, 2}` and `{1, 3}`. -/

def A4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
def B4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]
def C4 : Fin 4 → Fin 4 := ![2, 3, 0, 1]

example : (breakpointGraph A4 B4).Adj 0 3 := by decide
example : ¬ (breakpointGraph A4 B4).Adj 0 2 := by decide

/-! One DCJ turns `A` into `B`, and another one turns `A` into `C`. -/

example : dcj A4 0 3 = B4 := by decide
example : dcj A4 0 2 = C4 := by decide
example : IsDCJ A4 B4 := ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩

example : IsDCJIn (breakpointGraph A4 B4) A4 B4 :=
  ⟨0, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! The chords of `A` and `B` do not cross; those of `C` do. -/

example : NoncrossingChords A4 B4 A4 := by unfold NoncrossingChords; decide
example : NoncrossingChords A4 B4 B4 := by unfold NoncrossingChords; decide
example : ¬ NoncrossingChords A4 B4 C4 := by unfold NoncrossingChords; decide

/-! `A` and `B` are genomes covering all four vertices. -/

theorem A4_invol : Function.Involutive A4 := by unfold Function.Involutive; decide
theorem A4_ne : ∀ v, A4 v ≠ v := by decide
theorem B4_invol : Function.Involutive B4 := by unfold Function.Involutive; decide
theorem B4_ne : ∀ v, B4 v ≠ v := by decide

/-! On the square, the only cycle of the breakpoint graph, `A` and `B` are perfect non-crossing
chord diagrams and `C` is not. -/

example : IsChordDiagramOn A4 B4 ((breakpointGraph A4 B4).connectedComponentMk 0) A4 := by
  refine ⟨A4_invol, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.ConnectedComponent.eq]; decide
  · simp only [ne_eq, SimpleGraph.ConnectedComponent.eq]; decide
  · unfold NoncrossingChords; decide

example : IsChordDiagramOn A4 B4 ((breakpointGraph A4 B4).connectedComponentMk 0) B4 := by
  refine ⟨B4_invol, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.ConnectedComponent.eq]; decide
  · simp only [ne_eq, SimpleGraph.ConnectedComponent.eq]; decide
  · unfold NoncrossingChords; decide

example : ¬ IsChordDiagramOn A4 B4 ((breakpointGraph A4 B4).connectedComponentMk 0) C4 := by
  rintro ⟨-, -, -, h⟩
  revert h
  unfold NoncrossingChords
  decide

/-! The intermediate genomes of `A` and `B` in independent component scenarios, through the
characterization: `A` and `B` are, `C` is not. -/

example : IsICSIntermediate A4 B4 A4 := by
  rw [(intermediate_genomes_noncrossing A4_invol A4_ne B4_invol B4_ne).2.2.1 A4 A4_invol]
  unfold NoncrossingChords
  decide

example : IsICSIntermediate A4 B4 B4 := by
  rw [(intermediate_genomes_noncrossing A4_invol A4_ne B4_invol B4_ne).2.2.1 B4 B4_invol]
  unfold NoncrossingChords
  decide

example : ¬ IsICSIntermediate A4 B4 C4 := by
  rw [(intermediate_genomes_noncrossing A4_invol A4_ne B4_invol B4_ne).2.2.1 C4
    (by unfold Function.Involutive; decide)]
  unfold NoncrossingChords
  decide

/-! The distance is `n - c = 2 - 1`. -/

example : dcjDist A4 B4 = 1 := by
  rw [(intermediate_genomes_noncrossing A4_invol A4_ne B4_invol B4_ne).1,
    SimpleGraph.card_connectedComponent_eq_one_iff.2 (by decide)]
  rfl

/-! Brute force over the permutations of the vertices: the genomes covering all vertices whose
adjacencies are non-crossing chords within the `AB`-cycles number `C_2 = 2` for the square, and
`C_3 = 5` for one cycle of six vertices, and `C_2 C_1 = 2` for a square and a shared adjacency. -/

instance (A B : Fin 4 → Fin 4) : DecidablePred (NoncrossingChords A B) := fun M => by
  unfold NoncrossingChords; infer_instance

instance (A B : Fin 6 → Fin 6) : DecidablePred (NoncrossingChords A B) := fun M => by
  unfold NoncrossingChords; infer_instance

example : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => (∀ v, σ (σ v) = v) ∧
    (∀ v, σ v ≠ v) ∧ (∀ v, (breakpointGraph A4 B4).Reachable v (σ v)) ∧
      NoncrossingChords A4 B4 σ).card = 2 := by decide

def A6 : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def B6 : Fin 6 → Fin 6 := ![5, 2, 1, 4, 3, 0]
def B6' : Fin 6 → Fin 6 := ![3, 2, 1, 0, 5, 4]

example : (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => (∀ v, σ (σ v) = v) ∧
    (∀ v, σ v ≠ v) ∧ (∀ v, (breakpointGraph A6 B6).Reachable v (σ v)) ∧
      NoncrossingChords A6 B6 σ).card = 5 := by decide +kernel

example : (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => (∀ v, σ (σ v) = v) ∧
    (∀ v, σ v ≠ v) ∧ (∀ v, (breakpointGraph A6 B6').Reachable v (σ v)) ∧
      NoncrossingChords A6 B6' σ).card = 2 := by decide +kernel

end DomainsTest.Biology.ComputationalBiology.IntermediateGenomes
