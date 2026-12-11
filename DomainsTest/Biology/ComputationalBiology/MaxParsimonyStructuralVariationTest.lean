/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for maximum parsimony structural variation with conflict resolution.

The main example `I` has four reads and three clusters. Read `0` has the alignments `10, 11`, read
`1` the alignment `12`, read `2` the alignments `13, 14` and read `3` the alignment `15`; cluster
`0` consists of `10, 12` (covering reads `0, 1`), cluster `1` of `11, 13` (covering reads `0, 2`)
and cluster `2` of `14` (covering read `2`), so read `3` is uncoverable. The conflict graph `G` is
the path `0 - 1 - 2`, `Gs` the star with centre `0`, and the triangle `⊤` makes every pair conflict.
`I'` is `I` with cluster `2` as the only candidate. With the haploid conflict graph `G` and weights
`k = 1`, `l = 2`, the set `{0, 2}` is optimal (cost `4`); with `k = 3`, `l = 1` the empty set is
optimal (cost `4`); with the diploid triangle and `k = 1`, `l = 2`, the set `{0, 1}` is optimal;
with the star `Gs` and `k = 1`, `l = 2`, the set `{0}` is optimal although `{0, 2}` is cheaper.

The set-cover example `scI` has the universe `{0, 1}`, the sets `{0, 1}` and `{2}` (indices `0` and
`2` of `scS`) and two reads per element. The graph example is the instance of the path `G`, whose
clusters are closed neighbourhoods. The finite-data example `x` encodes `I` with the conflicting
pairs `(0, 1)`, `(2, 1)`, a loop `(2, 2)` and an out-of-range pair `(5, 1)`; `y` encodes `I` with
the triangle of conflicts, where the haploid optimum is `5` and the diploid optimum is `4`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.MaxParsimonyStructuralVariation

open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation Finset SimpleGraph
open MetaMathlibExt

/-- Four reads and three clusters; read `3` is covered by no cluster. -/
def I : Instance (Fin 4) (Fin 3) ℕ where
  reads := univ
  clusters := univ
  alignments := ![{10, 11}, {12}, {13, 14}, {15}]
  members := ![{10, 12}, {11, 13}, {14}]

/-- `I` with only the cluster `2` as a candidate. -/
def I' : Instance (Fin 4) (Fin 3) ℕ :=
  { I with clusters := {2} }

/-- The path `0 - 1 - 2` as a conflict graph. -/
def G : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b => a.1 + 1 = b.1

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)))

/-- The star with centre `0` as a conflict graph. -/
def Gs : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b => a.1 = 0 ∧ b.1 ≠ 0

instance : DecidableRel Gs.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.1 = 0 ∧ b.1 ≠ 0) ∨ (b.1 = 0 ∧ a.1 ≠ 0))))

/-! ### Coverage and unassigned reads -/

example : I.Covers 0 1 ∧ I.Covers 1 0 ∧ I.Covers 1 2 ∧ I.Covers 2 2 ∧ I.Covers 0 0 := by
  decide
example : ¬ I.Covers 2 0 ∧ ¬ I.Covers 0 2 ∧ ¬ I.Covers 1 1 ∧ ∀ V, ¬ I.Covers V 3 := by decide

example : I.delta {0} 0 = 0 ∧ I.delta {2} 0 = 1 ∧ I.delta univ 3 = 1 ∧ I.delta ∅ 1 = 1 := by
  decide

example : I.uncovered ∅ = 4 ∧ I.uncovered {0} = 2 ∧ I.uncovered {2} = 3 ∧
    I.uncovered {0, 2} = 1 ∧ I.uncovered {1, 2} = 2 ∧ I.uncovered univ = 1 := by
  decide

example : I.uncoverable = 1 ∧ I'.uncoverable = 3 := by decide

example : I.CoversCoverable {0, 2} ∧ I.CoversCoverable {0, 1} ∧ ¬ I.CoversCoverable {1, 2} ∧
    ¬ I.CoversCoverable {0} ∧ I'.CoversCoverable {2} ∧ ¬ I'.CoversCoverable ∅ := by
  decide

/-! ### Conflicts and satisfiable sets -/

example : conflictHypergraph 1 G univ = {{0, 1}, {1, 2}} ∧ conflictHypergraph 2 G univ = ∅ := by
  decide
example : conflictHypergraph 2 (⊤ : SimpleGraph (Fin 3)) univ = {univ} ∧
    conflictHypergraph 1 (⊤ : SimpleGraph (Fin 3)) {0, 2} = {{0, 2}} := by
  decide
example : conflictHypergraph 1 G {0, 2} = ∅ := by decide

example : I.IsSatisfiable 1 G {0, 2} ∧ I.IsSatisfiable 1 G ∅ ∧ ¬ I.IsSatisfiable 1 G {0, 1} ∧
    ¬ I.IsSatisfiable 1 G {1, 2} := by
  decide
example : I.IsSatisfiable 2 ⊤ {0, 1} ∧ ¬ I.IsSatisfiable 2 ⊤ univ ∧
    ¬ I.IsSatisfiable 1 ⊤ {0, 1} ∧ I.IsSatisfiable 2 G univ := by
  decide
example : I'.IsSatisfiable 1 G {2} ∧ ¬ I'.IsSatisfiable 1 G {0} ∧
    ¬ I'.IsSatisfiable 1 G {0, 2} := by
  decide

private theorem hG : ∀ v w : Fin 3, v ∈ ({0, 2} : Finset (Fin 3)) →
    w ∈ ({0, 2} : Finset (Fin 3)) → ¬ G.Adj v w := by
  decide

example : HaplotypeCompatible 1 G {0, 2} :=
  ⟨Coloring.mk (fun _ => 0) fun {v w} h => absurd h (hG v.1 w.1 v.2 w.2)⟩

private theorem hG2 : ∀ a b : Fin 3, G.Adj a b →
    (if a = 1 then 1 else 0 : Fin 2) ≠ (if b = 1 then 1 else 0) := by
  decide

example : HaplotypeCompatible 2 G univ :=
  ⟨Coloring.mk (fun v => if v.1 = 1 then 1 else 0) fun {v w} h => hG2 v.1 w.1 h⟩

example : ¬ HaplotypeCompatible 1 G {0, 1} := by
  rintro ⟨C⟩
  exact C.valid (v := ⟨0, by simp⟩) (w := ⟨1, by simp⟩) (by decide) (Subsingleton.elim _ _)

example : ¬ HaplotypeCompatible 2 (⊤ : SimpleGraph (Fin 3)) univ := by
  rintro ⟨C⟩
  have h01 := C.valid (v := ⟨0, by simp⟩) (w := ⟨1, by simp⟩) (by decide)
  have h02 := C.valid (v := ⟨0, by simp⟩) (w := ⟨2, by simp⟩) (by decide)
  have h12 := C.valid (v := ⟨1, by simp⟩) (w := ⟨2, by simp⟩) (by decide)
  revert h01 h02 h12
  generalize C ⟨0, _⟩ = a
  generalize C ⟨1, _⟩ = b
  generalize C ⟨2, _⟩ = c
  revert a b c
  decide

/-! ### Costs and optimal sets -/

example : I.cost 1 2 {0, 2} = 4 ∧ I.cost 3 1 {2} = 6 ∧ I.cost 3 1 ∅ = 4 := by
  unfold Instance.cost
  rw [show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
    show I.uncovered {0, 2} = 1 by decide, show ({2} : Finset (Fin 3)).card = 1 by decide,
    show I.uncovered {2} = 3 by decide, show I.uncovered ∅ = 4 by decide]
  norm_num

private theorem key12 : ∀ SC : Finset (Fin 3), I.IsSatisfiable 1 G SC →
    4 ≤ SC.card + 2 * I.uncovered SC := by
  decide

example : I.IsOptimal 1 G 1 2 {0, 2} := by
  refine ⟨by decide, fun SC h => ?_⟩
  have := (Nat.cast_le (α := ℝ)).2 (key12 SC h)
  push_cast at this
  unfold Instance.cost
  rw [show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
    show I.uncovered {0, 2} = 1 by decide]
  push_cast
  linarith

example : ¬ I.IsOptimal 1 G 1 2 {0} := by
  intro h
  have := h.2 {0, 2} (by decide)
  unfold Instance.cost at this
  rw [show ({0} : Finset (Fin 3)).card = 1 by decide,
    show I.uncovered {0} = 2 by decide, show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
    show I.uncovered {0, 2} = 1 by decide] at this
  norm_num at this

private theorem key31 : ∀ SC : Finset (Fin 3), I.IsSatisfiable 1 G SC →
    4 ≤ 3 * SC.card + I.uncovered SC := by
  decide

example : I.IsOptimal 1 G 3 1 ∅ := by
  refine ⟨by decide, fun SC h => ?_⟩
  have := (Nat.cast_le (α := ℝ)).2 (key31 SC h)
  push_cast at this
  unfold Instance.cost
  rw [Finset.card_empty, show I.uncovered ∅ = 4 by decide]
  push_cast
  linarith

example : ¬ I.IsOptimal 1 G 3 1 {0, 2} := by
  intro h
  have := h.2 ∅ (by decide)
  unfold Instance.cost at this
  rw [show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
    show I.uncovered {0, 2} = 1 by decide, Finset.card_empty,
    show I.uncovered ∅ = 4 by decide] at this
  norm_num at this

private theorem keyTop : ∀ SC : Finset (Fin 3), I.IsSatisfiable 2 ⊤ SC →
    4 ≤ SC.card + 2 * I.uncovered SC := by
  decide

example : I.IsOptimal 2 ⊤ 1 2 {0, 1} := by
  refine ⟨by decide, fun SC h => ?_⟩
  have := (Nat.cast_le (α := ℝ)).2 (keyTop SC h)
  push_cast at this
  unfold Instance.cost
  rw [show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
    show I.uncovered {0, 1} = 1 by decide]
  push_cast
  linarith

example : ¬ I.IsOptimal 1 G 1 2 {0, 1} := fun h => absurd h.1 (by decide)

private theorem keyStar : ∀ SC : Finset (Fin 3), I.IsSatisfiable 1 Gs SC →
    5 ≤ SC.card + 2 * I.uncovered SC := by
  decide

example : I.IsOptimal 1 Gs 1 2 {0} := by
  refine ⟨by decide, fun SC h => ?_⟩
  have := (Nat.cast_le (α := ℝ)).2 (keyStar SC h)
  push_cast at this
  unfold Instance.cost
  rw [show ({0} : Finset (Fin 3)).card = 1 by decide,
    show I.uncovered {0} = 2 by decide]
  push_cast
  linarith

/-! ### The set-cover instance -/

/-- The sets `{0, 1}`, `{1, 2}` and `{2}` over the universe `{0, 1, 2}`. -/
def scS : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2}]

/-- The set-cover instance of the universe `{0, 1}` and the sets `0`, `2` of `scS`, with two
reads per element. -/
abbrev scI : Instance (Fin 3 × ℕ) (Fin 3) (Fin 3) := setCoverInstance {0, 1} {0, 2} scS 2

example : scI.reads = {(0, 0), (0, 1), (1, 0), (1, 1)} ∧ scI.clusters = {0, 2} := by decide
example : scI.Covers 0 (1, 1) ∧ scI.Covers 1 (1, 0) ∧ ¬ scI.Covers 2 (0, 0) ∧
    ¬ scI.Covers 1 (0, 1) ∧ scI.Covers 1 (2, 0) := by
  decide
example : scI.uncovered {2} = 4 ∧ scI.uncovered {1} = 2 ∧ scI.uncovered {0} = 0 ∧
    (setCoverInstance {0, 1} {0, 2} scS 3).uncovered {2} = 6 := by
  decide

/-! ### The instance of a graph -/

example : (dominationInstance G).members 1 = univ ∧ (dominationInstance G).members 0 = {0, 1} ∧
    (dominationInstance G).alignments 2 = {2} := by
  decide
example : (dominationInstance G).Covers 1 0 ∧ (dominationInstance G).Covers 2 2 ∧
    ¬ (dominationInstance G).Covers 0 2 := by
  decide
example : (dominationInstance G).uncovered {0} = 1 ∧ (dominationInstance G).uncovered {1} = 0 ∧
    (dominationInstance G).uncovered ∅ = 3 ∧ (dominationInstance G).uncovered {0, 2} = 0 := by
  decide

/-! ### Finite data and the decision problem -/

/-- `I` as finite data, with the conflicting pairs `(0, 1)`, `(2, 1)`, `(2, 2)` and `(5, 1)`. -/
def x : RawInstance :=
  ([[10, 11], [12], [13, 14], [15]], [[10, 12], [11, 13], [14]], [(0, 1), (2, 1), (2, 2), (5, 1)])

/-- `I` as finite data with every pair of clusters conflicting. -/
def y : RawInstance :=
  ([[10, 11], [12], [13, 14], [15]], [[10, 12], [11, 13], [14]], [(0, 1), (0, 2), (1, 2)])

example : x.toInstance.reads.card = 4 ∧ x.toInstance.clusters.card = 3 := by decide
example : x.toInstance.Covers ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    ¬ x.toInstance.Covers ⟨2, by decide⟩ ⟨0, by decide⟩ ∧
    x.toInstance.alignments ⟨2, by decide⟩ = {13, 14} := by
  decide
example : x.conflictGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    x.conflictGraph.Adj ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    x.conflictGraph.Adj ⟨2, by decide⟩ ⟨1, by decide⟩ ∧
    ¬ x.conflictGraph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    ¬ x.conflictGraph.Adj ⟨2, by decide⟩ ⟨2, by decide⟩ := by
  decide
example : x.solutionOf [2, 0, 7] = {⟨0, by decide⟩, ⟨2, by decide⟩} ∧ x.solutionOf [] = ∅ := by
  decide

private theorem keyx : ∀ SC, x.toInstance.IsSatisfiable 1 x.conflictGraph SC →
    4 ≤ SC.card + 2 * x.toInstance.uncovered SC := by
  decide

example : mpsvcrDec 1 1 2 (BitstringEncoding.bitEncode (x, 8, 2)) = true := by
  unfold mpsvcrDec
  rw [BitstringEncoding.bitDecode_bitEncode]
  refine decide_eq_true ⟨x.solutionOf [0, 2], by decide, ?_⟩
  rw [Instance.cost, show (x.solutionOf [0, 2]).card = 2 by decide,
    show x.toInstance.uncovered (x.solutionOf [0, 2]) = 1 by decide]
  norm_num

example : mpsvcrDec 1 1 2 (BitstringEncoding.bitEncode (x, 7, 2)) = false := by
  unfold mpsvcrDec
  rw [BitstringEncoding.bitDecode_bitEncode]
  refine decide_eq_false fun ⟨SC, hSC, hc⟩ => ?_
  have := (Nat.cast_le (α := ℝ)).2 (keyx SC hSC)
  push_cast at this
  rw [Instance.cost] at hc
  norm_num at hc
  linarith

private theorem keyy1 : ∀ SC, y.toInstance.IsSatisfiable 1 y.conflictGraph SC →
    5 ≤ SC.card + 2 * y.toInstance.uncovered SC := by
  decide

example : mpsvcrDec 1 1 2 (BitstringEncoding.bitEncode (y, 4, 1)) = false := by
  unfold mpsvcrDec
  rw [BitstringEncoding.bitDecode_bitEncode]
  refine decide_eq_false fun ⟨SC, hSC, hc⟩ => ?_
  have := (Nat.cast_le (α := ℝ)).2 (keyy1 SC hSC)
  push_cast at this
  rw [Instance.cost] at hc
  norm_num at hc
  linarith

example : mpsvcrDec 1 1 2 [] = false := by
  unfold mpsvcrDec
  rfl

example : mpsvcrDec 2 1 2 (BitstringEncoding.bitEncode (y, 4, 1)) = true := by
  unfold mpsvcrDec
  rw [BitstringEncoding.bitDecode_bitEncode]
  refine decide_eq_true ⟨y.solutionOf [0, 1], by decide, ?_⟩
  rw [Instance.cost, show (y.solutionOf [0, 1]).card = 2 by decide,
    show y.toInstance.uncovered (y.solutionOf [0, 1]) = 1 by decide]
  norm_num

end DomainsTest.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
