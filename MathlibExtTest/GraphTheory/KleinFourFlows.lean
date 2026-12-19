/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.KleinFourFlows

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph SimpleGraph.EdgeIndexedMultigraph.Klein Finset

private def graph {V E : Type*} (t h : E → V) (ne : ∀ e, t e ≠ h e) :
    EdgeIndexedMultigraph V E where
  ends e := s(t e, h e)
  loopless e v eq := by
    rcases Sym2.eq_iff.mp eq with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ne e (a.trans b.symm)
private def orient {V E : Type*} (t h : E → V) (ne) : EdgeOrientation (graph t h ne) :=
  ⟨t, h, fun _ => rfl⟩

-- Three parallel edges between two vertices are adjacent in the line graph. Each
-- pair is a genuine 2-circuit on distinct edge identities, not a simple-graph loop.
private def t (_ : Fin 3) := false
private def h (_ : Fin 3) := true
private theorem ne : ∀ e, t e ≠ h e := by decide +kernel
private abbrev theta := graph t h ne
private abbrev direction := orient t h ne
private def layers : Fin 3 → Finset (Fin 3) := ![{0, 2}, {1, 2}, {0, 1}]
private theorem cubic : ∀ v, theta.degree v = 3 := by
  intro v
  let _ : DecidablePred (theta.Inc v) := fun e => inferInstanceAs (Decidable (v ∈ theta.ends e))
  rw [← theta.filter_inc_card v]
  exact (by decide +kernel : ∀ v : Bool, (univ.filter (fun e => v ∈ theta.ends e)).card = 3) v
private theorem pass : checkFlow theta paint = true := by decide +kernel
private theorem flow : direction.IsNowhereZeroFlow paint := (checkFlow_iff direction _).mp pass
example : supports paint = layers := by decide +kernel
example : ThreeCover theta layers := by
  have e := (coverEquiv direction ⟨paint, flow⟩).prop
  rw [coverEquiv_apply] at e
  exact (by decide +kernel : supports paint = layers) ▸ e
private def output := buildCover theta [0, 1, 2] paint
private theorem output_eq : output = some (fun i => [layers i]) := by decide +kernel
example : ∀ i, Circuit theta (layers i) := by
  intro i; have ok := buildCover_sound direction [0, 1, 2] paint output_eq
  exact (ok.2.1 i).1 _ (by simp)
example : (univ.filter (fun f : Fin 3 → Label => checkFlow theta f)).card = 6 := by decide +kernel
example : checkFlow theta (fun _ => paint 0) = false := by decide +kernel
example : Nonempty (theta.lineGraph.Coloring (Fin 3)) :=
  ⟨(taitEquiv direction cubic).symm ⟨paint, flow⟩⟩
example : (direction.reverseOn {0, 2}).IsNowhereZeroFlow paint :=
  (orientation_iff direction _ paint).mp flow

-- In K₄ each pair of opposite edges gets a common colour; each support is a
-- four-edge circuit. A three-edge cut at a vertex sees all three colours.
private def kt : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def kh : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
private theorem kn : ∀ e, kt e ≠ kh e := by decide +kernel
private abbrev tetra := graph kt kh kn
private abbrev kd := orient kt kh kn
private def kc : Fin 6 → Fin 3 := ![0, 1, 2, 2, 1, 0]
private def kf := paint ∘ kc
example : checkFlow tetra kf = true := by decide +kernel
example : ∀ i, (supports kf i).card = 4 := by decide +kernel
example : ∀ i : Fin 3, ((crossing kd univ {0}).filter (fun e => kc e = i)).card = 1 := by
  decide +kernel
example : buildCover tetra [0, 1, 2, 3, 4, 5] kf = some (fun i => [supports kf i]) := by
  decide +kernel

-- A noncubic example: two triangles sharing just their centre. All six edges may
-- have the SAME nonzero flow value. One even layer has degree four at the centre,
-- so it must split instead of being called a single circuit. Two equal layers count twice.
private def bt : Fin 6 → Fin 5 := ![0, 1, 2, 0, 3, 4]
private def bh : Fin 6 → Fin 5 := ![1, 2, 0, 3, 4, 0]
private theorem bn : ∀ e, bt e ≠ bh e := by decide +kernel
private abbrev bow := graph bt bh bn
private def red (_ : Fin 6) := paint 0
example : checkFlow bow red = true ∧ atom bow univ = false := by decide +kernel
private def bowLayers : Fin 3 → List (Finset (Fin 6)) :=
  ![[{0, 1, 2}, {3, 4, 5}], [], [{0, 1, 2}, {3, 4, 5}]]
example : buildCover bow [0, 1, 2, 3, 4, 5] red = some bowLayers := by decide +kernel

-- In the simple K₄ case one may forget labels and still obtain genuine Mathlib cycles.
-- That conclusion cannot be transferred through a parallel digon in the theta graph.
example : ∃ W : List (Σ v, tetra.underlying.Walk v v), (∀ w ∈ W, w.2.IsCycle) ∧
    ∀ a ∈ tetra.underlying.edgeSet, W.countP (fun w => decide (a ∈ w.2.edges)) = 2 := by
  have inj : Function.Injective tetra.ends := by
    intro e d; exact (by decide +kernel : ∀ i j : Fin 6, tetra.ends i = tetra.ends j → i = j) e d
  exact simple_double_cover kd inj ((checkFlow_iff kd kf).mp (by decide +kernel))

-- One labeled crossing edge is an obstruction regardless of its proposed nonzero colour.
private def lone := orient (fun _ : Fin 1 => false) (fun _ => true) (fun _ => by decide)
example : ¬ ∃ f : Fin 1 → Label, lone.IsNowhereZeroFlow f := by
  rintro ⟨f, ok⟩; exact cut_ne_one lone ok {false} (by decide +kernel)

-- Cubicity cannot be dropped from the flow-to-Tait implication. The bow tie has a
-- nowhere-zero flow, but its four edges at vertex 0 cannot receive distinct colours.
example : (orient bt bh bn).IsNowhereZeroFlow red ∧
    ¬ Nonempty (bow.lineGraph.Coloring (Fin 3)) := by
  constructor
  · apply (checkFlow_iff (orient bt bh bn) red).mp; decide +kernel
  · rintro ⟨c⟩
    let e : Fin 4 → Fin 6 := ![0, 2, 3, 5]
    have clique : ∀ i j : Fin 4, i ≠ j → bow.lineGraph.Adj (e i) (e j) := by
      intro i j ne
      refine ⟨?_, 0, ?_, ?_⟩
      · exact ((by decide +kernel) : ∀ x y : Fin 4, x ≠ y → e x ≠ e y) i j ne
      · exact ((by decide +kernel) : ∀ i : Fin 4, 0 ∈ bow.ends (e i)) i
      · exact ((by decide +kernel) : ∀ i : Fin 4, 0 ∈ bow.ends (e i)) j
    have inj : Function.Injective (fun i : Fin 4 => c (e i)) := by
      intro x y eq; by_contra ne; exact (c.valid (clique x y ne)) eq
    have impossible := Fintype.card_le_of_injective _ inj
    simp at impossible

-- An incomplete search order and an invalid flow both can return none. With a
-- complete search order, a single (non-even) edge still cannot decompose into circuits.
example : checkFlow theta paint = true ∧ buildCover theta [] paint = none ∧
    decompose theta [0, 1, 2] {0} = none := by decide +kernel
