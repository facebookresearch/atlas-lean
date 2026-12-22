/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.EdgePolarity

open Cslib.Modal

private def emptyEdges : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun _ _ => False, fun w _ => w = true⟩

private def oneEdge : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun w v => w = false ∧ v = true, fun w _ => w = true⟩

private def withLoop : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun _ v => v = true, fun w _ => w = true⟩

-- Adding a loop at true does not destroy an existing diamond witness at false.
example : withLoop.Satisfies false (Formula.atom ()).dia := by
  let φ := Formula.atom ()
  apply φ.dia.satisfies_mono_edges (M := oneEdge) (N := withLoop) (φ.edgePolarity_dia trivial)
    (fun ⦃_ _⦄ h => h.2) (fun _ _ => Iff.rfl) false
  exact (oneEdge.satisfies_dia false φ).mpr ⟨true, ⟨rfl, rfl⟩, rfl⟩

-- A box of an atom transfers in the other direction, to a model with fewer edges.
example : emptyEdges.Satisfies false (.box (.atom ())) := by
  apply (Formula.box (.atom ())).satisfies_antitone_edges (M := emptyEdges) (N := oneEdge)
    ⟨rfl, trivial⟩ (fun ⦃_ _⦄ h => h.elim) (fun _ _ => Iff.rfl) false
  exact fun _ h => h.2

-- Adding an edge can falsify a box; the reverse implication is not generally valid.
example : emptyEdges.Satisfies false (.box .bot) ∧ ¬ oneEdge.Satisfies false (.box .bot) :=
  ⟨fun _ h => h, fun h => h true ⟨rfl, rfl⟩⟩
