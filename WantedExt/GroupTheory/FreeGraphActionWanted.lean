/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGraphActionWanted

/-- **Free action of a group on a graph.** For a group acting by automorphisms of an
undirected simple graph, the requested predicate holds exactly when every nonidentity element
fixes no vertex and no unordered edge. Membership in `MulAction.stabilizer G v` means fixing
`v`; equality in `Sym2 V` includes swapping the endpoints, so the edge condition also excludes
inversions. The subtype specifies the predicate rather than leaving its meaning unspecified.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Definition 3.1.8,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public def_wanted IsFreeGraphAction (G V : Type*) [Group G] [MulAction G V]
    (X : SimpleGraph V)
    (h_aut : ∀ (g : G) (v w : V), X.Adj (g • v) (g • w) ↔ X.Adj v w) :
    {P : Prop // P ↔ ∀ (g : G), g ≠ 1 →
      (∀ v : V, g ∉ MulAction.stabilizer G v) ∧
        ∀ (v w : V), X.Adj v w → s(g • v, g • w) ≠ s(v, w)}

end MathlibExt.GroupTheory.FreeGraphActionWanted
