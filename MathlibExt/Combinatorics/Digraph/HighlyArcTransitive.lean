/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Highly arc transitive digraphs

`s`-arcs, automorphisms and high arc transitivity of Mathlib `Digraph`s, as on the Open Problem
Garden pages on highly arc transitive digraphs: an `s`-arc is a sequence `(x 0, …, x s)` with each
`x i → x (i + 1)` an arc and `x (i - 1) ≠ x (i + 1)` for `1 ≤ i ≤ s - 1`, and a digraph is highly
arc transitive when for every `s ≥ 0` its automorphisms act transitively on its `s`-arcs.

Source: Open Problem Garden, Universal highly arc transitive digraphs (node 677; P. J. Cameron,
C. E. Praeger and N. C. Wormald),
http://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs. UnsolvedMath record
UM-00003302 (`OPG-677`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

/-- `(x 0, …, x s)` is an `s`-arc of `D` (the source page's definition): `x i → x (i + 1)` is an
arc for each `i < s`, and `x (i - 1) ≠ x (i + 1)` for each `1 ≤ i ≤ s - 1`. -/
def IsSArc {V : Type} (D : Digraph V) (s : ℕ) (x : ℕ → V) : Prop :=
  (∀ i < s, D.Adj (x i) (x (i + 1))) ∧ ∀ i, i + 2 ≤ s → x i ≠ x (i + 2)

/-- `σ` is an automorphism of `D`. -/
def IsAutomorphism {V : Type} (D : Digraph V) (σ : V ≃ V) : Prop :=
  ∀ u v, D.Adj (σ u) (σ v) ↔ D.Adj u v

/-- `D` is highly arc transitive: for every `s ≥ 0` its automorphism group acts transitively on its
`s`-arcs (for `s = 0`: on its vertices). -/
def IsHighlyArcTransitive {V : Type} (D : Digraph V) : Prop :=
  ∀ (s : ℕ) (x y : ℕ → V), IsSArc D s x → IsSArc D s y →
    ∃ σ : V ≃ V, IsAutomorphism D σ ∧ ∀ i ≤ s, σ (x i) = y i

end MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted
