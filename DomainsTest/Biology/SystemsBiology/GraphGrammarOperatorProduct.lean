/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A one-vertex diagnostic for graph-grammar operator products

Work in the sector with exactly one occupied vertex of one fixed label. No rule creates,
removes, or relabels a vertex; a graph is specified by the absence or presence of its loop.
Rows index the final state and columns the initial state. There are no hanging edges to clean.
-/

@[expose] public section

namespace GraphGrammarOperatorProductTest

open Matrix

/-- For a finite set `V` of preserved rule vertices of the one available label, with sets `L`, `R`
of input and output loops, this is the rule's two-state matrix on a host with one occupied vertex.
The rate and normalization are one. There are `(1)↓|V|` injective assignments; on an assignment
we annihilate the input loops and then create the output loops. The preserved vertex label acts
as the identity on this sector. If `|V| > 1`, there is no assignment and the matrix is zero.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (5), (6), (19a), and (26). -/
def ruleMatrix {V : Type*} [Fintype V] (L R : Finset V) : Matrix (Fin 2) (Fin 2) ℕ :=
  (1 : ℕ).descFactorial (Fintype.card V) •
    ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ R.card * !![0, 1; 0, 0] ^ L.card)

/-- For two unary, vertex-preserving rules of the same fixed label and unit rate and normalization,
this is the overlap sum specified by edge-maximal common subgraphs. Write `Lᵢ` and `Rᵢ` for the
sets of input and output loops. The empty overlap gives disjoint unions. The only nonempty
vertex overlap is the identity on the vertex; its edge-maximal set of loops is `H = R₁ ∩ L₂`.
Gluing uses ordinary union of link sets after identifying the vertex. Both summands act on
one occupied host vertex; no vertex deletion distinguishes the two hanging-edge conventions.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (33)–(35) and (48). -/
def overlapSum (L₁ R₁ L₂ R₂ : Finset (Fin 1)) : Matrix (Fin 2) (Fin 2) ℕ :=
  let H := R₁ ∩ L₂
  ruleMatrix (L₁.disjSum L₂) (R₁.disjSum R₂) + ruleMatrix (L₁ ∪ (L₂ \ H)) (R₂ ∪ (R₁ \ H))

/-- Let both input patterns consist of one preserved vertex with no loop, and both outputs of
that vertex with its loop. With unit rate and normalization on a one-vertex host, the entry
from the loopless state to the looped state is zero for the sequential matrix product and one
for the subgraph-overlap sum. This finite calculation is derived here.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (5), (6), (19a), and (33)–(35). -/
theorem loopInsertionTwice :
    let L : Finset (Fin 1) := ∅
    let R : Finset (Fin 1) := {0}
    (ruleMatrix L R * ruleMatrix L R) 1 0 = 0 ∧ overlapSum L R L R 1 0 = 1 := by
  decide

end GraphGrammarOperatorProductTest
