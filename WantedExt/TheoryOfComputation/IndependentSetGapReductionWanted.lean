/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.FiniteAlphabetTM2
public import CSLibExt.Logics.Propositional.CNF.Basic
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Bits
public import Mathlib.Basic.Real.Basic

/-!
# Gap reduction to independent sets in three-colourable graphs
-/

@[expose] public section

namespace Cslib.IndependentSetGapReductionWanted

open Cslib.Logic.LegacyPL

def encodeNat (n : ℕ) : List Bool :=
  MetaMathlibExt.BitstringEncoding.delimit n.bits

def encodeLiteral (l : ℕ × Bool) : List Bool :=
  l.2 :: encodeNat l.1

def encodeClause (C : CNFClause) : List Bool :=
  encodeNat C.length ++ C.flatMap encodeLiteral

def encodeCNF (φ : CNF) : List Bool :=
  encodeNat φ.length ++ φ.flatMap encodeClause

abbrev FiniteGraph := (n : ℕ) × SimpleGraph (Fin n)

noncomputable def encodeGraph (G : FiniteGraph) : List Bool := by
  classical
  exact encodeNat G.1 ++
    (List.ofFn fun i : Fin G.1 =>
      List.ofFn fun j : Fin G.1 => decide (G.2.Adj i j)).flatten

/-- **Gap reduction to independent sets in three-colourable graphs.** For every real
`0 < δ < 1 / 3`, there is a deterministic finite-alphabet polynomial-time TM2 reduction,
with the identity input encoder on all binary words, that outputs a nonempty finite simple
graph. A separate polynomial over `ℕ` bounds its encoded output length on every word.
Naturals are encoded by framing their low-to-high `Nat.bits` as `1b … 0`; literals have
their sign before the framed variable name; clause and formula lists have framed lengths.
Graphs have vertices `Fin n` and are encoded by their framed order followed by the complete
row-major adjacency matrix, including diagonal entries. For each encoded CNF whose clauses
have length at most three, satisfiability implies proper three-colourability, while
unsatisfiability implies that its maximum independent-set size is strictly less than
`δ * n`. The latter size is Mathlib's `SimpleGraph.indepNum`, with both sizes cast to `ℝ`.
These two guarantees apply only to formula encodings; computation and the output length
bound apply to all words.

Sources: [Comparator statement, `OAI.LargeIndependentSets.mainTheoremReal`]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IndependentSets.lean#L76-L80)
and [formalization scope]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/106.md). -/
theorem_wanted independentSet_gap_reduction (δ : ℝ) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 3) :
    ∃ (F : List Bool → FiniteGraph) (p : Polynomial ℕ),
      Nonempty (Cslib.Complexity.FiniteAlphabetTM2ComputableInPolyTime id encodeGraph F) ∧
      (∀ w : List Bool, 0 < (F w).1) ∧
      (∀ w : List Bool, (encodeGraph (F w)).length ≤ p.eval w.length) ∧
      ∀ φ : CNF, (∀ C ∈ φ, C.length ≤ 3) →
        let G := F (encodeCNF φ)
        (CNFSat φ → G.2.Colorable 3) ∧
        (¬ CNFSat φ → (G.2.indepNum : ℝ) < δ * (G.1 : ℝ))

end Cslib.IndependentSetGapReductionWanted
