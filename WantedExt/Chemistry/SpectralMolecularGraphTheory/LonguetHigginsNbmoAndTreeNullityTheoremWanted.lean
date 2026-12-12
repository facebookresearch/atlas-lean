/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Longuet-Higgins NBMO and Cvetković–Gutman tree nullity theorem -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- The nullity `η(G)`: the multiplicity of `0` as an adjacency eigenvalue of `G`, i.e. the number
of nonbonding molecular orbitals (eigenvalue `α` of the Hückel matrix `α I + β A`, `β ≠ 0`).

Source: H. C. Longuet-Higgins, *Some Studies in Molecular Orbital Theory I*, J. Chem. Phys. 18
(1950) 265–274, https://doi.org/10.1063/1.1747618. -/
noncomputable def nullity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v => adjEigenvalues G v = 0).card

/-- The matching number `ν(G)`: the maximum number of pairwise disjoint edges, i.e. the largest
edge count of a matching subgraph of `G` (for a finite graph the set of edge counts is finite and
contains `0`).

Source: Longuet-Higgins, J. Chem. Phys. 18 (1950) 265–274, https://doi.org/10.1063/1.1747618. -/
noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- **Longuet-Higgins NBMO bound, part (a).** If `G` is bipartite with parts `V₊ = S` and
`V₋ = Sᶜ` (either may be empty), then `η(G) ≥ n - 2 ν(G) ≥ | |V₊| - |V₋| |`. Integer arithmetic
avoids truncated subtraction. The statement also holds for the empty graph, so the source's
`n ≥ 1` is not needed.

Sources: H. C. Longuet-Higgins, *Some Studies in Molecular Orbital Theory I. Resonance Structures
and Molecular Orbitals in Unsaturated Hydrocarbons*, J. Chem. Phys. 18(3) (1950) 265–274,
https://doi.org/10.1063/1.1747618; Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in
Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted longuetHiggins_nullity_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ) ≤ (nullity G : ℤ) ∧
      |(S.card : ℤ) - (Sᶜ.card : ℤ)| ≤ (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)

/-- **Cvetković–Gutman tree nullity theorem, part (b).** If `G` is a forest then
`η(G) = n - 2 ν(G)`. In particular, for a tree, the adjacency matrix is nonsingular iff the tree
has a perfect matching (a Kekulé structure), and then `n` is even.

Sources: Longuet-Higgins, J. Chem. Phys. 18(3) (1950) 265–274,
https://doi.org/10.1063/1.1747618; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted forest_nullity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsAcyclic →
      (nullity G : ℤ) = (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)) ∧
    (G.IsTree →
      ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      ((G.adjMatrix ℝ).det ≠ 0 → Even (Fintype.card V)))

/-- **The hypotheses of the nullity theorems are needed.** The even cycle
`C₄ = SimpleGraph.cycleGraph 4` is bipartite and not
a forest, with `n - 2 ν = 0` but `η(C₄) = 2`, so part (b) fails for bipartite graphs with cycles;
the triangle `K₃` has `n - 2 ν = 1` but `η(K₃) = 0`, so part (a) fails without bipartiteness.

Sources: Longuet-Higgins, J. Chem. Phys. 18(3) (1950) 265–274,
https://doi.org/10.1063/1.1747618; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted nullity_hypotheses_needed :
    (∃ S : Set (Fin 4), (SimpleGraph.cycleGraph 4).IsBipartiteWith S Sᶜ) ∧
      ¬ (SimpleGraph.cycleGraph 4).IsAcyclic ∧
      matchingNumber (SimpleGraph.cycleGraph 4) = 2 ∧ nullity (SimpleGraph.cycleGraph 4) = 2 ∧
      matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 ∧ nullity (⊤ : SimpleGraph (Fin 3)) = 0

end WantedExt.Chemistry.SpectralMolecularGraphTheory
