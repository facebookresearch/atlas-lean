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

/-!
# Longuet-Higgins nonbonding-orbital bound and the nullity of forests

For a bipartite graph, the nullity (the number of nonbonding orbitals in the Hückel model) is at
least the number of vertices left uncovered by a maximum matching, with equality for forests.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Longuet-Higgins nonbonding-orbital bound.** Let $G$ be a finite simple graph with $n$
vertices that is bipartite with parts $S$ and its complement (either part may be empty), with
nullity $\eta(G)$ (the multiplicity of the adjacency eigenvalue $0$) and matching number
$\nu(G)$. Then $\eta(G) \ge n - 2\nu(G) \ge \big| |S| - |V \setminus S| \big|$. The graph with no
vertices is included.

Source: H. C. Longuet-Higgins, [*Some studies in molecular orbital theory I. Resonance structures and molecular orbitals in unsaturated hydrocarbons*, J. Chem. Phys. 18(3) (1950) 265–274](https://doi.org/10.1063/1.1747618) (not read; unverified). -/
public theorem_wanted longuetHiggins_nullity_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ) ≤ (nullity G : ℤ) ∧
      |(S.card : ℤ) - (Sᶜ.card : ℤ)| ≤ (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)

/-- **Nullity of forests.** If $G$ is a finite forest with $n$ vertices, nullity $\eta(G)$ and
matching number $\nu(G)$, then $\eta(G) = n - 2\nu(G)$. If $G$ is a tree with adjacency matrix
$A$, then $\det A \ne 0$ if and only if $G$ has a perfect matching (a Kekulé structure), and
$\det A \ne 0$ implies that $n$ is even.

Sources: H. Sachs, [*Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§II.4, p. 124)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=6):
for a tree, the number of matchings with $q$ edges is $(-1)^q a_{2q}$, where $a_k$ is the
coefficient of $x^{n-k}$ in its characteristic polynomial, and the tree has a perfect matching
exactly when $a_n \ne 0$, which forces $n$ to be even; the nullity formula for forests is derived
here from these coefficients;
D. M. Cvetković and I. Gutman, *The algebraic multiplicity of the number zero in the spectrum of
a bipartite graph*, Mat. Vesnik 9(24) (1972) 141–150 (not read; unverified). -/
public theorem_wanted forest_nullity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsAcyclic →
      (nullity G : ℤ) = (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)) ∧
    (G.IsTree →
      ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      ((G.adjMatrix ℝ).det ≠ 0 → Even (Fintype.card V)))

/-- **The hypotheses of the nullity theorems are needed.** The cycle $C_4$ on four vertices is
bipartite and not a forest, with matching number $2$ and nullity $2$, so the forest formula
$\eta = n - 2\nu$ fails for it. The triangle $K_3$ has matching number $1$ and nullity $0$, so the
bound $\eta \ge n - 2\nu$ fails without bipartiteness.

Source: derived here. -/
public theorem_wanted nullity_hypotheses_needed :
    (∃ S : Set (Fin 4), (SimpleGraph.cycleGraph 4).IsBipartiteWith S Sᶜ) ∧
      ¬ (SimpleGraph.cycleGraph 4).IsAcyclic ∧
      matchingNumber (SimpleGraph.cycleGraph 4) = 2 ∧ nullity (SimpleGraph.cycleGraph 4) = 2 ∧
      matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 ∧ nullity (⊤ : SimpleGraph (Fin 3)) = 0

end WantedExt.Chemistry.SpectralMolecularGraphTheory
