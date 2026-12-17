/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval
public import Domains.Chemistry.SpectralMolecularGraphTheory.KekuleStructures

/-!
# Dewar–Longuet-Higgins determinant and algebraic structure count theorem

For a bipartite graph, the determinant of the adjacency matrix is determined by the numbers of
Kekulé structures (perfect matchings) of each parity, and for a plane graph whose bounded faces are
cycles of length $2$ modulo $4$ all Kekulé structures have the same parity.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Bounded faces of length $2$ modulo $4$.** A plane drawing of a graph $G$ has this property
when every bounded face (a bounded connected component of the complement of the union of its
vertex points and edge arcs) has as frontier the union of the drawn arcs of the edges of some
cycle of $G$ whose length is congruent to $2$ modulo $4$.

Source: M. J. S. Dewar and H. C. Longuet-Higgins, [*The correspondence between the resonance and molecular orbital theories*, Proc. R. Soc. Lond. A 214(1119) (1952) 482–493](https://doi.org/10.1098/rspa.1952.0184) (not read; unverified). -/
def PlaneDrawing.BoundedFacesTwoModFour {V : Type*} {G : SimpleGraph V}
    (D : PlaneDrawing G) : Prop :=
  ∀ x : ℂ, x ∉ D.image → Bornology.IsBounded (connectedComponentIn D.imageᶜ x) →
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length % 4 = 2 ∧
      frontier (connectedComponentIn D.imageᶜ x) =
        {z | ∃ e : G.edgeSet, (e : Sym2 V) ∈ w.edges ∧ z ∈ Set.range (D.arc e)}

/-- **Dewar–Longuet-Higgins theorem, unbalanced parts.** If a finite simple graph $G$ is bipartite
with parts $S$ and its complement of different sizes, then its adjacency matrix $A$ has
$\det A = 0$, and $G$ has no perfect matching.

Source: M. J. S. Dewar and H. C. Longuet-Higgins, [*The correspondence between the resonance and molecular orbital theories*, Proc. R. Soc. Lond. A 214(1119) (1952) 482–493](https://doi.org/10.1098/rspa.1952.0184) (not read; unverified). -/
public theorem_wanted dewarLonguetHiggins_unbalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ → S.card ≠ Sᶜ.card →
      (G.adjMatrix ℝ).det = 0 ∧ ¬ ∃ M : G.Subgraph, M.IsPerfectMatching

/-- **Dewar–Longuet-Higgins determinant theorem.** Let $G$ be a finite simple graph that is
bipartite with parts $S$ and its complement, labeled $S = \{u_1, \dots, u_m\}$ and
$V \setminus S = \{w_1, \dots, w_m\}$ (so both parts have $m$ elements), with adjacency matrix
$A$, and let $K_+$ and $K_-$ be the numbers of permutations $\sigma$ of $\{1, \dots, m\}$ of sign
$1$ and of sign $-1$ for which $u_i w_{\sigma(i)}$ is an edge for every $i$. Then the number of
perfect matchings (Kekulé structures) of $G$ is $K = K_+ + K_-$, and
$\det A = (-1)^m (K_+ - K_-)^2$. In particular the algebraic structure count $|K_+ - K_-|$ is
determined by $\det A$ and does not depend on the labelings.

Source: M. J. S. Dewar and H. C. Longuet-Higgins, [*The correspondence between the resonance and molecular orbital theories*, Proc. R. Soc. Lond. A 214(1119) (1952) 482–493](https://doi.org/10.1098/rspa.1952.0184) (not read; unverified). -/
public theorem_wanted dewarLonguetHiggins_det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (m : ℕ)
    (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      Nat.card {M : G.Subgraph // M.IsPerfectMatching} =
          kekuleSignCount G ePos eNeg 1 + kekuleSignCount G ePos eNeg (-1) ∧
        (G.adjMatrix ℝ).det = (-1 : ℝ) ^ m *
          (((kekuleSignCount G ePos eNeg 1 : ℤ) -
            (kekuleSignCount G ePos eNeg (-1) : ℤ)).natAbs : ℝ) ^ 2

/-- **Dewar–Longuet-Higgins theorem for plane graphs.** With $G$, $m$, $A$, $K_+$, $K_-$ and $K$
as in the determinant theorem, suppose moreover that $G$ has a plane drawing in which every bounded
face has as frontier the drawn arcs of a cycle of length congruent to $2$ modulo $4$. Then
$K_+ = 0$ or $K_- = 0$, $\det A = (-1)^m K^2$, and $\det A \ne 0$ if and only if $G$ has a perfect
matching.

Source: M. J. S. Dewar and H. C. Longuet-Higgins, [*The correspondence between the resonance and molecular orbital theories*, Proc. R. Soc. Lond. A 214(1119) (1952) 482–493](https://doi.org/10.1098/rspa.1952.0184) (not read; unverified). -/
public theorem_wanted dewarLonguetHiggins_plane {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (m : ℕ)
    (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) (D : PlaneDrawing G) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ → PlaneDrawing.BoundedFacesTwoModFour D →
      (kekuleSignCount G ePos eNeg 1 = 0 ∨ kekuleSignCount G ePos eNeg (-1) = 0) ∧
        (G.adjMatrix ℝ).det = (-1 : ℝ) ^ m *
          (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ) ^ 2 ∧
        ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
