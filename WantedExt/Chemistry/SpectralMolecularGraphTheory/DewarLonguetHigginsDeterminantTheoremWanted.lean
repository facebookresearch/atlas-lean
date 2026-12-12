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
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Dewar–Longuet-Higgins determinant and algebraic structure count theorem -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- The number `K_s` of permutations `σ` of `{1, …, m}` with sign `s` such that
`u_i w_{σ(i)}` is an edge for every `i`, for labelings `u = ePos` of `V₊` and `w = eNeg` of `V₋`.
Such permutations are exactly the permutations `σ_M` of the perfect matchings
`M = {u_i w_{σ_M(i)}}` (Kekulé structures), so `K₊ = kekuleSignCount G ePos eNeg 1` and
`K₋ = kekuleSignCount G ePos eNeg (-1)` count the perfect matchings of each sign.

Source: M. J. S. Dewar and H. C. Longuet-Higgins, *The correspondence between the resonance and
molecular orbital theories*, Proc. R. Soc. Lond. A 214 (1952) 482–493,
https://doi.org/10.1098/rspa.1952.0184. -/
def kekuleSignCount {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {m : ℕ} (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) (s : ℤˣ) :
    ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    Equiv.Perm.sign σ = s ∧ ∀ i : Fin m, G.Adj (ePos i).1 (eNeg (σ i)).1).card

/-- A **plane drawing** of `G` in the plane `ℂ ≅ ℝ²`: distinct points for the vertices, and for each
edge `uv` an injective continuous arc `[0, 1] → ℂ` from the point of one endpoint to the point of
the other, such that no arc passes through a vertex point in its interior and two distinct arcs
meet only at endpoints.

Source: Dewar and Longuet-Higgins, Proc. R. Soc. Lond. A 214 (1952) 482–493,
https://doi.org/10.1098/rspa.1952.0184. -/
structure PlaneDrawing {V : Type*} (G : SimpleGraph V) where
  /-- The point representing each vertex. -/
  pos : V → ℂ
  /-- The arc representing each edge. -/
  arc : G.edgeSet → unitInterval → ℂ
  pos_injective : Function.Injective pos
  arc_continuous : ∀ e : G.edgeSet, Continuous (arc e)
  arc_injective : ∀ e : G.edgeSet, Function.Injective (arc e)
  arc_endpoints : ∀ e : G.edgeSet, Sym2.map pos (e : Sym2 V) = s(arc e 0, arc e 1)
  arc_avoids_vertices : ∀ (e : G.edgeSet) (t : unitInterval) (v : V),
    arc e t = pos v → t = 0 ∨ t = 1
  arcs_meet_at_ends : ∀ (e e' : G.edgeSet), e ≠ e' → ∀ t t' : unitInterval,
    arc e t = arc e' t' → t = 0 ∨ t = 1

/-- The point set of a plane drawing: all vertex points and all edge arcs. Its complement's
connected components are the faces of the drawing.

Source: Dewar and Longuet-Higgins, Proc. R. Soc. Lond. A 214 (1952) 482–493,
https://doi.org/10.1098/rspa.1952.0184. -/
def PlaneDrawing.image {V : Type*} {G : SimpleGraph V} (D : PlaneDrawing G) : Set ℂ :=
  Set.range D.pos ∪ ⋃ e : G.edgeSet, Set.range (D.arc e)

/-- Every bounded face of the drawing `D` (a bounded connected component of the complement of the
drawing) has as frontier the drawn image of a cycle of `G` of length `≡ 2 (mod 4)`; for a benzenoid
system all bounded faces are hexagons.

Source: Dewar and Longuet-Higgins, Proc. R. Soc. Lond. A 214 (1952) 482–493,
https://doi.org/10.1098/rspa.1952.0184. -/
def PlaneDrawing.BoundedFacesTwoModFour {V : Type*} {G : SimpleGraph V}
    (D : PlaneDrawing G) : Prop :=
  ∀ x : ℂ, x ∉ D.image → Bornology.IsBounded (connectedComponentIn D.imageᶜ x) →
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length % 4 = 2 ∧
      frontier (connectedComponentIn D.imageᶜ x) =
        {z | ∃ e : G.edgeSet, (e : Sym2 V) ∈ w.edges ∧ z ∈ Set.range (D.arc e)}

/-- **Dewar–Longuet-Higgins, unbalanced case.** If a bipartite graph has parts `V₊ = S`, `V₋ = Sᶜ`
of different sizes, then `det A = 0` and `G` has no perfect matching. The statement also holds for
the empty graph, so the source's `n ≥ 1` is not needed.

Sources: Michael James Stewart Dewar and Hugh Christopher Longuet-Higgins, *The correspondence
between the resonance and molecular orbital theories*, Proc. R. Soc. Lond. A 214(1119) (1952)
482–493, https://doi.org/10.1098/rspa.1952.0184; Ivan Gutman and Oskar E. Polansky, *Mathematical
Concepts in Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted dewarLonguetHiggins_unbalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ → S.card ≠ Sᶜ.card →
      (G.adjMatrix ℝ).det = 0 ∧ ¬ ∃ M : G.Subgraph, M.IsPerfectMatching

/-- **Dewar–Longuet-Higgins determinant theorem.** Let `G` be bipartite with parts `V₊ = S`,
`V₋ = Sᶜ` of equal size `m = n / 2`, labeled `V₊ = {u_1, …, u_m}` by `ePos` and
`V₋ = {w_1, …, w_m}` by `eNeg`. The perfect matchings (Kekulé structures) of `G` are counted by
`K = K₊ + K₋`, where `K_±` counts those whose permutation `σ_M` has sign `±1`, and with
`ASC(G) = |K₊ - K₋|`, `det A = (-1)^(n/2) ASC(G)²`. Since this holds for every pair of labelings,
`ASC(G)` does not depend on them.

Sources: Dewar and Longuet-Higgins, Proc. R. Soc. Lond. A 214(1119) (1952) 482–493,
https://doi.org/10.1098/rspa.1952.0184; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted dewarLonguetHiggins_det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (m : ℕ)
    (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      Nat.card {M : G.Subgraph // M.IsPerfectMatching} =
          kekuleSignCount G ePos eNeg 1 + kekuleSignCount G ePos eNeg (-1) ∧
        (G.adjMatrix ℝ).det = (-1 : ℝ) ^ m *
          (((kekuleSignCount G ePos eNeg 1 : ℤ) -
            (kekuleSignCount G ePos eNeg (-1) : ℤ)).natAbs : ℝ) ^ 2

/-- **Dewar–Longuet-Higgins, plane case.** If moreover `G` has a plane drawing in which every
bounded face is bounded by a cycle of length `≡ 2 (mod 4)` (for example a benzenoid system), then
all perfect matchings have the same sign (`K₊ = 0` or `K₋ = 0`), so `ASC(G) = K`,
`det A = (-1)^(n/2) K²`, and `A` is nonsingular iff `G` has a Kekulé structure.

Sources: Dewar and Longuet-Higgins, Proc. R. Soc. Lond. A 214(1119) (1952) 482–493,
https://doi.org/10.1098/rspa.1952.0184; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted dewarLonguetHiggins_plane {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (m : ℕ)
    (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) (D : PlaneDrawing G) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ → D.BoundedFacesTwoModFour →
      (kekuleSignCount G ePos eNeg 1 = 0 ∨ kekuleSignCount G ePos eNeg (-1) = 0) ∧
        (G.adjMatrix ℝ).det = (-1 : ℝ) ^ m *
          (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ) ^ 2 ∧
        ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
