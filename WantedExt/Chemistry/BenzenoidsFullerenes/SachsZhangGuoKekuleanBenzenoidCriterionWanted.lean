/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Sachs peak–valley characterization of Kekuléan benzenoids

A benzenoid system has a Kekulé structure exactly when it has as many peaks as valleys joined
by pairwise disjoint monotone paths, equivalently when every straight cut segment satisfies a
colour-balance inequality.

## Cut segments in lattice coordinates

A cut segment is perpendicular to one of the three edge directions, has its endpoints on the
perimeter, meets the perimeter only there, and passes through the midpoints of the edges it
crosses. Between two consecutive crossed edges it runs through the interior of a hexagon of the
system, so it is the segment through the centres of a maximal straight run of hexagons
`s, s + d, …, s + m d` of the system, for a direction `d ∈ {(1, 0), (0, 1), (1, 1)}` of the
dual triangular lattice, with `s - d` and `s + (m + 1) d` not in the system. It crosses the
`m + 2` parallel edges shared by consecutive members of `s - d, s, …, s + (m + 1) d`.
Deleting these edges leaves two components, the black ends of the crossed edges all lying in
one of them, `B_S`; here `B_S` is taken as the set of vertices reachable after the deletion from
some black end of a crossed edge.

Sources: H. Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), 89–99,
https://doi.org/10.1007/bf02579161; S. J. Cyvin and I. Gutman, *Kekulé Structures in
Benzenoid Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- The three directions of the dual triangular lattice of hexagon labels. -/
def cutDirections : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (1, 1)}

/-- The hexagon label `s + t d`. -/
def hexStep (s d : ℤ × ℤ) (t : ℤ) : ℤ × ℤ :=
  (s.1 + t * d.1, s.2 + t * d.2)

/-- A maximal straight run `s, s + d, …, s + m d` of hexagons of `B`: all lie in `B`, while
`s - d` and `s + (m + 1) d` do not. These runs correspond to the cut segments of `B`
perpendicular to the edges shared along the direction `d`. -/
def IsCutRun (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : Prop :=
  (∀ t : ℤ, 0 ≤ t → t ≤ (m : ℤ) → hexStep s d t ∈ B.hexagons) ∧
    hexStep s d (-1) ∉ B.hexagons ∧ hexStep s d ((m : ℤ) + 1) ∉ B.hexagons

/-- The set `S` of edges crossed by the cut segment of the run `s, …, s + m d`: the edges of `B`
shared by `s + t d` and `s + (t + 1) d` for `-1 ≤ t ≤ m`, which are `m + 2` parallel edges. -/
def cutEdges (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : Set (Sym2 B.Vertex) :=
  {e | e ∈ B.graph.edgeSet ∧ ∃ t : ℤ, -1 ≤ t ∧ t ≤ (m : ℤ) ∧
    ∀ v ∈ e, v.1 ∈ hexagonVertices (hexStep s d t) ∧ v.1 ∈ hexagonVertices (hexStep s d (t + 1))}

/-- The side `B_S` of a cut: the vertices reachable, after deleting the crossed edges `S`, from
a black end of a crossed edge. -/
def cutSide (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : Set B.Vertex :=
  {v | ∃ e ∈ cutEdges B d s m, ∃ u ∈ e,
    IsBlack u.1 ∧ (B.graph.deleteEdges (cutEdges B d s m)).Reachable u v}

/-- The colour excess `n_b(X) - n_w(X)` of a set `X` of vertices of `B`. -/
noncomputable def colourExcess (B : BenzenoidSystem) (X : Set B.Vertex) : ℤ :=
  (Set.ncard {v | v ∈ X ∧ IsBlack v.1} : ℤ) - Set.ncard {v | v ∈ X ∧ ¬ IsBlack v.1}

open BenzenoidSystem

/-- Sachs peak–valley and cut criterion: for a benzenoid system `B` the following are
equivalent: (1) `B` has a Kekulé structure; (2) `B` has `k` peaks and `k` valleys for some `k`,
joined by `k` pairwise vertex-disjoint monotone paths; (3) `n_b(B) = n_w(B)` and every cut
segment, with crossed edge set `S` (of size `m + 2` for a run of `m + 1` hexagons), satisfies
`0 ≤ n_b(B_S) - n_w(B_S) ≤ |S|`. The balance condition alone is not sufficient.

Source: H. Sachs, Combinatorica 4 (1984), 89–99, https://doi.org/10.1007/bf02579161; Cyvin and
Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted sachs_kekulean_iff (B : BenzenoidSystem) :
    (0 < kekuleCount B.graph ↔
      ∃ k : ℕ, ∃ (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley),
        Nonempty (B.MonotonePathSystem (fun i => (P i).1) (fun j => (Q j).1))) ∧
    (0 < kekuleCount B.graph ↔
      colourExcess B Set.univ = 0 ∧
        ∀ d ∈ cutDirections, ∀ (s : ℤ × ℤ) (m : ℕ), IsCutRun B d s m →
          0 ≤ colourExcess B (cutSide B d s m) ∧
            colourExcess B (cutSide B d s m) ≤ (m : ℤ) + 2)

end WantedExt.Chemistry.BenzenoidsFullerenes
