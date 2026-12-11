/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.Geometry.CrossingFreeDrawingWanted

structure PlaneDrawing (V E : Type*) [Finite V] [Finite E] (ends : E → Sym2 V) where
  pos : V → EuclideanSpace ℝ (Fin 2)
  edgeImage : E → Set (EuclideanSpace ℝ (Fin 2))

def IsArcBetween (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ γ : ↥unitInterval → EuclideanSpace ℝ (Fin 2),
    Topology.IsEmbedding γ ∧ Set.range γ = S ∧
      γ ⟨0, unitInterval.zero_mem⟩ = p ∧ γ ⟨1, unitInterval.one_mem⟩ = q

def IsSimpleClosedCurve (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ γ : Circle → EuclideanSpace ℝ (Fin 2),
    Topology.IsEmbedding γ ∧ Set.range γ = S

def carrier {V E : Type*} [Finite V] [Finite E] {ends : E → Sym2 V}
    (D : PlaneDrawing V E ends) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range D.pos ∪ ⋃ e, D.edgeImage e

def faces {V E : Type*} [Finite V] [Finite E] {ends : E → Sym2 V}
    (D : PlaneDrawing V E ends) : Type _ :=
  ConnectedComponents ↥(carrier D)ᶜ

/-- **Crossing-free drawing of a finite multigraph in the plane.** Let `V` and `E` be the finite
types of vertices and edges of an undirected multigraph, with `ends : E → Sym2 V` assigning each
edge its unordered pair of endpoints. Loops are the edges with `ends e = Sym2.mk v v`, and
parallel edges are distinct edges with equal `ends`; both are allowed, and no condition below
restricts them. A plane drawing `D` places each vertex at a point `D.pos v` of
`EuclideanSpace ℝ (Fin 2)` and draws each edge as a set `D.edgeImage e` of the plane. This
specification holds exactly when:

- vertices go to distinct points (`Function.Injective D.pos`);
- every link `e` with `ends e = Sym2.mk a b` and `a ≠ b` is drawn as a simple arc joining the
  two vertex points, namely the range of a topological embedding of `unitInterval` sending `0`
  to `D.pos a` and `1` to `D.pos b` (`IsArcBetween`);
- every loop `e` with `ends e = Sym2.mk v v` is drawn as a simple closed curve through its
  endpoint, namely the range of a topological embedding of `Circle` with
  `D.pos v ∈ D.edgeImage e` (`IsSimpleClosedCurve`);
- an edge meets exactly its endpoints' vertices: `D.pos u ∈ D.edgeImage e` whenever
  `u ∈ ends e`, and only then;
- distinct edges meet only at endpoints they share: every point of
  `D.edgeImage e₁ ∩ D.edgeImage e₂` for `e₁ ≠ e₂` is `D.pos v` for a vertex `v` lying in both
  `ends e₁` and `ends e₂`;
- the faces of a drawing `D` are the connected components of the complement of the union of
  the drawn vertices and edges: `faces D` equals the `ConnectedComponents` of
  `(Set.range D.pos ∪ ⋃ e, D.edgeImage e)ᶜ`;
- every crossing-free drawing has an unbounded face: if the predicate holds of `D`, some
  connected component `F` of `(carrier D)ᶜ` has `¬Bornology.IsBounded` image in the plane.

Sources:
- S. Felsner, *Geometric Graphs and Arrangements*, Vieweg, 2004 (author's copy dated
  16 December 2003), §1.3, p. 3 for topological rather than straight-line drawings and the
  definition of a face; p. 4, the remark after Theorem 1.3 for loops and parallel edges
  (https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf).
- J. Morris, *Combinatorics*, version 2.1.5, September 2025, Definitions 15.1.1 and 15.1.5
  (pp. 163–164), and Theorem 15.2.1 (p. 168) for the inclusion of multigraphs with loops
  (https://deductivepress.ca/math3860/3860textbook.pdf). -/
public def_wanted crossingFreeDrawing (V E : Type*) [Finite V] [Finite E]
    (ends : E → Sym2 V) :
    { pred : PlaneDrawing V E ends → Prop //
      (∀ D, pred D ↔
        Function.Injective D.pos ∧
        (∀ (e : E) (a b : V), a ≠ b → ends e = Sym2.mk a b →
          IsArcBetween (D.edgeImage e) (D.pos a) (D.pos b)) ∧
        (∀ (e : E) (v : V), ends e = Sym2.mk v v →
          IsSimpleClosedCurve (D.edgeImage e) ∧ D.pos v ∈ D.edgeImage e) ∧
        (∀ (e : E) (u : V), u ∈ ends e → D.pos u ∈ D.edgeImage e) ∧
        (∀ (e : E) (u : V), D.pos u ∈ D.edgeImage e → u ∈ ends e) ∧
        ∀ (e₁ e₂ : E), e₁ ≠ e₂ → ∀ x ∈ D.edgeImage e₁ ∩ D.edgeImage e₂,
          ∃ v, v ∈ ends e₁ ∧ v ∈ ends e₂ ∧ x = D.pos v) ∧
      ∀ D, faces D = ConnectedComponents ↥(Set.range D.pos ∪ ⋃ e, D.edgeImage e)ᶜ ∧
        (pred D →
          ∃ F : ConnectedComponents ↥(carrier D)ᶜ,
            ¬Bornology.IsBounded
              (Subtype.val '' { x : ↥(carrier D)ᶜ | ConnectedComponents.mk x = F })) }

end MathlibExt.Geometry.CrossingFreeDrawingWanted
