/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Orientation
public import MathlibExt.Geometry.SegmentVisibilityShared
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs

@[expose] public section

namespace MathlibExt.Geometry.HingedFigureWanted

open MathlibExt.Geometry.SegmentVisibilityShared

structure HingedFigureData where
  numPieces : ℕ
  numHinges : ℕ
  numVerts : Fin numPieces → ℕ
  verts : (p : Fin numPieces) → Fin (numVerts p) → ℝ × ℝ
  region : Fin numPieces → Set (ℝ × ℝ)
  orient : Fin numPieces → Orientation ℝ (ℝ × ℝ) (Fin 2)
  hingeSize : Fin numHinges → ℕ
  hingeMemb : (h : Fin numHinges) → Fin (hingeSize h) → (p : Fin numPieces) × Fin (numVerts p)

def incidenceGraph (D : HingedFigureData) :
    SimpleGraph (Fin D.numPieces ⊕ Fin D.numHinges) where
  Adj := fun x y =>
    (∃ p h, x = .inl p ∧ y = .inr h ∧ ∃ i, (D.hingeMemb h i).1 = p) ∨
      ∃ p h, x = .inr h ∧ y = .inl p ∧ ∃ i, (D.hingeMemb h i).1 = p
  symm := by
    refine ⟨?_⟩
    rintro x y (⟨p, h, rfl, rfl, i, hi⟩ | ⟨p, h, rfl, rfl, i, hi⟩)
    · exact Or.inr ⟨p, h, rfl, rfl, i, hi⟩
    · exact Or.inl ⟨p, h, rfl, rfl, i, hi⟩
  loopless := by
    refine ⟨?_⟩
    rintro x (⟨p, h, rfl, hx, -, -⟩ | ⟨p, h, hx, rfl, -, -⟩) <;> simp at hx

def IsChainLike (D : HingedFigureData) : Prop :=
  ∃ n, Nonempty (incidenceGraph D ≃g SimpleGraph.pathGraph n)

/-- **Hinged figure.** A hinged figure has finitely many pieces (`numPieces`), each a simple
oriented polygonal region, and finitely many hinges (`numHinges`). Each piece `p` is given by
its vertices `verts p : Fin (numVerts p) → ℝ × ℝ`, which form a simple polygon
(`IsSimplePolygon`), its closed region `region p` (`IsRegion`), and an orientation `orient p`.
Each hinge `h` specifies a nonempty cyclic list of vertices `hingeMemb h`, read cyclically as
the order in which the incident pieces meet counterclockwise; the list records only
piece-vertex pairs, carrying no coordinates, so it does not locate the pieces in the plane.
At most one vertex of the list comes from each piece (the piece projection of `hingeMemb h`
is injective), and no vertex belongs to two hinges (the ranges of `hingeMemb` are pairwise
disjoint). Identifying the vertices in each list gives a connected space, in combinatorial
form: the incidence graph `incidenceGraph` — one vertex per piece and per hinge, with an edge
joining a piece to a hinge exactly when one of its vertices belongs to that hinge — is
connected. No acyclicity is required; the graph need not be a tree. A figure whose incidence
graph is a path is chain-like (`IsChainLike`).

For figure data `D`, the requested value consists of a proposition and a proof that it holds
exactly when `D` satisfies all of the above conditions.

Source: T. G. Abbott, Z. Abel, D. Charlton, E. D. Demaine, M. L. Demaine and S. D. Kominers,
*Hinged Dissections Exist*, Discrete Comput. Geom. **47** (2012), §2.1, "Hinged Figures"
(https://erikdemaine.org/papers/HingedDissections_DCG/). -/
def_wanted HingedFigure (D : HingedFigureData) : { isFigure : Prop //
    isFigure ↔
      (∀ p, IsSimplePolygon (D.verts p)) ∧
        (∀ p, IsRegion (D.verts p) (D.region p)) ∧
        (∀ h, 0 < D.hingeSize h) ∧
        (∀ h, Function.Injective fun i => (D.hingeMemb h i).1) ∧
        (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (Set.range (D.hingeMemb h₁)) (Set.range (D.hingeMemb h₂))) ∧
        (incidenceGraph D).Connected }

end MathlibExt.Geometry.HingedFigureWanted
