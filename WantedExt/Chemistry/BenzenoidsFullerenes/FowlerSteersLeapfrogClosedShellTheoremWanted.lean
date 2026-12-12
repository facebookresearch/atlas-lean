/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Fowler–Manolopoulos leapfrog closed-shell theorem for fullerenes

The leapfrog of a fullerene with `n` vertices is a fullerene with `3 n` vertices having a Kekulé
structure in which the `n` hexagons coming from the original vertices all alternate, and its
Hückel spectrum splits evenly: at most half its eigenvalues are positive and at most half
negative.

The leapfrog `L(P)` of a cubic polyhedron `P` has as vertices the incident pairs `(φ, e)` of a
face `φ` and an edge `e ⊆ ∂φ`; `(φ, e) ∼ (φ, e')` for consecutive (distinct, vertex-sharing)
edges of `∂φ`, and `(φ, e) ∼ (φ', e)` for the two faces `φ ≠ φ'` containing `e`. With the
adjacency (Hückel, `α = 0`, `β = 1`) eigenvalues `λ₁ ≥ ⋯ ≥ λ_N`, `N = 3 n`, the closed-shell
inequality `λ_{N/2} ≥ 0 ≥ λ_{N/2+1}` says exactly that at most `N/2` eigenvalues (with
multiplicity) are negative and at most `N/2` are positive; it is stated in that form.

Sources: P. W. Fowler and J. I. Steer, *The leapfrog principle: a rule for electron counts of
carbon clusters*, Journal of the Chemical Society, Chemical Communications (1987), 1403,
https://doi.org/10.1039/c39870001403; D. E. Manolopoulos, D. R. Woodall and P. W. Fowler,
*Electronic stability of fullerenes: eigenvalue theorems for leapfrog carbon clusters*, Journal
of the Chemical Society, Faraday Transactions 88 (1992), 2427,
https://doi.org/10.1039/ft9928802427.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

variable {V : Type*}

/-- The vertices of the leapfrog: incident pairs `(φ, e)` of a face `φ` and an edge `e` on its
boundary. -/
abbrev LeapfrogVertex (P : CubicPolyhedron V) : Type _ :=
  {x : Finset V × Sym2 V // x.1 ∈ P.faces ∧ x.2 ∈ P.graph.edgeSet ∧ ∀ v ∈ x.2, v ∈ x.1}

/-- The leapfrog graph `L(P)`: `(φ, e) ∼ (φ, e')` for distinct edges `e`, `e'` of `∂φ` sharing a
vertex (consecutive edges of the facial cycle), and `(φ, e) ∼ (φ', e)` for `φ ≠ φ'`.
Equivalently, `L(P)` is the truncation of the dual triangulation.

Source: D. E. Manolopoulos, D. R. Woodall and P. W. Fowler, Journal of the Chemical Society,
Faraday Transactions 88 (1992), 2427, https://doi.org/10.1039/ft9928802427. -/
def leapfrogGraph (P : CubicPolyhedron V) : SimpleGraph (LeapfrogVertex P) :=
  SimpleGraph.fromRel fun a b =>
    (a.1.1 = b.1.1 ∧ a.1.2 ≠ b.1.2 ∧ ∃ v : V, v ∈ a.1.2 ∧ v ∈ b.1.2) ∨
      (a.1.2 = b.1.2 ∧ a.1.1 ≠ b.1.1)

/-- A face `f` of `P` is `M`-alternating for a perfect matching `M` when every vertex of `f` is
matched to a vertex of `f`. -/
def IsAlternatingFace (P : CubicPolyhedron V) (M : P.graph.Subgraph) (f : Finset V) : Prop :=
  f ∈ P.faces ∧ ∀ v ∈ f, ∃ w ∈ f, M.Adj v w

/-- The Fries number of a cubic polyhedron: the largest number of faces alternating for a
single perfect matching. -/
noncomputable def friesNumber (P : CubicPolyhedron V) : ℕ :=
  sSup {k | ∃ M : P.graph.Subgraph, M.IsPerfectMatching ∧
    Set.ncard {f : Finset V | IsAlternatingFace P M f} = k}

/-- Leapfrog, part 1: the leapfrog of a fullerene with `n` vertices is a fullerene with `3 n`
vertices; its pentagons correspond to the pentagons of `F`, and its hexagons to the hexagons of
`F` together with one hexagon for each vertex of `F`. This is the face-count form of the
correspondence: it records the numbers of pentagonal and hexagonal faces of `L(F)`, not an
explicit bijection between faces.

Source: D. E. Manolopoulos, D. R. Woodall and P. W. Fowler, Journal of the Chemical Society,
Faraday Transactions 88 (1992), 2427, https://doi.org/10.1039/ft9928802427. -/
public theorem_wanted leapfrog_isFullerene {V : Type*} (F : FullereneGraph V) :
    ∃ L : FullereneGraph (LeapfrogVertex F.toCubicPolyhedron),
      L.graph = leapfrogGraph F.toCubicPolyhedron ∧
      Nat.card (LeapfrogVertex F.toCubicPolyhedron) = 3 * Nat.card V ∧
      L.pentagonCount = F.pentagonCount ∧
      L.hexagonCount = F.hexagonCount + Nat.card V

/-- Leapfrog, part 2: the edges `(φ, e)(φ', e)` form a perfect matching of `L(F)` for which the
hexagon around each vertex `v` of `F` (the pairs `(φ, e)` with `v ∈ e`) is alternating and no
face coming from a face of `F` contains a matching edge; the Fries number of `L(F)` is `n = N/3`,
and no fullerene with `N` vertices has Fries number above `N/3`.

Source: P. W. Fowler and J. I. Steer, Journal of the Chemical Society, Chemical Communications
(1987), 1403, https://doi.org/10.1039/c39870001403. -/
public theorem_wanted leapfrog_kekule_fries {V : Type*} (F : FullereneGraph V)
    (L : FullereneGraph (LeapfrogVertex F.toCubicPolyhedron))
    (hL : L.graph = leapfrogGraph F.toCubicPolyhedron) :
    (∃ M : (leapfrogGraph F.toCubicPolyhedron).Subgraph, M.IsPerfectMatching ∧
      (∀ a b, M.Adj a b ↔ (leapfrogGraph F.toCubicPolyhedron).Adj a b ∧ a.1.2 = b.1.2) ∧
      (∀ v : V, ∀ a : LeapfrogVertex F.toCubicPolyhedron, v ∈ a.1.2 →
        ∃ b, v ∈ b.1.2 ∧ M.Adj a b) ∧
      ∀ a b, M.Adj a b → a.1.1 ≠ b.1.1) ∧
    friesNumber L.toCubicPolyhedron = Nat.card V ∧
    ∀ (W : Type) (G : FullereneGraph W), friesNumber G.toCubicPolyhedron ≤ Nat.card W / 3

/-- Leapfrog closed shell, for the leapfrog of every cubic polyhedron (in particular of every
fullerene): with `N` the number of vertices of `L(P)`, at most `N/2` adjacency eigenvalues are
positive and at most `N/2` are negative, that is `λ_{N/2} ≥ 0 ≥ λ_{N/2+1}`. Strictness for all
leapfrog fullerenes is not asserted.

Source: D. E. Manolopoulos, D. R. Woodall and P. W. Fowler, Journal of the Chemical Society,
Faraday Transactions 88 (1992), 2427, https://doi.org/10.1039/ft9928802427. -/
public theorem_wanted leapfrog_closedShell {V : Type*} (P : CubicPolyhedron V)
    [Fintype (LeapfrogVertex P)] [DecidableEq (LeapfrogVertex P)]
    [DecidableRel (leapfrogGraph P).Adj] :
    Nat.card {i : (LeapfrogVertex P) //
        0 < ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i} ≤
      Nat.card (LeapfrogVertex P) / 2 ∧
    Nat.card {i : (LeapfrogVertex P) //
        ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i < 0} ≤
      Nat.card (LeapfrogVertex P) / 2

/-- Sharpness for cubic polyhedra: the leapfrog of the tetrahedron (the cubic polyhedron with
four vertices), the truncated tetrahedron with `N = 12`, has fewer than `6` positive
eigenvalues and has `0` as an eigenvalue, so `λ₆ = 0`.

Source: D. E. Manolopoulos, D. R. Woodall and P. W. Fowler, Journal of the Chemical Society,
Faraday Transactions 88 (1992), 2427, https://doi.org/10.1039/ft9928802427. -/
public theorem_wanted leapfrog_tetrahedron {V : Type*} (P : CubicPolyhedron V)
    (hP : Nat.card V = 4) [Fintype (LeapfrogVertex P)] [DecidableEq (LeapfrogVertex P)]
    [DecidableRel (leapfrogGraph P).Adj] :
    Nat.card {i : (LeapfrogVertex P) //
      0 < ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i} < 6 ∧
    ∃ i : LeapfrogVertex P, ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i = 0

/-- Buckminsterfullerene: the leapfrog of the dodecahedron (the fullerene with `20` vertices) is
`C₆₀`, with exactly `30` positive and `30` negative eigenvalues, so `λ₃₀ > 0 > λ₃₁`.

Source: D. E. Manolopoulos, D. R. Woodall and P. W. Fowler, Journal of the Chemical Society,
Faraday Transactions 88 (1992), 2427, https://doi.org/10.1039/ft9928802427. -/
public theorem_wanted leapfrog_dodecahedron {V : Type*} (F : FullereneGraph V)
    (hF : Nat.card V = 20) [Fintype (LeapfrogVertex F.toCubicPolyhedron)]
    [DecidableEq (LeapfrogVertex F.toCubicPolyhedron)]
    [DecidableRel (leapfrogGraph F.toCubicPolyhedron).Adj] :
    Nat.card {i : (LeapfrogVertex F.toCubicPolyhedron) //
        0 < ((leapfrogGraph F.toCubicPolyhedron).isHermitian_adjMatrix ℝ).eigenvalues i} = 30 ∧
      Nat.card {i : (LeapfrogVertex F.toCubicPolyhedron) //
        ((leapfrogGraph F.toCubicPolyhedron).isHermitian_adjMatrix ℝ).eigenvalues i < 0} = 30

end WantedExt.Chemistry.BenzenoidsFullerenes
