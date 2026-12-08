/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import MathlibExt.Combinatorics.HoneycombLattice
public import MathlibExt.Probability.Configuration.ConfigSpace
public import MathlibExt.Probability.Configuration.ProductMeasure
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant

namespace MathlibExt.Probability.CriticalSitePercolationExplorationWanted

/-- Integer coordinates for the sites, which also index the dual hexagonal faces. -/
abbrev Site := ℤ × ℤ

/-- The embedding of the triangular lattice at mesh `δ`: `δ (m + exp(iπ/3) n)`. -/
noncomputable def sitePoint (δ : ℝ) (s : Site) : ℂ :=
  (δ : ℂ) * ((s.1 : ℂ) + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
    (s.2 : ℂ))

/-- The three sites incident to the honeycomb vertex `v = (x, y, side)`, the corners of the
lattice triangle around it: `(x + 1, y + 1)`, `(x + 1, y)` and `(x, y + 1)` when `side` is true,
and `(x, y)`, `(x + 1, y)` and `(x, y + 1)` when it is false. -/
def incidentSites (v : HoneycombVertex) : Finset Site :=
  if v.side then {(v.x + 1, v.y + 1), (v.x + 1, v.y), (v.x, v.y + 1)}
  else {(v.x, v.y), (v.x + 1, v.y), (v.x, v.y + 1)}

/-- A honeycomb vertex is the center of its incident equilateral triangle. -/
noncomputable def vertexPoint (δ : ℝ) (v : HoneycombVertex) : ℂ :=
  (∑ s ∈ incidentSites v, sitePoint δ s) / 3

/-- The closed hexagonal Voronoi face dual to a triangular-lattice site. -/
def hexagon (δ : ℝ) (s : Site) : Set ℂ :=
  {z | ∀ t : Site, dist z (sitePoint δ s) ≤ dist z (sitePoint δ t)}

/-- The geometric union of a finite collection of dual hexagons. -/
def region (δ : ℝ) (F : Finset Site) : Set ℂ :=
  {z | ∃ s ∈ F, z ∈ hexagon δ s}

/-- The cross product `(v - u).re * (z - u).im - (v - u).im * (z - u).re`, twice the signed
area of the triangle `u v z`: a positive value places `z` to the left of the directed segment
`u v`. -/
noncomputable def signedArea (u v z : ℂ) : ℝ :=
  (v - u).re * (z - u).im - (v - u).im * (z - u).re

/-- The incident hexagons on the left and right of a directed honeycomb edge. -/
def EdgeSides (δ : ℝ) (u v : HoneycombVertex) (l r : Site) : Prop :=
  (∃ d : Fin 3, step u d = v) ∧
  l ∈ incidentSites u ∩ incidentSites v ∧ r ∈ incidentSites u ∩ incidentSites v ∧
  0 < signedArea (vertexPoint δ u) (vertexPoint δ v) (sitePoint δ l) ∧
  signedArea (vertexPoint δ u) (vertexPoint δ v) (sitePoint δ r) < 0

/-- A finite nonempty simply connected hexagonal domain with its entire simple boundary
listed counterclockwise. The domain is on the left of each boundary edge. -/
def ValidDomain (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) : Prop :=
  F.Nonempty ∧ IsSimplyConnected (region δ F) ∧ Function.Injective c ∧
  (∀ i, ∃ l r, EdgeSides δ (c i) (c (i + 1)) l r ∧ l ∈ F ∧ r ∉ F) ∧
  (∀ u v l r, EdgeSides δ u v l r → l ∈ F → r ∉ F →
    ∃ i, c i = u ∧ c (i + 1) = v)

/-- An admissible marked boundary tip is incident to exactly one interior hexagon. -/
def AdmissibleMark (F : Finset Site) (v : HoneycombVertex) : Prop :=
  (incidentSites v ∩ F).card = 1

/-- Two triangular-lattice sites are neighbors when their hexagons share a honeycomb edge. -/
def FaceAdjacent (s t : Site) : Prop :=
  s ≠ t ∧ ∃ u v : HoneycombVertex, (∃ d : Fin 3, step u d = v) ∧
    s ∈ incidentSites u ∩ incidentSites v ∧ t ∈ incidentSites u ∩ incidentSites v

/-- The face `s` touches the half-open boundary arc of edges with indices in `[lo, hi)`: `s` is
the hexagon on the left of some directed edge `c i → c (i + 1)` with `lo ≤ i < hi`. -/
def TouchesArc (δ : ℝ) (n : ℕ) (c : Fin (n + 3) → HoneycombVertex)
    (lo hi : ℕ) (s : Site) : Prop :=
  ∃ i : Fin (n + 3), lo ≤ i.val ∧ i.val < hi ∧
    ∃ r, EdgeSides δ (c i) (c (i + 1)) s r

/-- A monochromatic site crossing between two boundary arcs, entirely within the domain. -/
def Crossing (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) (lo₁ hi₁ lo₂ hi₂ : ℕ)
    (color : Bool) (ω : StatMech.ConfigSpace Site) : Prop :=
  ∃ p : List Site, p.Nodup ∧ p.IsChain FaceAdjacent ∧
    (∀ s ∈ p, s ∈ F ∧ ω s = color) ∧
    (∃ s, p.head? = some s ∧ TouchesArc δ n c lo₁ hi₁ s) ∧
    (∃ t, p.getLast? = some t ∧ TouchesArc δ n c lo₂ hi₂ t)

/-- Exposed edges along the black boundary arc, from `c 0` to `c k`. -/
def BlackBoundaryEdge (n : ℕ) (c : Fin (n + 3) → HoneycombVertex)
    (k : Fin (n + 3)) (u v : HoneycombVertex) : Prop :=
  ∃ i : Fin (n + 3), i.val < k.val ∧
    ((c i = u ∧ c (i + 1) = v) ∨ (c i = v ∧ c (i + 1) = u))

/-- Interior face colors are sampled; exterior sides of exposed boundary edges are prescribed
black on the first arc and white on the complementary arc (Dobrushin boundary conditions). -/
def BlackSide (F : Finset Site) (n : ℕ) (c : Fin (n + 3) → HoneycombVertex)
    (k : Fin (n + 3)) (ω : StatMech.ConfigSpace Site) (u v : HoneycombVertex)
    (s : Site) : Prop :=
  (s ∈ F ∧ ω s = true) ∨ (s ∉ F ∧ BlackBoundaryEdge n c k u v)

/-- An edge in the domain or its boundary, with black on the right and white on the left. -/
def SeparatingEdge (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) (k : Fin (n + 3))
    (ω : StatMech.ConfigSpace Site) (u v : HoneycombVertex) : Prop :=
  ∃ l r, EdgeSides δ u v l r ∧ (l ∈ F ∨ r ∈ F) ∧
    ¬ BlackSide F n c k ω u v l ∧ BlackSide F n c k ω u v r

/-- A list `γ` of honeycomb vertices is an exploration path when it starts at `c 0`, ends at
`c k`, visits no vertex twice, each step is a `SeparatingEdge` (an edge of the domain or its
boundary with black on its right and white on its left), and every vertex lies in the domain. -/
def IsExploration (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) (k : Fin (n + 3))
    (ω : StatMech.ConfigSpace Site) (γ : List HoneycombVertex) : Prop :=
  γ.head? = some (c 0) ∧ γ.getLast? = some (c k) ∧ γ.Nodup ∧
  γ.IsChain (SeparatingEdge δ F n c k ω) ∧
  ∀ v ∈ γ, vertexPoint δ v ∈ region δ F

/-- Critical site percolation: the product measure `StatMech.bernoulliProductMeasure (1 / 2)` on
colorings `Site → Bool`, with one Bernoulli(1/2) factor per site (mass `1/2` on `true`);
`true` is black and `false` is white. -/
noncomputable def criticalLaw : Measure (StatMech.ConfigSpace Site) :=
  StatMech.bernoulliProductMeasure (1 / 2) (by norm_num)

/-- Exchange black and white at every site, equivalently at every dual hexagonal face. -/
def swapColors (ω : StatMech.ConfigSpace Site) : StatMech.ConfigSpace Site :=
  fun s => !(ω s)

/-- Critical triangular-lattice site percolation and its exploration interface.
The sites embedded by `sitePoint 1` are `ℤ + exp(iπ/3)ℤ`; their dual faces are `hexagon`.
Under `criticalLaw`, site (equivalently face) colors are independent, with each color having
probability `1/2`. The law is invariant under exchanging the colors. In a hexagonal Jordan
domain, a black crossing between opposite arcs is complementary to a white crossing between
the other two arcs. For every coloring and two distinct admissible boundary tips, Dobrushin
boundary conditions determine a unique simple path from the first mark to the second,
keeping black faces on the right and white faces on the left.

The standard discrete-domain conditions are explicit: positive mesh, finitely many nonempty
faces, simple connectivity, an entire simple counterclockwise boundary cycle, distinct marked
tips incident to one interior face, and prescribed exterior colors along the two arcs. The tip
condition supplies the discrete endpoint admissibility omitted by the terse formulation.
Prescribing exterior sides edge by edge covers boundary contacts without requiring one exterior
face to have conflicting colors.
Four cyclically ordered distinct admissible tips specify the complementary crossing arcs;
this excludes an arc junction lying between two differently colored interior faces.

Source: S. Smirnov, *Critical percolation in the plane: conformal invariance, Cardy's formula,
scaling limits*, C. R. Acad. Sci. Paris Sér. I Math. 333 (2001), 239–244,
https://doi.org/10.1016/S0764-4442(01)01991-7.

Source: W. Werner, *Lectures on two-dimensional critical percolation*, IAS/Park City Math. Ser. 16,
AMS (2009), §1.2, https://doi.org/10.1090/pcms/016. -/
public theorem_wanted criticalSitePercolation_exploration :
    iIndepFun (fun s ω => ω s) criticalLaw ∧
    (∀ (s : Site) (b : Bool), criticalLaw {ω | ω s = b} = (1 / 2 : ℝ≥0∞)) ∧
    Measure.map swapColors criticalLaw = criticalLaw ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (F : Finset Site) (n : ℕ)
      (c : Fin (n + 3) → HoneycombVertex), ValidDomain δ F n c →
      (∀ i j k : Fin (n + 3), 0 < i.val → i.val < j.val → j.val < k.val →
        AdmissibleMark F (c 0) → AdmissibleMark F (c i) →
        AdmissibleMark F (c j) → AdmissibleMark F (c k) →
        ∀ ω : StatMech.ConfigSpace Site,
          Crossing δ F n c 0 i.val j.val k.val true ω ↔
          ¬ Crossing δ F n c i.val j.val k.val (n + 3) false ω) ∧
      (∀ k : Fin (n + 3), k ≠ 0 → AdmissibleMark F (c 0) →
        AdmissibleMark F (c k) → ∀ ω : StatMech.ConfigSpace Site,
        ∃! γ : List HoneycombVertex, IsExploration δ F n c k ω γ))

end MathlibExt.Probability.CriticalSitePercolationExplorationWanted
