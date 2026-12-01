/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Batteries.Util.ProofWanted

namespace MathlibExt.GraphTheory.HillConjectureForCompleteGraphCrossingNumbersWanted

/-- The plane in which a topological drawing is made. -/
abbrev Plane := ℝ × ℝ

/-- The closed parameter interval for an edge arc. -/
abbrev EdgeParameter := Set.Icc (0 : ℝ) 1

/-- The initial endpoint of the parameter interval. -/
def parameterZero : EdgeParameter := ⟨0, le_rfl, zero_le_one⟩

/-- The terminal endpoint of the parameter interval. -/
def parameterOne : EdgeParameter := ⟨1, zero_le_one, le_rfl⟩

/-- Being an interior parameter of an edge arc. -/
def IsInteriorParameter (t : EdgeParameter) : Prop :=
  0 < (t : ℝ) ∧ (t : ℝ) < 1

/-- An edge of `K_n`, represented once by putting its two distinct ends in increasing order. -/
abbrev CompleteEdge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- The lower endpoint in the canonical representation of an edge. -/
def CompleteEdge.lower {n : ℕ} (e : CompleteEdge n) : Fin n := e.1.1

/-- The upper endpoint in the canonical representation of an edge. -/
def CompleteEdge.upper {n : ℕ} (e : CompleteEdge n) : Fin n := e.1.2

/-- The unordered endpoint set represented by a canonical complete-graph edge. -/
def CompleteEdge.endpointSet {n : ℕ} (e : CompleteEdge n) : Finset (Fin n) :=
  {e.lower, e.upper}

/-- The two endpoints in a canonical edge are distinct. -/
theorem CompleteEdge.lower_ne_upper {n : ℕ} (e : CompleteEdge n) :
    e.lower ≠ e.upper :=
  ne_of_lt e.property

/-- The endpoint set of a complete-graph edge has exactly two vertices. -/
@[simp] theorem CompleteEdge.card_endpointSet {n : ℕ} (e : CompleteEdge n) :
    e.endpointSet.card = 2 :=
  Finset.card_pair e.lower_ne_upper

/-- A pair of distinct vertices determines its canonically ordered edge. -/
def CompleteEdge.ofDistinct {n : ℕ} (u v : Fin n) (huv : u ≠ v) : CompleteEdge n :=
  if h : u < v then
    ⟨(u, v), h⟩
  else
    ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) huv.symm⟩

/-- Canonical ordering loses neither endpoint of a pair of distinct vertices. -/
@[simp] theorem CompleteEdge.endpointSet_ofDistinct {n : ℕ} (u v : Fin n)
    (huv : u ≠ v) :
    (CompleteEdge.ofDistinct u v huv).endpointSet = {u, v} := by
  unfold CompleteEdge.ofDistinct CompleteEdge.endpointSet
  split
  · rfl
  · exact Finset.pair_comm v u

/-- Reading the endpoints of a canonical edge and rebuilding it recovers the edge. -/
@[simp] theorem CompleteEdge.ofDistinct_lower_upper {n : ℕ} (e : CompleteEdge n) :
    CompleteEdge.ofDistinct e.lower e.upper e.lower_ne_upper = e := by
  unfold CompleteEdge.ofDistinct
  simp [e.property, CompleteEdge.lower, CompleteEdge.upper]

/-- The unordered endpoint set uniquely determines the canonical edge. -/
theorem CompleteEdge.eq_of_endpointSet_eq {n : ℕ} {e f : CompleteEdge n}
    (h : e.endpointSet = f.endpointSet) : e = f := by
  have hl : e.lower = f.lower ∨ e.lower = f.upper := by
    have hm : e.lower ∈ f.endpointSet := by
      rw [← h]
      simp [CompleteEdge.endpointSet]
    simpa [CompleteEdge.endpointSet] using hm
  have hu : e.upper = f.lower ∨ e.upper = f.upper := by
    have hm : e.upper ∈ f.endpointSet := by
      rw [← h]
      simp [CompleteEdge.endpointSet]
    simpa [CompleteEdge.endpointSet] using hm
  rcases hl with hl | hl
  · rcases hu with hu | hu
    · exact False.elim (e.lower_ne_upper (hl.trans hu.symm))
    · apply Subtype.ext
      exact Prod.ext hl hu
  · rcases hu with hu | hu
    · have he : e.lower < e.upper := e.property
      rw [hl, hu] at he
      exact False.elim ((lt_asymm f.property) he)
    · exact False.elim (e.lower_ne_upper (hl.trans hu.symm))

/-- Incidence between a vertex and an edge of the complete graph. -/
def CompleteEdge.Incident {n : ℕ} (v : Fin n) (e : CompleteEdge n) : Prop :=
  v = e.lower ∨ v = e.upper

/-- Incidence is exactly membership in the represented unordered endpoint set. -/
@[simp] theorem CompleteEdge.incident_iff_mem_endpointSet {n : ℕ}
    (v : Fin n) (e : CompleteEdge n) :
    e.Incident v ↔ v ∈ e.endpointSet := by
  simp [CompleteEdge.Incident, CompleteEdge.endpointSet]

/-- Two edges are adjacent when they have a common endpoint. -/
def CompleteEdge.Adjacent {n : ℕ} (e f : CompleteEdge n) : Prop :=
  ∃ v : Fin n, e.Incident v ∧ f.Incident v

/-- A simple topological arc in the plane. -/
structure PlaneArc where
  /-- The continuous parametrization of the arc by `EdgeParameter`. -/
  path : C(EdgeParameter, Plane)
  path_injective : Function.Injective path

/-- The full trace of a plane arc. -/
def PlaneArc.trace (a : PlaneArc) : Set Plane := Set.range a.path

/-- The trace of a plane arc with its two endpoints removed parametrically. -/
def PlaneArc.interiorTrace (a : PlaneArc) : Set Plane :=
  {p | ∃ t : EdgeParameter, IsInteriorParameter t ∧ a.path t = p}

/-- A fixed open square used as the target of a local crossing chart. -/
def openSquare : Set Plane := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

/--
Two topological arcs cross transversely at `p` when `p` is interior to both arcs and,
in a neighborhood of `p`, a homeomorphism takes their complete local traces to the
horizontal and vertical diameters of an open square.
-/
def IsTransverseCrossingAt (a b : PlaneArc) (p : Plane) : Prop :=
  p ∈ a.interiorTrace ∧
  p ∈ b.interiorTrace ∧
  ∃ (U : Set Plane) (_hU : IsOpen U) (hpU : p ∈ U)
      (chart : U ≃ₜ openSquare),
    (chart ⟨p, hpU⟩ : Plane) = (0, 0) ∧
    (∀ q : U, (q.1 ∈ a.trace ↔ (chart q : Plane).2 = 0)) ∧
    (∀ q : U, (q.1 ∈ b.trace ↔ (chart q : Plane).1 = 0))

/-- The data and incidence rules of a topological drawing of the complete graph. -/
structure TopologicalDrawing (n : ℕ) where
  /-- The point at which each vertex is drawn. -/
  vertexPoint : Fin n → Plane
  vertexPoint_injective : Function.Injective vertexPoint
  /-- The arc along which each edge is drawn. -/
  edgeArc : CompleteEdge n → PlaneArc
  edge_starts_at_lower : ∀ e, (edgeArc e).path parameterZero = vertexPoint e.lower
  edge_ends_at_upper : ∀ e, (edgeArc e).path parameterOne = vertexPoint e.upper
  edge_meets_vertex_only_at_ends :
    ∀ e t v, (edgeArc e).path t = vertexPoint v →
      (t = parameterZero ∧ v = e.lower) ∨ (t = parameterOne ∧ v = e.upper)

/-- A point at which two drawn edges have a transverse crossing. -/
def TopologicalDrawing.CrossesAt {n : ℕ} (D : TopologicalDrawing n)
    (e f : CompleteEdge n) (p : Plane) : Prop :=
  IsTransverseCrossingAt (D.edgeArc e) (D.edgeArc f) p

/-- Two drawn edges cross when they have a transverse crossing point. -/
def TopologicalDrawing.Crosses {n : ℕ} (D : TopologicalDrawing n)
    (e f : CompleteEdge n) : Prop :=
  ∃ p : Plane, D.CrossesAt e f p

/-- A common graph endpoint, drawn at its prescribed vertex point. -/
def TopologicalDrawing.IsCommonEndpoint {n : ℕ} (D : TopologicalDrawing n)
    (e f : CompleteEdge n) (p : Plane) : Prop :=
  ∃ v : Fin n, e.Incident v ∧ f.Incident v ∧ p = D.vertexPoint v

/--
A good topological drawing: all non-endpoint intersections are transverse, adjacent
edges do not cross, two edges cross at most once, and no three edge interiors meet.
-/
structure GoodDrawing (n : ℕ) extends TopologicalDrawing n where
  intersection_is_endpoint_or_crossing :
    ∀ e f, e ≠ f → ∀ p,
      p ∈ (edgeArc e).trace → p ∈ (edgeArc f).trace →
      toTopologicalDrawing.IsCommonEndpoint e f p ∨
        toTopologicalDrawing.CrossesAt e f p
  adjacent_edges_do_not_cross :
    ∀ e f, e.Adjacent f → ¬toTopologicalDrawing.Crosses e f
  edge_pair_crosses_at_most_once :
    ∀ e f, e ≠ f → ∀ p q,
      toTopologicalDrawing.CrossesAt e f p →
      toTopologicalDrawing.CrossesAt e f q → p = q
  no_three_edge_interiors_meet :
    ∀ e f g, e ≠ f → e ≠ g → f ≠ g → ∀ p,
      p ∈ (edgeArc e).interiorTrace →
      p ∈ (edgeArc f).interiorTrace →
      p ∉ (edgeArc g).interiorTrace

/-- The unordered two-element subsets of the edge set of `K_n`. -/
def edgePairs (n : ℕ) : Finset (Finset (CompleteEdge n)) :=
  Finset.powersetCard 2 Finset.univ

/-- The number of transverse edge-pair crossings in a good drawing. -/
noncomputable def crossingCount {n : ℕ} (D : GoodDrawing n) : ℕ := by
  classical
  exact ((edgePairs n).filter fun s =>
    ∃ e ∈ s, ∃ f ∈ s,
      e ≠ f ∧ D.toTopologicalDrawing.Crosses e f).card

/-- The four-floor Guy--Harary--Hill expression from the question. -/
def hillExpression (n : ℕ) : ℚ :=
  (1 / 4 : ℚ) *
    (⌊(n : ℚ) / 2⌋ : ℚ) *
    (⌊((n : ℚ) - 1) / 2⌋ : ℚ) *
    (⌊((n : ℚ) - 2) / 2⌋ : ℚ) *
    (⌊((n : ℚ) - 3) / 2⌋ : ℚ)

/-- Every good topological drawing of `K_n` has at least the conjectured number of crossings. -/
def statement : Prop :=
  ∀ (n : ℕ) (D : GoodDrawing n),
      hillExpression n ≤ (crossingCount D : ℚ)

/--
Resolved true: Proved: the Harary-Hill lower bound holds for every good drawing of K_n (OpenAI
proof, 2026), confirmed by independent expositions of Balko (arXiv:2610.34444) and Salazar
(arXiv:2611.03515). This records only the registered targets as externally resolved. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. Source: M. Balko, Proof of the Harary-Hill conjecture:
an exposition, arXiv:2610.34444 (v2), https://arxiv.org/abs/2610.34444; G. Salazar, The proof of
the Harary-Hill conjecture: a detailed exposition and an extension to rotation systems,
arXiv:2611.03515, https://arxiv.org/abs/2611.03515. Moved from
`OpenConjectures/GraphTheory/HillConjectureForCompleteGraphCrossingNumbers`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.GraphTheory.HillConjectureForCompleteGraphCrossingNumbersWanted
