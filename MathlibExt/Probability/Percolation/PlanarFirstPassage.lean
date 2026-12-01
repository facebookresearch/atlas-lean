/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Mathematical model adapted from the OpenAI math project, revision
3344da59991ed94f9ba711217b29c1d760badfa6, `lean/ComparatorChallenges/PlanarFirstPassage.lean`
and `lean/ComparatorChallenges/GammaPassage.lean` (Apache-2.0).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
The two source files name no copyright holder.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Planar first-passage time and time constants

Assign weights to the unoriented nearest-neighbour edges of the square lattice. When the
weights are nonnegative, the passage time is the infimum of the total weights of finite
walks, including the empty walk between a site and itself. A time constant is a norm
obtained by almost-sure rescaling in each fixed real direction. The unit sublevel set of
that norm is the limit shape. No convergence or regularity theorem is asserted.

## References

* [Exponential model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFirstPassage.lean#L18-L68).
* [Gamma model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.lean#L17-L81).
-/

public section

open Filter MeasureTheory
open scoped Topology Sym2

namespace ProbabilityTheory.PlanarFirstPassage

/-- Vertices of the square lattice, indexed by their two integer coordinates. -/
abbrev Vertex := StatMech.Lattice.Site 2

/-- Unoriented nearest-neighbour edges of the square lattice. -/
abbrev Edge := (StatMech.Lattice.hypercubicLattice 2).edgeSet

/-- Finite nearest-neighbour walks between two sites of the square lattice. -/
abbrev Walk (x y : Vertex) := (StatMech.Lattice.hypercubicLattice 2).Walk x y

/-- The Euclidean plane used for real directions. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {x y z : Vertex}

private noncomputable def edgeCost (τ : Edge → ℝ) (e : Sym2 Vertex) : ℝ := by
  classical
  exact if h : e ∈ (StatMech.Lattice.hypercubicLattice 2).edgeSet then τ ⟨e, h⟩ else 0

/-- Total cost of a walk, counting each traversal of a repeated edge. -/
noncomputable def walkCost (τ : Edge → ℝ) (p : Walk x y) : ℝ :=
  (p.edges.map (edgeCost τ)).sum

/-- The empty walk has cost zero. -/
@[simp] theorem walkCost_nil (τ : Edge → ℝ) (x : Vertex) :
    walkCost τ (SimpleGraph.Walk.nil : Walk x x) = 0 := by
  rw [walkCost, SimpleGraph.Walk.edges_nil, List.map_nil, List.sum_nil]

/-- The cost of a walk beginning with an edge is its weight plus the remaining cost. -/
theorem walkCost_cons (τ : Edge → ℝ) (h : (StatMech.Lattice.hypercubicLattice 2).Adj x y)
    (p : Walk y z) :
    walkCost τ (.cons h p) =
      τ ⟨s(x, y), (SimpleGraph.mem_edgeSet (G := StatMech.Lattice.hypercubicLattice 2)).2 h⟩ +
        walkCost τ p := by
  classical
  rw [walkCost, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, walkCost, edgeCost,
    dite_eq_left ((SimpleGraph.mem_edgeSet (G := StatMech.Lattice.hypercubicLattice 2)).2 h)]

/-- Concatenating walks adds their costs. -/
theorem walkCost_append (τ : Edge → ℝ) (p : Walk x y) (q : Walk y z) :
    walkCost τ (p.append q) = walkCost τ p + walkCost τ q := by
  simp [walkCost, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

/-- Reversing a walk preserves its cost, since weights live on unoriented edges. -/
theorem walkCost_reverse (τ : Edge → ℝ) (p : Walk x y) :
    walkCost τ p.reverse = walkCost τ p := by
  simp [walkCost, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- Nonnegative edge weights give nonnegative walk costs. -/
theorem walkCost_nonneg (τ : Edge → ℝ) (hτ : ∀ e, 0 ≤ τ e) (p : Walk x y) :
    0 ≤ walkCost τ p := by
  induction p with
  | nil => simp
  | cons h q ih => rw [walkCost_cons]; exact add_nonneg (hτ _) ih

/-- The conditionally complete infimum (`sInf`) of finite-walk costs between two lattice
sites. The cost set is nonempty and, for nonnegative weights, bounded below. For a cost
set unbounded below the real-valued `sInf` is zero. -/
noncomputable def passageTime (τ : Edge → ℝ) (x y : Vertex) : ℝ :=
  sInf (Set.range fun p : Walk x y => walkCost τ p)

private theorem costs_nonempty (τ : Edge → ℝ) (x y : Vertex) :
    (Set.range fun p : Walk x y => walkCost τ p).Nonempty := by
  obtain ⟨p⟩ := StatMech.Lattice.hypercubicLattice_two_reachable x y
  exact ⟨walkCost τ p, p, rfl⟩

private theorem costs_bddBelow (τ : Edge → ℝ) (hτ : ∀ e, 0 ≤ τ e) (x y : Vertex) :
    BddBelow (Set.range fun p : Walk x y => walkCost τ p) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact walkCost_nonneg τ hτ p⟩

/-- For nonnegative weights, passage time is no greater than the cost of any particular
walk. -/
theorem passageTime_le_walkCost (τ : Edge → ℝ) (hτ : ∀ e, 0 ≤ τ e) (p : Walk x y) :
    passageTime τ x y ≤ walkCost τ p := by
  rw [passageTime]
  exact csInf_le (costs_bddBelow τ hτ x y) ⟨p, rfl⟩

/-- A lower bound on the cost of every walk from `x` to `y` bounds their passage time. -/
theorem le_passageTime (τ : Edge → ℝ) (x y : Vertex) {a : ℝ}
    (h : ∀ p : Walk x y, a ≤ walkCost τ p) : a ≤ passageTime τ x y := by
  rw [passageTime]
  refine le_csInf (costs_nonempty τ x y) ?_
  rintro _ ⟨p, rfl⟩
  exact h p

/-- Passage time is nonnegative for nonnegative weights. -/
theorem passageTime_nonneg (τ : Edge → ℝ) (hτ : ∀ e, 0 ≤ τ e) (x y : Vertex) :
    0 ≤ passageTime τ x y :=
  le_passageTime τ x y (walkCost_nonneg τ hτ)

/-- The empty walk witnesses zero passage time on the diagonal for nonnegative weights. -/
@[simp] theorem passageTime_self (τ : Edge → ℝ) (hτ : ∀ e, 0 ≤ τ e) (x : Vertex) :
    passageTime τ x x = 0 := by
  refine le_antisymm ?_ (passageTime_nonneg τ hτ x x)
  simpa using passageTime_le_walkCost τ hτ (SimpleGraph.Walk.nil : Walk x x)

/-- Passage time is symmetric because each walk has a reverse of the same cost. -/
theorem passageTime_comm (τ : Edge → ℝ) (x y : Vertex) :
    passageTime τ x y = passageTime τ y x := by
  rw [passageTime, passageTime]
  congr 1
  ext a
  constructor <;> rintro ⟨p, rfl⟩ <;> exact ⟨p.reverse, walkCost_reverse τ p⟩

/-- Passage times for nonnegative weights satisfy the triangle inequality. -/
theorem passageTime_triangle (τ : Edge → ℝ) (hτ : ∀ e, 0 ≤ τ e) (x y z : Vertex) :
    passageTime τ x z ≤ passageTime τ x y + passageTime τ y z := by
  have h : passageTime τ x z - passageTime τ y z ≤ passageTime τ x y := by
    change passageTime τ x z - passageTime τ y z ≤
      sInf (Set.range fun p : Walk x y => walkCost τ p)
    refine le_csInf (costs_nonempty τ x y) ?_
    rintro _ ⟨p, rfl⟩
    have hp : passageTime τ x z - walkCost τ p ≤ passageTime τ y z := by
      change passageTime τ x z - walkCost τ p ≤
        sInf (Set.range fun q : Walk y z => walkCost τ q)
      refine le_csInf (costs_nonempty τ y z) ?_
      rintro _ ⟨q, rfl⟩
      have hq := passageTime_le_walkCost τ hτ (p.append q)
      rw [walkCost_append] at hq
      linarith
    linarith
  linarith

/-- Round each coordinate of a real point down to a square-lattice site. -/
noncomputable def latticeFloor (v : Plane) : Vertex := fun i => ⌊v i⌋

/-- The integer coordinate of `latticeFloor` is the real coordinate's floor. -/
@[simp] theorem latticeFloor_apply (v : Plane) (i : Fin 2) : latticeFloor v i = ⌊v i⌋ := by
  rw [latticeFloor]

/-- An independent, identically distributed family of measurable edge weights on a
probability space, with common marginal `ν`. -/
structure IidEdgeLaw {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) (P : Measure Ω) (τ : Edge → Ω → ℝ) : Prop where
  probability : IsProbabilityMeasure P
  measurable : ∀ e, Measurable (τ e)
  independent : iIndepFun τ P
  marginal : ∀ e, Measure.map (τ e) P = ν

/-- The i.i.d. environment with rate-one exponential edge weights. -/
abbrev ExponentialEnvironment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (τ : Edge → Ω → ℝ) := IidEdgeLaw (expMeasure 1) P τ

/-- The i.i.d. environment with Gamma edge weights of the indicated shape and rate.
The usual Gamma probability law uses strictly positive shape and rate. -/
abbrev GammaEnvironment {Ω : Type*} [MeasurableSpace Ω] (shape rate : ℝ)
    (P : Measure Ω) (τ : Edge → Ω → ℝ) := IidEdgeLaw (gammaMeasure shape rate) P τ

/-- A time-constant seminorm is positive off zero, hence a norm, and its value in each fixed
direction is the almost-sure limit of rescaled passage time along the real ray in that
direction. The exceptional null set may depend on the direction. -/
def IsTimeConstant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (τ : Edge → Ω → ℝ) (μ : Seminorm ℝ Plane) : Prop :=
  (∀ v : Plane, v ≠ 0 → 0 < μ v) ∧ ∀ v : Plane, ∀ᵐ ω ∂P,
    Tendsto (fun t : ℝ => passageTime (fun e => τ e ω) 0 (latticeFloor (t • v)) / t)
      atTop (𝓝 (μ v))

/-- The positivity and per-direction convergence obligations for a time constant. -/
theorem isTimeConstant_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (τ : Edge → Ω → ℝ) (μ : Seminorm ℝ Plane) :
    IsTimeConstant P τ μ ↔
      (∀ v : Plane, v ≠ 0 → 0 < μ v) ∧ ∀ v : Plane, ∀ᵐ ω ∂P,
        Tendsto (fun t : ℝ => passageTime (fun e => τ e ω) 0 (latticeFloor (t • v)) / t)
          atTop (𝓝 (μ v)) := by
  rw [IsTimeConstant]

/-- The unit sublevel set of the time constant, interpreted as the limit shape. -/
def limitShape (μ : Seminorm ℝ Plane) : Set Plane := {v | μ v ≤ 1}

/-- Membership of the limit shape is the unit-sublevel condition. -/
@[simp] theorem mem_limitShape (μ : Seminorm ℝ Plane) (v : Plane) :
    v ∈ limitShape μ ↔ μ v ≤ 1 := by
  rw [limitShape]
  rfl

end ProbabilityTheory.PlanarFirstPassage
