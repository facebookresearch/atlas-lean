/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Finset.Max

/-!
# Geometric spanners

An undirected simple graph on a finite set of points in `ℝᵈ` is a geometric `t`-spanner when
`t ≥ 1` is finite and the Euclidean-weighted shortest-path distance between every pair lies
between its Euclidean distance and `t` times that distance. The graph distance is `∞` for
unreachable pairs and `0` from a vertex to itself. There is no sparsity or noncrossing requirement.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  [lecture notes](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf),
  Lecture 17, "Low-Stretch Spanners", p. 108, and Lecture 12, the definition of a `t`-spanner,
  p. 78.
-/

namespace Cslib.Algorithms.Lean.Geometry

open scoped ENNReal NNReal

variable {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
variable {G : SimpleGraph {x // x ∈ P}} {x y : {x // x ∈ P}} {t : ℝ≥0}

private theorem edist_le_walk_length (p : G.Walk x y) :
    edist x.val y.val ≤ (p.darts.map fun e => edist e.fst.val e.snd.val).sum := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
      rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
      change edist u.val w.val ≤ edist u.val v.val + _
      calc
        _ ≤ edist u.val v.val + edist v.val w.val := edist_triangle _ _ _
        _ ≤ _ := add_le_add_right ih _

/-- **Geometric spanner.** For a finite set `P` in `ℝᵈ`, an undirected simple graph `G` on
exactly `P` is a geometric `t`-spanner if the finite stretch `t` satisfies `1 ≤ t` and for every
`x, y ∈ P` the shortest-path length `δ` satisfies `‖x - y‖ ≤ δ ≤ t * ‖x - y‖`.
Each path length sums the Euclidean lengths of its edges. The infimum in `ℝ≥0∞` is a minimum
when a path exists, and is `∞` otherwise. The empty path gives `δ = 0` on the diagonal; for
empty `P` only `1 ≤ t` is required.

Source: David M. Mount, *CMSC 754: Computational Geometry* (Spring 2020), Lecture 17,
"Low-Stretch Spanners", p. 108; see also the `t`-spanner definition in Lecture 12, p. 78. -/
public def IsGeometricSpanner (G : SimpleGraph {x // x ∈ P}) (t : ℝ≥0) : Prop :=
  1 ≤ t ∧ ∀ x y,
    let δ := ⨅ p : G.Path x y, (p.val.darts.map fun e => edist e.fst.val e.snd.val).sum
    edist x.val y.val ≤ δ ∧ δ ≤ (t : ℝ≥0∞) * edist x.val y.val

/-- **Spanner criterion by short walks.** A simple graph on a finite set in `ℝᵈ` is a geometric
`t`-spanner exactly when the finite stretch `t` is at least one and every pair has a walk of
Euclidean length at most `t` times its Euclidean distance. Repeated vertices are allowed in
these witnesses: removing cycles never increases length. -/
public theorem isGeometricSpanner_iff_exists_walk :
    IsGeometricSpanner G t ↔ 1 ≤ t ∧ ∀ x y, ∃ p : G.Walk x y,
      (p.darts.map fun e => edist e.fst.val e.snd.val).sum ≤ (t : ℝ≥0∞) * edist x.val y.val := by
  classical
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun x y => ?_⟩
    let length (p : G.Path x y) := (p.val.darts.map fun e => edist e.fst.val e.snd.val).sum
    have hxy : iInf length ≤ (t : ℝ≥0∞) * edist x.val y.val := (h x y).2
    rcases isEmpty_or_nonempty (G.Path x y) with hempty | hnonempty
    · simp only [iInf_of_empty, top_le_iff] at hxy
      exact (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _) hxy).elim
    · obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ length Finset.univ_nonempty
      exact ⟨p.val, (le_iInf fun q => hp q (Finset.mem_univ q)).trans hxy⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun x y => ⟨le_iInf fun p => edist_le_walk_length p.val, ?_⟩⟩
    obtain ⟨p, hp⟩ := h x y
    refine (iInf_le _ (⟨p.bypass, p.bypass_isPath⟩ : G.Path x y)).trans ?_
    exact ((p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => zero_le).trans hp

end Cslib.Algorithms.Lean.Geometry
