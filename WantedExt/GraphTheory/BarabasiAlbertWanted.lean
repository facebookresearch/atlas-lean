/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Barabási–Albert preferential attachment model (LCD formulation)

The Bollobás–Riordan–Spencer–Tusnády linearized chord diagram (LCD) formulation of the
Barabási–Albert preferential attachment model: a growing random multigraph sequence
`G_m⁽ᵗ⁾` indexed by `t ≥ 1`, with integer parameter `m ≥ 1`. The graph starts from a single
vertex with `m` loops; each arriving vertex attaches `m` edges sequentially to existing
vertices or itself, each attachment with probability proportional to the current degree
(loops counting twice, the arriving vertex counting the fixed end of its new edge).

Definition item 1 (`m = 1` base process): with `m = 1`, `P 0` is one vertex with a single
self-loop, and with `t = s - 2` the single factor of `paWeight` has denominator `2 * s - 1`,
numerator `d(vᵢ)` for an old target `vᵢ` and `0 + 1` for the arriving vertex `Fin.last _`
(whose intermediate degree is `0` before its edge is added).

Definition item 2 (block identification): `P 0` with `m` loops is the merge of `G_1⁽ᵐ⁾`, and
merging block `j` of `G_1⁽ᵐᵗ⁾` gives exactly this sequential law `paWeight`, because a
block's summed degree is the merged vertex's intermediate degree and `2 * (m * t + j) - 1`
equals `2 * E + 1` (as in van der Hofstad, Section 8.2).

Sources: A.-L. Barabási and R. Albert, "Emergence of scaling in random networks", _Science_
286 (1999), no. 5439, 509–512; B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, "The
degree sequence of a scale-free random graph process", _Random Structures & Algorithms_ 18
(2001), no. 3, 279–290, Section 2; R. van der Hofstad, _Random Graphs and Complex Networks,
Volume 1_, Cambridge University Press, 2017, Chapter 8, Section 8.2.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GraphTheory.BarabasiAlbertWanted

/-- Snapshot of the preferential attachment multigraph with `t` vertices and `m * t` edges:
the two endpoint maps of every edge. New edges are oriented out of their birth vertex;
loops and parallel edges are allowed. -/
abbrev PASnapshot (m t : ℕ) := (Fin (m * t) → Fin t) × (Fin (m * t) → Fin t)

/-- Initial-segment embedding of the old edges into the edge set after one growth step. -/
def paEdgeEmbed {m t : ℕ} (e : Fin (m * (t + 1))) : Fin (m * (t + 2)) :=
  ⟨e.val, by
    have h : m * (t + 2) = m * (t + 1) + m := by
      rw [show t + 2 = (t + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega⟩

/-- Initial-segment embedding of the old vertices into the vertex set after one growth
step. -/
def paVertEmbed {t : ℕ} (v : Fin (t + 1)) : Fin (t + 2) :=
  ⟨v.val, by omega⟩

/-- The `k`-th new edge (zero-indexed) added by the arriving vertex. -/
def paNewEdge {m t : ℕ} (k : Fin m) : Fin (m * (t + 2)) :=
  ⟨m * (t + 1) + k.val, by
    have h : m * (t + 2) = m * (t + 1) + m := by
      rw [show t + 2 = (t + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega⟩

/-- `s'` extends `s` when every old edge keeps its endpoints. -/
def IsExtension {m t : ℕ} (s : PASnapshot m (t + 1)) (s' : PASnapshot m (t + 2)) : Prop :=
  ∀ e : Fin (m * (t + 1)),
    s'.1 (paEdgeEmbed e) = paVertEmbed (s.1 e) ∧
    s'.2 (paEdgeEmbed e) = paVertEmbed (s.2 e)

/-- The new edges are oriented out of the arriving vertex `Fin.last _`. -/
def NewEdgesOriented {m t : ℕ} (s' : PASnapshot m (t + 2)) : Prop :=
  ∀ k : Fin m, s'.1 (paNewEdge (m := m) (t := t) k) = Fin.last (t + 1)

/-- Degree of `v` in the snapshot `s`: endpoint incidences, so a loop contributes two
(`EndpointMapMultigraph.degreeWithin`). -/
noncomputable def paDegree {m t : ℕ} (s : PASnapshot m t) (v : Fin t) : ℕ :=
  EndpointMapMultigraph.degreeWithin s.1 s.2 Finset.univ v

/-- Degree of `v` after the first `j` of the `m` new edges have been attached: the degree in
the restriction of `s'` to the `m * (t + 1) + j` oldest edges. -/
noncomputable def paIntermediateDeg {m t : ℕ} (s' : PASnapshot m (t + 2))
    (j : ℕ) (hj : m * (t + 1) + j ≤ m * (t + 2)) (v : Fin (t + 2)) : ℕ :=
  EndpointMapMultigraph.degreeWithin
    (fun e : Fin (m * (t + 1) + j) => s'.1 (Fin.castLE hj e))
    (fun e : Fin (m * (t + 1) + j) => s'.2 (Fin.castLE hj e))
    Finset.univ v

/-- Product over the `m` sequential attachments of the degree-proportional attachment
probabilities: the `j`-th new edge attaches to its target `w` (read off `s'`) with
probability `(deg(w) + [w is the arriving vertex]) / (2 * E + 1)`, where `deg` is the
target's degree in the intermediate graph with the previous new edges added and `E` is the
number of edges already present. -/
noncomputable def paWeight {m t : ℕ} (s' : PASnapshot m (t + 2)) : ENNReal :=
  ∏ j : Fin m,
    (((paIntermediateDeg (m := m) (t := t) s' j.val
          (by
            have h : m * (t + 2) = m * (t + 1) + m := by
              rw [show t + 2 = (t + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
            omega)
          (s'.2 (paNewEdge (m := m) (t := t) j)) +
        (if s'.2 (paNewEdge (m := m) (t := t) j) = Fin.last (t + 1) then 1
          else 0) : ℕ) : ENNReal) /
      (((2 * (m * (t + 1) + j.val) + 1 : ℕ)) : ENNReal))

/-- The Barabási–Albert preferential attachment model with out-degree `m ≥ 1`, in the
Bollobás–Riordan–Spencer–Tusnády linearized chord diagram (LCD) formulation: the sequence of
laws `P t` of the growing random multigraph `G_m⁽ᵗ⁺¹⁾` with `t + 1` vertices and
`m * (t + 1)` edges.

Conventions (derived here): vertices are `Fin (t + 1)` and edges `Fin (m * (t + 1))`; the
arriving vertex is `Fin.last _`; each new edge is oriented out of the arriving vertex toward
its attachment target; degrees count endpoint incidences, so a loop contributes two
(`EndpointMapMultigraph.degreeWithin`).

The laws satisfy: `P 0` is the single vertex with `m` loops; and for each step, if `s'`
extends `s` with new edges oriented out of the arriving vertex, then `P (t + 1) s'` is
`P t s` times the product over the `m` sequential attachments of
`(deg + self) / (2 * E + 1)`, where `deg` is the target's degree in the intermediate graph,
`self` is `1` when the target is the arriving vertex itself and `0` otherwise, and `E` is
the number of edges already present; snapshots that extend no predecessor, or whose new
edges are misoriented, have probability `0`.

Definition item 1 (`m = 1` base process): with `m = 1`, `P 0` is one vertex with a single
self-loop, and with `t = s - 2` the single factor of `paWeight` has denominator `2 * s - 1`,
numerator `d(vᵢ)` for an old target `vᵢ` and `0 + 1` for the arriving vertex `Fin.last _`
(whose intermediate degree is `0` before its edge is added).

Definition item 2 (block identification): `P 0` with `m` loops is the merge of `G_1⁽ᵐ⁾`, and
merging block `j` of `G_1⁽ᵐᵗ⁾` gives exactly this sequential law `paWeight`, because a
block's summed degree is the merged vertex's intermediate degree and `2 * (m * t + j) - 1`
equals `2 * E + 1` (as in van der Hofstad, Section 8.2).

Sources: A.-L. Barabási and R. Albert, "Emergence of scaling in random networks", _Science_
286 (1999), no. 5439, 509–512; B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, "The
degree sequence of a scale-free random graph process", _Random Structures & Algorithms_ 18
(2001), no. 3, 279–290, Section 2; R. van der Hofstad, _Random Graphs and Complex Networks,
Volume 1_, Cambridge University Press, 2017, Chapter 8, Section 8.2. -/
public def_wanted barabasiAlbert (m : ℕ) (hm : 1 ≤ m) :
    { P : (t : ℕ) → PMF (PASnapshot m (t + 1)) //
      P 0 = PMF.pure (fun _ => 0, fun _ => 0) ∧
      (∀ t : ℕ, ∀ s : PASnapshot m (t + 1), ∀ s' : PASnapshot m (t + 2),
        IsExtension (m := m) (t := t) s s' →
        NewEdgesOriented (m := m) (t := t) s' →
        P (t + 1) s' = P t s * paWeight (m := m) (t := t) s') ∧
      ∀ t : ℕ, ∀ s' : PASnapshot m (t + 2),
        (¬∃ s : PASnapshot m (t + 1), IsExtension (m := m) (t := t) s s') ∨
          ¬NewEdgesOriented (m := m) (t := t) s' →
        P (t + 1) s' = 0 }

end MathlibExt.GraphTheory.BarabasiAlbertWanted
