/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ENat.Basic
public import MathlibExt.Combinatorics.MatchingPolytope

/-!
# B-matchings and capacitated b-matchings
-/

@[expose] public section

namespace MathlibExt.GraphTheory.BMatchingsWanted

def weightedDegree {V E : Type*} [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (x : E → ℕ) (v : V) : ℕ :=
  ∑ e, (ends e).toMultiset.count v * x e

open Classical in
structure MatchingData {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) where
  isBMatching : (V → ℕ) → (E → ℕ) → Prop
  isBMatching_iff : ∀ (b : V → ℕ) (x : E → ℕ),
    isBMatching b x ↔ ∀ v, weightedDegree ends x v ≤ b v
  isCapacitatedBMatching : (V → ℕ) → (E → ℕ∞) → (E → ℕ) → Prop
  isCapacitatedBMatching_iff : ∀ (b : V → ℕ) (u : E → ℕ∞) (x : E → ℕ),
    isCapacitatedBMatching b u x ↔ isBMatching b x ∧ ∀ e, (x e : ℕ∞) ≤ u e
  isPerfectBMatching : (V → ℕ) → (E → ℕ) → Prop
  isPerfectBMatching_iff : ∀ (b : V → ℕ) (x : E → ℕ),
    isPerfectBMatching b x ↔ isBMatching b x ∧ ∀ v, weightedDegree ends x v = b v
  isSimpleBMatching : (G : SimpleGraph V) → (V → ℕ) → (G.edgeSet → ℕ) → Prop
  isSimpleBMatching_iff : ∀ (G : SimpleGraph V) (b : V → ℕ) (x : G.edgeSet → ℕ),
    isSimpleBMatching G b x ↔
      (∀ v, weightedDegree (fun e : G.edgeSet => e.val) x v ≤ b v) ∧
      ∀ e, (x e : ℕ∞) ≤ 1
  ordinaryMatching_iff : ∀ x : E → ℕ,
    isCapacitatedBMatching (fun _ => 1) (fun _ => 1) x ↔
      (∀ e, x e = 0 ∨ x e = 1) ∧
      (∀ e, x e = 1 → ¬ (ends e).IsDiag) ∧
      (∀ e f, x e = 1 → x f = 1 → e ≠ f →
        Disjoint (ends e).toFinset (ends f).toFinset)
  ordinarySimpleMatching_iff : ∀ (G : SimpleGraph V) (x : G.edgeSet → ℕ),
    isSimpleBMatching G (fun _ => 1) x ↔
      ∃ M : G.Subgraph, M.IsMatching ∧
        (fun e => (x e : ℝ)) =
          MathlibExt.Combinatorics.MatchingPolytopeWanted.edgeIncidence G M
  polytope : (V → ℕ) → (E → ℕ∞) → Set (E → ℝ)
  polytope_eq : ∀ (b : V → ℕ) (u : E → ℕ∞),
    polytope b u = convexHull ℝ
      {y | ∃ x : E → ℕ, isCapacitatedBMatching b u x ∧ y = fun e => (x e : ℝ)}

/-- **A b-matching respects vertex degree bounds; capacities also bound edge multiplicities.**
Definitions for a finite undirected
multigraph with separate vertex and edge types and unordered endpoints. Parallel edges
remain distinct; loops contribute twice their multiplicity to the degree. A b-matching
has nonnegative integral edge multiplicities and satisfies every natural-number vertex
bound. A capacitated b-matching also satisfies every edge capacity in `ℕ∞`, where `⊤`
means no upper bound. A perfect b-matching attains every vertex bound. Unit capacities
on a simple graph define simple b-matchings. Unit vertex and edge bounds recover ordinary
matchings, represented on simple graphs by the incidence vectors of matching subgraphs.
The capacitated b-matching polytope is the convex hull of the feasible integral vectors
embedded coordinatewise in real edge space. The requested data carry these defining
conditions in `MatchingData`.

Source: J. Edmonds and E. L. Johnson, "Matching: a well-solved class of integer linear
programs", in *Combinatorial Structures and Their Applications* (1970), pp. 89–92.

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A (2003),
§§31.1 and 32.1. -/
public def_wanted bMatchings {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) : MatchingData ends

end MathlibExt.GraphTheory.BMatchingsWanted
