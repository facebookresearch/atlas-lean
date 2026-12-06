/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

open scoped BigOperators

@[expose] public section

namespace MathlibExt.GraphTheory.CrossingBipartitionsWanted

universe u

/-- Crossing data on a vertex set `V`: a relation `Crosses` on subsets of `V` under which `S`
and `T` cross exactly when the four corners `S ∩ T`, `S \ T`, `T \ S` and `V \ (S ∪ T)` are all
nonempty, and a predicate `CrossingFree` on families of subsets that holds exactly when no two
members of the family cross. -/
structure CrossingBipartitions (V : Type u) where
  /-- The relation on representatives of unordered complementary bipartitions. -/
  Crosses : Set V → Set V → Prop
  /-- Two representatives cross exactly when all four corners are nonempty. -/
  crosses_iff : ∀ S T : Set V, Crosses S T ↔
    (S ∩ T).Nonempty ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty ∧
      (Set.univ \ (S ∪ T)).Nonempty
  /-- The predicate on families of representatives. -/
  CrossingFree : Set (Set V) → Prop
  /-- A family is crossing-free exactly when no two of its members cross. -/
  crossingFree_iff : ∀ F : Set (Set V), CrossingFree F ↔
    ∀ S ∈ F, ∀ T ∈ F, ¬ Crosses S T

/-- For disjoint `A` and `B`, the total weight of edges joining them, counting each
undirected edge once. Weights are indexed by unordered endpoint pairs. -/
noncomputable def weightBetween {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (A B : Set V) : ℝ := by
  classical
  exact ∑ p : V × V, if p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 then w s(p.1, p.2) else 0

/-- On a finite vertex set `V`, subsets `S` and `T` represent the unordered bipartitions
`{S, V \ S}` and `{T, V \ T}`. They cross exactly when `S ∩ T`, `S \ T`, `T \ S`, and
`V \ (S ∪ T)` are all nonempty. A family is crossing-free when no two members cross:
laminarity up to complementation of the representatives.

Source: Efim A. Dinits, Alexander V. Karzanov, and Michael V. Lomonosov,
"On the Structure of a System of Minimum Edge Cuts of a Graph",
Studies in Discrete Optimization (1976). -/
public def_wanted crossingBipartitions (V : Type u) [Fintype V] : CrossingBipartitions V

end MathlibExt.GraphTheory.CrossingBipartitionsWanted
