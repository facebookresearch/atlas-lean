/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage

/-!
# Polymatroids and submodular base polyhedra
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.Polymatroids

def submodularPolyhedron {E : Type*} (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S}

def basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | x ∈ submodularPolyhedron f ∧ ∑ e, x e = f Finset.univ}

/-- **Polymatroid of a normalized monotone submodular function.** For a finite ground type
`E` and a real-valued set function `f` with `IsSubmodular f`, `f ∅ = 0`, and `Monotone f`,
the polymatroid is the set `P₊(f) = {x ∈ P(f) | ∀ e, 0 ≤ x e}`. Membership is specified by
these defining conditions. Here `x(S) = ∑ e ∈ S, x e`, the submodular polyhedron (extended
polymatroid) is `P(f) = {x | ∀ S, x(S) ≤ f(S)}`, and the base polyhedron is
`B(f) = {x ∈ P(f) | x(E) = f(E)}`, with the whole ground set represented by `Finset.univ`.

Sources: J. Edmonds, "Submodular functions, matroids, and certain polyhedra" (1970),
https://doi.org/10.1007/3-540-36478-1_2; S. Fujishige, *Submodular Functions and Optimization*,
2nd ed. (2005), §§2.2–2.3; A. Schrijver, *Combinatorial Optimization: Polyhedra and
Efficiency*, Vol. B (2003), §44.1. -/
public def_wanted polymatroid {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ)
    (hsub : Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular f)
    (h0 : f ∅ = 0) (hmono : Monotone f) :
    {P : Set (E → ℝ) // ∀ x : E → ℝ,
      x ∈ P ↔ x ∈ submodularPolyhedron f ∧ ∀ e : E, 0 ≤ x e}

end MathlibExt.Combinatorics.Polymatroids
