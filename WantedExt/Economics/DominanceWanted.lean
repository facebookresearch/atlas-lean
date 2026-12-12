/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.MetricSpace.Closeds

@[expose] public section

namespace WantedExt.Economics.DominanceWanted

abbrev Lottery (Z : Type*) :=
  ↥(Set.range (fun p : Convexity.StdSimplex ℝ Z =>
    (WithLp.toLp 2 (fun z => p.weights z) : EuclideanSpace ℝ Z)))

abbrev Menu (Z : Type*) [Fintype Z] :=
  TopologicalSpace.NonemptyCompacts (Lottery Z)

/-- **Under continuity, dominance is equivalent to strong dominance.** For a finite prize
set `Z`, lotteries are the standard simplex realized in Euclidean coordinates. Menus are
nonempty compact subsets, equivalently nonempty closed subsets of this compact simplex,
with the Hausdorff metric topology. A complete and transitive preference with closed upper
and lower contour sets satisfies dominance if and only if it satisfies strong dominance.
Dominance means that `{p} ≿ {q}` and `p ∈ A` imply `A ≿ A ∪ {q}`; strong dominance means
that `(∀ q ∈ B, ∃ p ∈ A, {p} ≿ {q})` implies `A ≿ A ∪ B`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better", Econometrica
76(2) (2008), 263–305, Appendix C.1, Axioms 10–11 and Lemma 11, pp. 291–292,
https://doi.org/10.1111/j.1468-0262.2008.00834.x. -/
theorem_wanted dominance_iff_strongDominance
    (Z : Type*) [Fintype Z] (pref : Menu Z → Menu Z → Prop)
    (hcomplete : ∀ A B, pref A B ∨ pref B A)
    (htransitive : ∀ A B C, pref A B → pref B C → pref A C)
    (hcontinuous : ∀ A, IsClosed {B | pref B A} ∧ IsClosed {B | pref A B}) :
    (∀ (p q : Lottery Z) (A : Menu Z),
      pref {p} {q} → p ∈ A → pref A (A ⊔ {q})) ↔
    (∀ A B : Menu Z,
      (∀ q ∈ B, ∃ p ∈ A, pref {p} {q}) → pref A (A ⊔ B))

end WantedExt.Economics.DominanceWanted
