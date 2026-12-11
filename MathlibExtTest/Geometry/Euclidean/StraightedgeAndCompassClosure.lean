/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.StraightedgeAndCompassClosure

/-!
# Tests for the least-closed-set characterization of constructible points

The set of constructible points is itself closed under the three marking rules, and the whole
plane is a closed set containing every seed.
-/

namespace MathlibExtTest.Geometry.Euclidean.StraightedgeAndCompassClosure

open MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

/-- The constructible points form a closed set. -/
example {S : Finset (EuclideanSpace ℝ (Fin 2))} {hS : 2 ≤ S.card} :
    IsStraightedgeAndCompassClosed (constructiblePoints S hS) :=
  ⟨fun a b c d p ha hb hc hd hab hcd hf hp =>
      ((mem_constructiblePoints_iff_and_induction (hS := hS)).1 p).2
        (Or.inr (Or.inl ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hf, hp⟩)),
    fun a b c d p ha hb hc hd hab hcd hp =>
      ((mem_constructiblePoints_iff_and_induction (hS := hS)).1 p).2
        (Or.inr (Or.inr (Or.inl ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hp⟩))),
    fun a b c d p ha hb hc hd hab hcd hf hp =>
      ((mem_constructiblePoints_iff_and_induction (hS := hS)).1 p).2
        (Or.inr (Or.inr (Or.inr ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hf, hp⟩)))⟩

/-- Leastness applied to the whole plane. -/
example {S : Finset (EuclideanSpace ℝ (Fin 2))} {hS : 2 ≤ S.card} :
    constructiblePoints S hS ⊆ Set.univ :=
  (mem_constructiblePoints_iff_and_induction (hS := hS)).2 Set.univ (Set.subset_univ _)
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

end MathlibExtTest.Geometry.Euclidean.StraightedgeAndCompassClosure
