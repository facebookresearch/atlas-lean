/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectLimit
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectLimit`. -/

open CategoryTheory

namespace MathlibExtTest.InflationDirectLimit

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : TopRep k G)

-- The cochain-level transitions compose with inflation.
example {U V : Subgroup G} [U.Normal] [V.Normal] (h : V ≤ U) :
    ContinuousCohomology.inflationCochainsTransition A h ≫
        ContinuousCohomology.inflationCochains V A =
      ContinuousCohomology.inflationCochains U A :=
  ContinuousCohomology.inflationCochainsTransition_comp_inflationCochains A h

-- On the image of a class of a finite level, the map is that level's inflation map, by `simp`.
open scoped Classical in
example (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵈ)
    (x : continuousCohomology n (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup)) :
    ContinuousCohomology.directLimitInflation A n (Module.DirectLimit.of k _ _ _ U x) =
      (ContinuousCohomology.inflation (OrderDual.ofDual U).toSubgroup A n).hom x := by
  simp

-- For a profinite-type group and a discrete module, `Hⁿ(G, A)` is the direct limit.
example [CompactSpace G] [ZeroDimensionalSpace G] [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.directLimitInflation A n) :=
  ContinuousCohomology.bijective_directLimitInflation A hA n

-- In particular every class is inflated from a finite level.
example [CompactSpace G] [ZeroDimensionalSpace G] [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) (c : continuousCohomology n A) :
    ∃ w, ContinuousCohomology.directLimitInflation A n w = c :=
  (ContinuousCohomology.bijective_directLimitInflation A hA n).2 c

-- The page theorem: every homogeneous cochain comes from a finite level.
example [CompactSpace G] [ZeroDimensionalSpace G] [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) (x : A.homogeneousCochains.X n) :
    ∃ U : OpenNormalSubgroup G, ∃ y,
      ((ContinuousCohomology.inflationCochains U.toSubgroup A).f n).hom y = x :=
  (ContinuousCohomology.directLimitInflation_properties A hA).2.2.2.2 n x

-- A profinite group and a discrete module satisfy the hypotheses.
example (P : ProfiniteGrp.{0}) (B : TopRep k P) [DiscreteTopology B]
    (hB : ∀ b : B, IsOpen {g : P | B.ρ g b = b}) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.directLimitInflation B n) :=
  ContinuousCohomology.bijective_directLimitInflation B hB n

end MathlibExtTest.InflationDirectLimit
