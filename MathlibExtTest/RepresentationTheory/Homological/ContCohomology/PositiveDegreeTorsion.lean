/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.PositiveDegreeTorsion
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.PositiveDegreeTorsion`. -/

namespace MathlibExtTest.PositiveDegreeTorsion

variable {k : Type} [CommRing k] [TopologicalSpace k]

-- A finite group, with any topology: its order kills the classes of positive degree.
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite G]
    (X : TopRep k G) (n : ℕ) (x : continuousCohomology (n + 1) X) : Nat.card G • x = 0 :=
  ContinuousCohomology.card_nsmul_eq_zero X n x

-- A group of order two, with any topology: `2` kills the classes of positive degree.
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype G]
    (hG : Fintype.card G = 2) (X : TopRep k G) (n : ℕ) (x : continuousCohomology (n + 1) X) :
    2 • x = 0 := by
  have h := ContinuousCohomology.card_nsmul_eq_zero X n x
  rwa [Nat.card_eq_fintype_card, hG] at h

-- The boundary case of the trivial group: every class of positive degree is zero.
example (X : TopRep k Unit) (n : ℕ) (x : continuousCohomology (n + 1) X) : x = 0 := by
  have h := ContinuousCohomology.card_nsmul_eq_zero X n x
  rwa [Nat.card_unique, one_smul] at h

-- A finite group with the discrete topology and a discrete module satisfies the hypotheses of
-- the profinite statement.
example {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    [Finite G] (A : TopRep k G) [DiscreteTopology A] (n : ℕ)
    (x : continuousCohomology (n + 1) A) : ∃ m : ℕ, 0 < m ∧ m • x = 0 :=
  ContinuousCohomology.exists_nsmul_eq_zero_of_discreteTopology A (fun _ => isOpen_discrete _) n x

-- A profinite group and a discrete module with open stabilizers.
example (P : ProfiniteGrp.{0}) (B : TopRep k P) [DiscreteTopology B]
    (hB : ∀ b : B, IsOpen {g : P | B.ρ g b = b}) (n : ℕ) (x : continuousCohomology (n + 1) B) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 :=
  ContinuousCohomology.exists_nsmul_eq_zero_of_discreteTopology B hB n x

end MathlibExtTest.PositiveDegreeTorsion
