/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteEtalePointsCard

/-!
# Tests for the number of points of a finite étale scheme over a separably closed field
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.FiniteEtalePointsCard

open CategoryTheory MonoidalCategory _root_.AlgebraicGeometry

universe u

/-- The number of `k`-points of a finite étale scheme over a separably closed field is the
dimension of its ring of global sections, with the theorem's original binders. -/
example (k : Type u) [Field k] [IsSepClosed k] (F : Over (Spec (.of k)))
    [IsFinite F.hom] [Etale F.hom] :
    letI := F.hom.sectionsAlgebra ⊤
    Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ F) = Module.finrank k Γ(F.left, ⊤) :=
  Scheme.natCard_points_eq_finrank F

/-- The prime spectrum of the ring of global sections has the same count. -/
example (k : Type u) [Field k] [IsSepClosed k] (F : Over (Spec (.of k)))
    [IsFinite F.hom] [Etale F.hom] :
    letI := F.hom.sectionsAlgebra ⊤
    Nat.card (Scheme.finiteEtalePoints F) = Module.finrank k Γ(F.left, ⊤) :=
  Scheme.natCard_finiteEtalePoints_eq_finrank F

/-- So the `k`-points and the primes of the ring of global sections are equally many. -/
example (k : Type u) [Field k] [IsSepClosed k] (F : Over (Spec (.of k)))
    [IsFinite F.hom] [Etale F.hom] :
    Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ F) = Nat.card (Scheme.finiteEtalePoints F) := by
  rw [Scheme.natCard_points_eq_finrank, Scheme.natCard_finiteEtalePoints_eq_finrank]

end MathlibExtTest.AlgebraicGeometry.FiniteEtalePointsCard
