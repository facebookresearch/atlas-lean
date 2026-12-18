/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FiniteEtaleSepClosed

/-! # Tests for finite étale schemes over a separably closed field -/

namespace MathlibExtTest.AlgebraicGeometry.FiniteEtaleSepClosed

open CategoryTheory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
open WantedExt.AlgebraicGeometry.FiniteEtaleSepClosedWanted

universe u

-- Over a separably closed field, finite étale schemes and finite sets are equivalent categories.
example (k : Type u) [Field k] [IsSepClosed k] :
    Nonempty (FiniteEtaleOver (Spec (.of k)) ≌ FintypeCat.{u}) := by
  obtain ⟨F, hF, -⟩ := finiteEtalePointsEquivalence k
  exact ⟨F.asEquivalence⟩

-- The same holds over an algebraically closed field.
example (k : Type u) [Field k] [IsAlgClosed k] :
    Nonempty (FiniteEtaleOver (Spec (.of k)) ≌ FintypeCat.{u}) := by
  obtain ⟨F, hF, -⟩ := finiteEtalePointsEquivalence k
  exact ⟨F.asEquivalence⟩

-- A morphism of finite étale schemes over a separably closed field is determined by its action
-- on `k`-points.
example (k : Type u) [Field k] [IsSepClosed k] {Y Z : FiniteEtaleOver (Spec (.of k))}
    (g h : Y ⟶ Z)
    (hgh : ∀ s : geometricFibre (𝟙 (Spec (.of k))) Y, s.1 ≫ g.left = s.1 ≫ h.left) :
    g = h := by
  obtain ⟨F, hF, ⟨e⟩⟩ := finiteEtalePointsEquivalence k
  have : (fibreFunctor (𝟙 (Spec (.of k)))).Faithful := Functor.Faithful.of_iso e
  apply (fibreFunctor (𝟙 (Spec (.of k)))).map_injective
  ext s
  exact Subtype.ext (hgh s)

-- Every map of `k`-points between finite étale schemes over a separably closed field comes from
-- a morphism of schemes over `Spec k`.
example (k : Type u) [Field k] [IsSepClosed k] {Y Z : FiniteEtaleOver (Spec (.of k))}
    (φ : (fibreFunctor (𝟙 (Spec (.of k)))).obj Y ⟶ (fibreFunctor (𝟙 (Spec (.of k)))).obj Z) :
    ∃ g : Y ⟶ Z, (fibreFunctor (𝟙 (Spec (.of k)))).map g = φ := by
  obtain ⟨F, hF, ⟨e⟩⟩ := finiteEtalePointsEquivalence k
  have : (fibreFunctor (𝟙 (Spec (.of k)))).Full := Functor.Full.of_iso e
  exact (fibreFunctor (𝟙 (Spec (.of k)))).map_surjective φ

end MathlibExtTest.AlgebraicGeometry.FiniteEtaleSepClosed
