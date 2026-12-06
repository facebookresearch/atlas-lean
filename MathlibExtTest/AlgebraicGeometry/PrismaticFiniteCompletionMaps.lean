/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PrismaticFiniteCompletionMaps

/-! # Two successive reductions of the finite prismatic completion maps at weight minus one -/

namespace MathlibExtTest.AlgebraicGeometry.PrismaticFiniteCompletionMaps

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry AbsolutePrismaticBasis PrismaticFilteredTwists
open SyntomicNearbyComparisons CompletedFilteredPrismaticTensors
open MathlibExt (FunctorialKInjective)

attribute [local instance] HasDerivedCategory.standard

variable
    (p : ℕ) [Fact p.Prime] (A : QuasiSyntomicPrismSites.Ring p)
    (D : ∀ B : Basis p A, InitialLift p (ring p B))
    (Z : ZeroReduction p A D) (T : TwistTower p A D Z)
    (R : FunctorialKInjective (PrismaticNygaardCohomology.Sheaves p A))

private theorem twoSteps {C : Type*} [Category* C] {X Y : ℕ → C}
    (a : ∀ n, X (n + 1) ⟶ X n) (b : ∀ n, Y (n + 1) ⟶ Y n) (m : ∀ n, X n ⟶ Y n)
    (h : ∀ n, a n ≫ m n = m (n + 1) ≫ b n) (n : ℕ) :
    (a (n + 1) ≫ a n) ≫ m n = m (n + 2) ≫ b (n + 1) ≫ b n := by
  rw [Category.assoc, h n, ← Category.assoc, h (n + 1), Category.assoc]

-- Two successive reductions commute with the actual finite completion maps at weight minus one.
example (n : ℕ) :
    let X := rawTower p A D Z T (-1)
    let Y := Tower.resolved R (wordTower p A D Z T (-1))
    let m := finiteCompletionMap p A D Z T R (-1)
    (X.step (n + 1) ≫ X.step n) ≫ m n = m (n + 2) ≫ Y.step (n + 1) ≫ Y.step n :=
  twoSteps (rawTower p A D Z T (-1)).step (Tower.resolved R (wordTower p A D Z T (-1))).step
    (finiteCompletionMap p A D Z T R (-1)) ((finiteCompletionMaps p A D Z T R).commutes (-1)) n

end MathlibExtTest.AlgebraicGeometry.PrismaticFiniteCompletionMaps
