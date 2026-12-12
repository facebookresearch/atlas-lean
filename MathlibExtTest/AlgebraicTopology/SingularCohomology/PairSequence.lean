/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.PairSequence

/-! # Cochains and the natural connecting morphism for a pair -/

open CategoryTheory AlgebraicTopology HomologicalComplex Opposite

universe u

variable (G : AddCommGrpCat.{u})

-- Restriction is onto on cochains, even for a coefficient group that is not injective.
example (P : TopPair.{u}) (n : ℕ) :
    Function.Surjective (((singularCochainPairSequence G).obj (op P)).g.f n) := by
  have hs := (shortExact_iff_degreewise_shortExact _).mp
    (singularCochainPairSequence_shortExact G (op P)) n
  exact (AddCommGrpCat.epi_iff_surjective _).mp hs.epi_g

-- The connecting arrow in the sequence is natural in maps of pairs, not merely pointwise exact.
example {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    let F := singularCochainPairSequence G
    let E := singularCohomologyPairExactSequence G n
    (E.obj (op Q)).obj.map' 2 3 ≫ homologyMap (F.map f.op).τ₁ (n + 1) =
      homologyMap (F.map f.op).τ₃ n ≫ (E.obj (op P)).obj.map' 2 3 :=
  HomologySequence.δ_naturality _ (singularCochainPairSequence_shortExact G (op Q))
    (singularCochainPairSequence_shortExact G (op P)) n (n + 1) rfl

-- The first two terms of the sequence have no incoming negative-degree term.
example (P : TopPair.{u}) :
    Function.Injective (((singularCohomologyPairExactSequence G 0).obj (op P)).obj.map' 0 1) :=
  (singularCohomologyPair_exact G P 0).2.2.2
