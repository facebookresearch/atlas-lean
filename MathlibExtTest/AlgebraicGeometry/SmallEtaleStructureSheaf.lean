/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SmallEtaleStructureSheaf

open CategoryTheory Opposite AlgebraicGeometry MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

universe u

-- The root-qualified spelling is intentional: opening a namespace must not mask a misplaced result.
example (X : Scheme.{u}) : EtaleStructureSource X :=
  _root_.classical_etale_structure_source X

-- Compatible local ring maps to global functions on an étale cover glue uniquely.
example (X : Scheme.{u}) (A : RingCat.{u}) (U : X.Etale) (S : Sieve U)
    (hS : S ∈ X.smallEtaleTopology U)
    (x : Presieve.FamilyOfElements (etaleStructurePresheaf X ⋙ coyoneda.obj (op A)) S.arrows)
    (hx : x.Compatible) :
    ∃! t : A ⟶ (etaleStructurePresheaf X).obj (op U), x.IsAmalgamation t := by
  have h := (_root_.classical_etale_structure_source X).isSheaf A
  exact h S hS x hx
