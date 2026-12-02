/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PrismaticCoefficientAlgebraMap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology
open MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAlgebras
open MathlibExt.AlgebraicGeometry.PrismaticAlgebraBaseChange
open scoped Simplicial

-- After coefficient change, the cup of a scalar and a section is multiplication
-- by the image of that scalar in the target section ring.
example (A B : Type) [CommRing A] [CommRing B] (f : A →+* B)
    (F : AlgebraDiagram A) (G : AlgebraDiagram B) (c : CoefficientRingMap f F G)
    (M : AlgebraAssembly F) (N : AlgebraAssembly G) (n : ℕ) (a : A) (y : F.obj ⦋n⦌) :
    let φ : F.obj ⦋n⦌ →+* G.obj ⦋n⦌ := (c.map.app ⦋n⦌).hom
    let t := WantedExt.AlgebraicGeometry.PrismaticAlgebraModels.coefficientAlgebraMap
      A B f F G c M N
    (degreeIso G n).hom (t.map.f (n : ℤ)
      (multiply M.multiplication 0 (n : ℤ) (n : ℤ) (zero_add _)
        (M.unit.f 0 (scalarGenerator a)) ((degreeIso F n).inv y))) =
      algebraMap B (G.obj ⦋n⦌) (f a) * φ y := by
  dsimp only
  let t := WantedExt.AlgebraicGeometry.PrismaticAlgebraModels.coefficientAlgebraMap
    A B f F G c M N
  rw [t.product, t.unit, N.left_unit]
  calc
    _ = (f a) • (degreeIso G n).hom (t.map.f (n : ℤ) ((degreeIso F n).inv y)) :=
      (degreeIso G n).hom.hom.map_smul (f a) _
    _ = _ := by
      rw [t.ring_element, Algebra.smul_def]
      rfl
