/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PrismaticCoefficientAlgebraMap

noncomputable section

open CategoryTheory AlgebraicTopology
open MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAlgebras
open MathlibExt.AlgebraicGeometry.PrismaticAlgebraBaseChange
open scoped Simplicial

-- In negative degree the extended source is zero, so its component is the zero morphism.
example (A B : Type) [CommRing A] [CommRing B] (f : A →+* B)
    (F : AlgebraDiagram A) (G : AlgebraDiagram B) (c : CoefficientRingMap f F G)
    (M : AlgebraAssembly F) (N : AlgebraAssembly G) (n : ℕ) :
    (coefficientAlgebraMap A B f F G c M N).map.f (.negSucc n) = 0 := by
  let C := (alternatingCofaceMapComplex (ModuleCat.{1} A)).obj (moduleDiagram F)
  have hz := C.isZero_extend_X ComplexShape.embeddingUpNat (Int.negSucc n) (by
    intro i
    change (i : ℤ) ≠ Int.negSucc n
    omega)
  exact hz.eq_of_src _ _

-- After coefficient change, the cup of a scalar and a section is multiplication
-- by the image of that scalar in the target section ring.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
example (A B : Type) [CommRing A] [CommRing B] (f : A →+* B)
    (F : AlgebraDiagram A) (G : AlgebraDiagram B) (c : CoefficientRingMap f F G)
    (M : AlgebraAssembly F) (N : AlgebraAssembly G) (n : ℕ) (a : A) (y : F.obj ⦋n⦌) :
    let φ : F.obj ⦋n⦌ →+* G.obj ⦋n⦌ := (c.map.app ⦋n⦌).hom
    let t := coefficientAlgebraMap
      A B f F G c M N
    (degreeIso G n).hom (t.map.f (n : ℤ)
      (multiply M.multiplication 0 (n : ℤ) (n : ℤ) (zero_add _)
        (M.unit.f 0 (scalarGenerator a)) ((degreeIso F n).inv y))) =
      algebraMap B (G.obj ⦋n⦌) (f a) * φ y := by
  dsimp only
  let t := coefficientAlgebraMap
    A B f F G c M N
  rw [t.product, t.unit, N.left_unit]
  calc
    _ = (f a) • (degreeIso G n).hom (t.map.f (n : ℤ) ((degreeIso F n).inv y)) :=
      (degreeIso G n).hom.hom.map_smul (f a) _
    _ = _ := by
      rw [t.ring_element, Algebra.smul_def]
      rfl
