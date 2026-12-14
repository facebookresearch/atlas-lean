/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

/-! Tests for the general linear group scheme and its point realization. -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

noncomputable section

/-- The realization exists over the integers, also for the empty index set. -/
example : PointRealization ℤ 2 := generalLinearPointRealization ℤ 2
example : PointRealization ℤ 0 := generalLinearPointRealization ℤ 0

/-- The point defined by an invertible matrix has that matrix. -/
example (T : Over (Spec (.of ℤ))) (M : GL (Fin 2) Γ(T.left, ⊤)) :
    pointGL (homOfGL T M) = M :=
  (representableBy (B := ℤ) (n := 2)).homEquiv.apply_symm_apply M

/-- A point is the point defined by its matrix. -/
example (T : Over (Spec (.of ℤ))) (g : T ⟶ scheme ℤ 2) : homOfGL T (pointGL g) = g :=
  (representableBy (B := ℤ) (n := 2)).homEquiv.symm_apply_apply g

/-- Entry `(i, j)` of the matrix of a point is the image of the coordinate `X(i, j)`. -/
example (T : Over (Spec (.of ℤ))) (g : T ⟶ scheme ℤ 2) (i j : Fin 2) :
    (pointGL g : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) i j =
      globalSectionsMap g.left
        (algebraMap (MvPolynomial (Fin 2 × Fin 2) ℤ) (CoordinateRing ℤ 2) (MvPolynomial.X (i, j))) :=
  rfl

/-- The group law on points is matrix multiplication. -/
example (T : Over (Spec (.of ℤ))) (g h : T ⟶ scheme ℤ 2) :
    letI := (generalLinearPointRealization ℤ 2).group
    pointGL (g * h) = pointGL g * pointGL h :=
  letI := (generalLinearPointRealization ℤ 2).group
  map_mul (((yonedaGrpObjIsoOfRepresentableBy (scheme ℤ 2) (globalLinearGroups ℤ 2)
    representableBy).hom.app (op T)).hom) g h

/-- On an algebra, the realization reads off the coordinates of a point. -/
example (A : CommAlgCat.{0} ℤ) (g : (testSchemes ℤ).obj (op A) ⟶ scheme ℤ 2) (i j : Fin 2) :
    letI := (generalLinearPointRealization ℤ 2).group
    ((show GL (Fin 2) A from ((generalLinearPointRealization ℤ 2).points.hom.app A).hom g) :
      Matrix (Fin 2) (Fin 2) A) i j =
      (Spec.preimage g.left).hom
        (algebraMap (MvPolynomial (Fin 2 × Fin 2) ℤ) (CoordinateRing ℤ 2) (MvPolynomial.X (i, j))) :=
  (generalLinearPointRealization ℤ 2).coordinates A g i j

end
