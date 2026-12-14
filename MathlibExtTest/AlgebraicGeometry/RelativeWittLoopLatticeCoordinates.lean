/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

/-! Tests for `loopLatticeCoordinates` and the natural orbit map of loops. -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

noncomputable section

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B) (n : ℕ)
  (D : ScalarExtension p k B pi n) (P : PointRealization B n) (A : MatrixAction p k B pi n D)

/-- Every coefficient datum gives the orbit coordinates. -/
example (C : CoefficientData p k B pi) : OrbitCoordinates p k B pi n P D A :=
  loopLatticeCoordinates p k B pi n D P A C

/-- The orbit map sends a loop to its matrix-translated standard lattice. -/
example (C : CoefficientData p k B pi) (R : PerfectAlgebra p k)
    (g : (loopPresheaf p k B pi n P).obj R) :
    ((loopLatticeCoordinates p k B pi n D P A C).map.app R g).down =
      A.act R (loopMatrix p k B pi n P R g.down) (A.standard R) :=
  rfl

/-- Loop matrices are natural in the perfect algebra. -/
example {R S : PerfectAlgebra p k} (f : R ⟶ S) (g : LoopPoints p k B pi n P R) :
    loopMatrix p k B pi n P S
        (letI := P.group; (MathlibExt.AlgebraicGeometry.RelativeWittLoopTests.loops p k B pi
          (scheme B n)).map f g) =
      Matrix.GeneralLinearGroup.map (rationalMap p k B pi f) (loopMatrix p k B pi n P R g) :=
  loopMatrix_map p k B pi n P f g

end
