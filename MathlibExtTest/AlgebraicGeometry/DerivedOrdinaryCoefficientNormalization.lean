/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedOrdinaryCoefficientNormalization

/-! Tests for `classical_ordinary_coefficient_source`. -/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

noncomputable section

/-- The normalization exists over `ℤ` and over `ℚ`. -/
example (N : ShuffleAlgebraFunctor ℤ) (A : CommAlgCat.{0} ℤ) : OrdinaryCoefficientSource N A :=
  classical_ordinary_coefficient_source ℤ N A

example (N : ShuffleAlgebraFunctor ℚ) (A : CommAlgCat.{0} ℚ) : OrdinaryCoefficientSource N A :=
  classical_ordinary_coefficient_source ℚ N A

/-- The degree-zero identification is the Moore coefficient map. -/
example (k : Type) [CommRing k] (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{0} k)
    (a : (N.functor.obj (ordinaryAlgebras.obj A)).X.X 0) :
    (classical_ordinary_coefficient_source k N A).degreeZero a =
      coefficient (ordinaryAlgebras.obj A) 0
        (((N.model (ordinaryAlgebras.obj A)).complexIso.hom.f 0).hom a) :=
  (classical_ordinary_coefficient_source k N A).degreeZero_eq a

/-- The normalized complex vanishes in degrees `1` and `-1`. -/
example (k : Type) [CommRing k] (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{0} k) :
    IsZero ((N.functor.obj (ordinaryAlgebras.obj A)).X.X 1) ∧
      IsZero ((N.functor.obj (ordinaryAlgebras.obj A)).X.X (-1)) :=
  ⟨(classical_ordinary_coefficient_source k N A).otherDegrees 1 (by decide),
    (classical_ordinary_coefficient_source k N A).otherDegrees (-1) (by decide)⟩

end
