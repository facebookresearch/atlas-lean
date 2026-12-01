/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisConjugationTorsorClass

/-! Tests for `MathlibExt.AlgebraicGeometry.GaloisConjugationTorsorClass`. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace GaloisConjugationTorsorClassTest

#check @multiplicationClass
#check @galoisSchemeOperator_multiplicationClass

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))
  (n : ℤ) [HasExt.{2} (Coefficients (geometricFibre A.model K))]

/-- For the identity of `K`, the action `s` is trivial, and the class is unchanged by its
pullback along `α = id`. -/
example (H : MultiplicationGaloisCovering K A n) :
    constantCohomologyPullback (galoisSchemeIso A.model K 1).hom (torsionModule K A n) 1
        (multiplicationClass K A n H) =
      (multiplicationClass K A n H).comp (Abelian.Ext.mk₀
        ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
          (torsionModuleIso K A n 1).inv)) (zero_add 1) :=
  galoisSchemeOperator_multiplicationClass K A n 1 H

end GaloisConjugationTorsorClassTest
