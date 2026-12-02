/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ConstantGlobalSectionsOfSection
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeGlobalSections

/-! Tests for `MathlibExt.AlgebraicGeometry.ConstantGlobalSectionsOfSection`. -/

open AlgebraicGeometry CategoryTheory MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace ConstantGlobalSectionsOfSectionTest

#check @HasConstantGlobalSections.of_section

/-- The projective scheme of a Weierstrass curve over any field has only constant global
functions. -/
example {K : Type} [Field K] (W : WeierstrassCurve K) :
    HasConstantGlobalSections W.projectiveSchemeToSpec :=
  HasConstantGlobalSections.of_section _ W.zeroSection W.zeroSection_projectiveSchemeToSpec

/-- In particular `H⁰(E, 𝒪_E)` is one-dimensional for an elliptic curve `E` over `ℚ`. -/
example (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Module.finrank ℚ (cohomology E.projectiveSchemeToSpec (structureModule _) 0) = 1 :=
  have := HasConstantGlobalSections.of_section _ E.zeroSection E.zeroSection_projectiveSchemeToSpec
  finrank_cohomology_zero_structureModule _

end ConstantGlobalSectionsOfSectionTest
