/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits

/-! # Split restriction at the endpoints of a DG mapping frame -/

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
open scoped Simplicial

universe u

-- At either endpoint of the actual interval, the inverse has the prescribed cochain map,
-- not just some component inverse between the same two complexes.
example {k : Type u} [CommRing k] {T : DGCat k} (F : DGFrame k (oppositeCategory T))
    {N : ShuffleAlgebraFunctor k} (A : SAlg k) (B : FrameEnvelopeRetraction F (N := N) A)
    (i : Fin 2) (S : RestrictionModel (B.endpoint i).functor)
    (R : RestrictionModel B.retraction.functor)
    (M : RightModule k (frameEnvelope F (N := N) A ⦋0⦌))
    (x : (frameEnvelope F (N := N) A ⦋0⦌)ᵒᵖ) :
    let I := native_restriction_composite_identity k _ _ _ _ (B.commutes i) S R
    moduleComponent (I.iso M).inv x =
      eqToHom (restrictionCompositeValueEq _ _ (B.commutes i) S R M x).symm := by
  intro I
  have e : (moduleEvaluationFunctor x).mapIso (I.iso M) =
      eqToIso (restrictionCompositeValueEq _ _ (B.commutes i) S R M x) :=
    Iso.ext (I.component_eq M x)
  exact congrArg Iso.inv e
