/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletionNativeRestrictionSquare
import Batteries.Tactic.Lint

/-! # The inverse restriction square on underlying sheaves -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open AffinoidTorsorAlgebraizationModels MeromorphicCompletionRefinements MeromorphicHeckeModels
open WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

-- Forgetting the inverse equivariant comparison also recovers the native inverse.
example (p : ℕ) [Fact p.Prime] (E : Type) [Field E] {X D : ESpace p E}
    (d : D ⟶ X) (U : Puncture p E d) (Q Q' : PoleChart p E d U)
    (r : PoleRefinement p E d U Q Q') (R : CoefficientRefinement p E d U Q Q' r)
    (G : Over (Spec (.of E))) [GrpObj G]
    (V : FpqcPreservesTorsors E G (positiveSchemeMap p E d U Q Q' r R))
    (N : FormalTorsors p E G d U Q) :
    ((nativeRestrictionSquare p E d U Q Q' r R G V).comparison.app N).inv.val =
      (restrictionSheafSquare p E d U Q Q' r R G V N).inv := by
  let S := nativeRestrictionSquare p E d U Q Q' r R G V
  have h : (forgetAction _ _).mapIso (S.comparison.app N) =
      restrictionSheafSquare p E d U Q Q' r R G V N := Iso.ext (S.underlying N)
  exact congrArg Iso.inv h

#print axioms WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion.nativeRestrictionSquare
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletionNativeRestrictionSquare
