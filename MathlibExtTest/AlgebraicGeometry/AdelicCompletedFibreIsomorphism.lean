/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdelicCompletedFibreIsomorphism

/-! # Tests for completed-fibre isomorphisms at an adelic place -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.AdelicCompletionEvaluations (Point)
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics (placeSection)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres (CompletedResidue evaluateSection)
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations (allPlaceIso)

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.AdelicCompletedFibreIsomorphism

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  {L M : X.left.Modules} (e : L ≅ M) (U : X.left.Opens) (s : Γ(L, U))
  (v : A.places) (p : Point (A := A) (X := X) v) (hp : placeProjection A X v p.schemePoint ∈ U)

-- The scalar may come from the completed residue field, not the original local ring.
example (c : CompletedResidue (A.completion v) (placeScheme A X v) p) :
    (allPlaceIso A X L M e).map v p
        (c • evaluateSection _ _ _ (placeSection U s v) p hp) =
      c • evaluateSection _ _ _ (placeSection U (e.hom.app U s) v) p hp := by
  rw [map_smul, (allPlaceIso A X L M e).normalized]

-- The inverse takes the evaluated pullback of the image section to the original value.
example : ((allPlaceIso A X L M e).map v p).symm
      (evaluateSection _ _ _ (placeSection U (e.hom.app U s) v) p hp) =
    evaluateSection _ _ _ (placeSection U s v) p hp := by
  rw [← (allPlaceIso A X L M e).normalized U s v p hp, LinearEquiv.symm_apply_apply]

end MathlibExtTest.AlgebraicGeometry.AdelicCompletedFibreIsomorphism
