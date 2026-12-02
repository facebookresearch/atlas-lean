/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicDerivedContracts ProEtaleCohomologyFunctoriality
open WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] HasDerivedCategory.standard

-- Starting on the original sections and traversing the comparison backwards gives the same
-- map as first using the inverse cochain comparison and then applying both actual derived units.
example (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) (K : Cochains R Y) :
    let e := (globalSectionsPushforward R f).comparison
    (sections R Y).rightDerivedFunctorPlusUnit.app K ≫ e.inv.app (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.Plus.Q.mapIso (cochainSectionsPushforward R f K)).inv ≫
        (sections R X).rightDerivedFunctorPlusUnit.app ((pushforward R f).mapCochainComplexPlus.obj K) ≫
        (derivedSections R X).map ((pushforward R f).rightDerivedFunctorPlusUnit.app K) := by
  let c := globalSectionsPushforward R f
  let e := DerivedCategory.Plus.Q.mapIso (cochainSectionsPushforward R f K)
  have h := congrArg (fun z => e.inv ≫ z ≫ (c.comparison.app (DerivedCategory.Plus.Q.obj K)).inv)
    (c.normalized K).symm
  simpa [e, Category.assoc, derivedPushforward, derivedSections, -Functor.mapIso_hom, -Functor.mapIso_inv] using h
