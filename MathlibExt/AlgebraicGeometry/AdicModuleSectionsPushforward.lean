/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

/-! # Global sections of the direct image of a pro-étale module -/

public noncomputable section
namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry ContinuousAdicRingModules AdicRingedSiteOperations
open AdicDerivedCompactSupports

/-- Global sections of a direct image are global sections. -/
@[instance_reducible]
public def sectionsPushforwardNormalization (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (p : X ⟶ Y) [ModuleInjectives E] :
    SectionsPushforwardNormalization E p := by
  let e := ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj (underlying E X)).mapIso
    (AdicDerivedContracts.sectionsPushforward E p)
  exact
    { ordinary := e
      sections_normalization := fun _ _ => rfl }

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted
