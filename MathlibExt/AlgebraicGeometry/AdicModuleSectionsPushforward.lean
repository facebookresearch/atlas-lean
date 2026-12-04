/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

/-!
# Global sections of the direct image of a pro-étale module

For a morphism `p : X ⟶ Y`, forgetting the variable ring action lets us use the global-sections
comparison `AdicDerivedContracts.sectionsPushforward` for sheaves of coefficient modules.
Its forward component is restriction along the inverse terminal-object isomorphism.
-/

@[expose] public noncomputable section
namespace MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward

open _root_.CategoryTheory _root_.AlgebraicGeometry
open ContinuousAdicRingModules AdicRingedSiteOperations AdicDerivedCompactSupports

/-- The global-sections comparison for direct image, obtained by whiskering
`AdicDerivedContracts.sectionsPushforward E p` by the forgetful functor `underlying E X`.
On each module its forward map is restriction along `(baseChangeTerminalIso p).inv`. -/
@[instance_reducible]
def sectionsPushforwardNormalization (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (p : X ⟶ Y) [ModuleInjectives E] :
    SectionsPushforwardNormalization E p := by
  let e := ((_root_.CategoryTheory.Functor.whiskeringLeft _ _ _).obj (underlying E X)).mapIso
    (AdicDerivedContracts.sectionsPushforward E p)
  exact
    { ordinary := e
      sections_normalization := fun _ _ => rfl }

end MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward
