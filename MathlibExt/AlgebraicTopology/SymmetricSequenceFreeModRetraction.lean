/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSequenceSphereAugmentation

/-!
# A retraction of the free sphere-module unit

For a symmetric sequence `X`, the unit `freeModι S X = (λ_ X).inv ≫ η ▷ X : X ⟶ S ⊗ X` of the free
module over the sphere `S` has the retraction `ε ▷ X ≫ (λ_ X).hom : S ⊗ X ⟶ X`
(`SymmetricSpectrum.freeModιRetraction`), built from the augmentation
`ε = SymmetricSequence.sphereAugmentation`, the left unitor and the whiskering by `X`
(`SymmetricSpectrum.freeModι_retraction`). The unit is therefore a split monomorphism, also in each
level, and the retraction is natural in `X` (`SymmetricSpectrum.freeModιRetraction_naturality`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

/-- The retraction `S ⊗ X ⟶ X` of the free sphere-module unit. -/
def freeModιRetraction (X : SymmetricSequence.{0}) : SymmetricSequence.sphere ⊗ X ⟶ X :=
  SymmetricSequence.sphereAugmentation ▷ X ≫ (λ_ X).hom

/-- The retraction is a left inverse of the free sphere-module unit. -/
theorem freeModι_retraction (X : SymmetricSequence.{0}) :
    freeModι SymmetricSequence.sphere X ≫ freeModιRetraction X = 𝟙 X := by
  rw [freeModι_def, freeModιRetraction, Category.assoc, ← comp_whiskerRight_assoc,
    SymmetricSequence.one_sphereAugmentation, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The free sphere-module unit is a split monomorphism. -/
instance (X : SymmetricSequence.{0}) : IsSplitMono (freeModι SymmetricSequence.sphere X) :=
  IsSplitMono.mk' ⟨freeModιRetraction X, freeModι_retraction X⟩

/-- The retraction holds in every level. -/
theorem freeModι_retraction_app (X : SymmetricSequence.{0}) (d : FiniteBijection) :
    (freeModι SymmetricSequence.sphere X).natTrans.app d ≫
        (freeModιRetraction X).natTrans.app d = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← DayFunctor.comp_natTrans, freeModι_retraction,
    DayFunctor.id_natTrans, NatTrans.id_app]

/-- The retraction is natural in the symmetric sequence. -/
theorem freeModιRetraction_naturality {X Y : SymmetricSequence.{0}} (g : X ⟶ Y) :
    SymmetricSequence.sphere ◁ g ≫ freeModιRetraction Y = freeModιRetraction X ≫ g := by
  rw [freeModιRetraction, freeModιRetraction, whisker_exchange_assoc, leftUnitor_naturality,
    Category.assoc]

end MathlibExt.SpectraSource.SymmetricSpectrum
