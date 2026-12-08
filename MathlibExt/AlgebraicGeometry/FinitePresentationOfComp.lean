/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicGeometry_locallyOfFinitePresentation_of_comp_of_locallyOfFiniteType.lean`
and
`P2M/Sol/S_AlgebraicGeometry_locallyOfFinitePresentation_of_comp_of_locallyOfFiniteType.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.FiniteType

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- If a composite of scheme morphisms is locally of finite presentation and
the second morphism is locally of finite type, then the first morphism is
locally of finite presentation. -/
public theorem locallyOfFinitePresentation_of_comp_of_locallyOfFiniteType
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : LocallyOfFinitePresentation (f ≫ g))
    (hg : LocallyOfFiniteType g) : LocallyOfFinitePresentation f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left]
  intro x
  obtain ⟨U, hU, hgx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (g (f x)))
  obtain ⟨V, hV, hfx, eV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show f x ∈ g ⁻¹ᵁ U from hgx)
  obtain ⟨W, hW, hx, eW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ f ⁻¹ᵁ V from hfx)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hx, eW, ?_⟩
  have hfg := HasRingHomProperty.appLE @LocallyOfFinitePresentation (f ≫ g) h
    ⟨U, hU⟩ ⟨W, hW⟩ (eW.trans (f.preimage_mono eV))
  rw [← Scheme.Hom.appLE_comp_appLE f g U V W eV eW, CommRingCat.hom_comp] at hfg
  exact RingHom.FinitePresentation.of_comp_finiteType _ hfg
    (HasRingHomProperty.appLE @LocallyOfFiniteType g hg ⟨U, hU⟩ ⟨V, hV⟩ eV)

end AlgebraicGeometry
