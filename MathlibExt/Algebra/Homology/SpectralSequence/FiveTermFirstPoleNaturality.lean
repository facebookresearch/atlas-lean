/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermPageThree

/-!
# Naturality of the first five-term pole

At \((1,0)\), first-quadrant support kills every incoming and outgoing
differential from the initial page. The existing infinity comparison is
therefore determined by its original projection to the initial page.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {E F : SpectralSequence C integerCohomologicalShape 2}

/-- **First five-term pole coefficient square.** The original
infinity-to-initial-page comparison at \((1,0)\) commutes with the
same spectral-sequence morphism, under first-quadrant support.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermFirstPoleInfinityIso_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    nativeInfinityMap φ (1, 0) ≫ (F.nativeFiveTermFirstPoleInfinityIso hNegF hLowF).hom =
      (E.nativeFiveTermFirstPoleInfinityIso hNegE hLowE).hom ≫
        (φ.hom 2 (by decide)).f (1, 0) := by
  apply (cancel_epi (nativeInfinityPageProjection E (1, 0))).mp
  simp only [Category.assoc, nativeInfinityPageProjection_map_assoc,
    nativeFiveTermFirstPoleInfinityIso, nativeInfinityIsoOfZeroDifferentials_projection,
    nativeInfinityIsoOfZeroDifferentials_projection_assoc, nativeInfinityCyclesMap_arrow]

end CategoryTheory.SpectralSequence
