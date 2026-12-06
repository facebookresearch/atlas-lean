/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeBoundaryGeneratorNotIso

/-!
# Tests: a noninvertible free boundary generator as a base map

The literal generator `freeBoundaryGenerator 0 0 : boundarySource 0 0 ⟶ boundaryTarget 0 0` is not
an isomorphism, so it is not an identity and has no inverse. As a base map `h`, it induces the first
stage map `pushout.map g₁ φ₁ (g₁ ≫ h) φ₁ h 𝟙 𝟙` between the chosen attachments.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

/-- The literal generator is not an isomorphism. -/
example : ¬ IsIso (freeBoundaryGenerator 0 0) := not_isIso_freeBoundaryGenerator_zero_zero

/-- It is not the identity in any presentation: an equation with an identity would make it an
isomorphism. -/
example (e : boundarySource 0 0 = boundaryTarget 0 0) :
    freeBoundaryGenerator 0 0 ≠ eqToHom e := fun hEq =>
  not_isIso_freeBoundaryGenerator_zero_zero (hEq ▸ inferInstance)

/-- The noninvertible generator as the base map of a one-batch attachment, with the induced map of
chosen pushouts and both of its legs. -/
example {ι : Type} (n m : ι → ℕ)
    (g : (∐ fun i => boundarySource (n i) (m i)) ⟶ boundarySource 0 0) :
    pushout.inl g (batchMap n m) ≫
        pushout.map g (batchMap n m) (g ≫ freeBoundaryGenerator 0 0) (batchMap n m)
          (freeBoundaryGenerator 0 0) (𝟙 _) (𝟙 _) (by simp) (by simp) =
      freeBoundaryGenerator 0 0 ≫ pushout.inl (g ≫ freeBoundaryGenerator 0 0) (batchMap n m) :=
  pushout.inl_desc _ _ _
