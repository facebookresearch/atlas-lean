/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermPageThree

/-!
# Naturality of the original d2 transgression

A morphism of the original cohomological spectral sequences gives the
actual coefficient square at (0,1)→(2,0). Native kernel and cokernel maps
retain that same square and their original inclusions and projections.
The construction applies to source and coefficient maps whenever their
actual spectral-sequence morphism has been constructed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {E F : SpectralSequence C integerCohomologicalShape 2} (φ : E ⟶ F)

/-- **Original transgression square.** The actual second-page coefficient
maps commute with the original d2 differential.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermTransgression_naturality :
    (φ.hom 2 (by decide)).f (0, 1) ≫ F.nativeFiveTermTransgression =
      E.nativeFiveTermTransgression ≫ (φ.hom 2 (by decide)).f (2, 0) :=
  (φ.hom 2 (by decide)).comm (0, 1) (2, 0)

/-- **Kernel coefficient of the original square.** The native kernel map
uses the actual two second-page coefficient maps and their transgression square.

Source: derived here. -/
def nativeFiveTermTransgressionKernelMap :
    kernel E.nativeFiveTermTransgression ⟶ kernel F.nativeFiveTermTransgression :=
  kernel.map E.nativeFiveTermTransgression F.nativeFiveTermTransgression
    ((φ.hom 2 (by decide)).f (0, 1)) ((φ.hom 2 (by decide)).f (2, 0))
    φ.nativeFiveTermTransgression_naturality.symm

/-- **Original kernel inclusion characteristic.** Composing the kernel
coefficient with the original inclusion gives the actual source coefficient.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermTransgressionKernelMap_ι :
    φ.nativeFiveTermTransgressionKernelMap ≫ kernel.ι F.nativeFiveTermTransgression =
      kernel.ι E.nativeFiveTermTransgression ≫ (φ.hom 2 (by decide)).f (0, 1) := by
  simp only [nativeFiveTermTransgressionKernelMap, kernel.map, kernel.lift_ι]

/-- **Cokernel coefficient of the original square.** The native cokernel
map retains the actual two second-page coefficients and the same transgression.

Source: derived here. -/
def nativeFiveTermTransgressionCokernelMap :
    cokernel E.nativeFiveTermTransgression ⟶ cokernel F.nativeFiveTermTransgression :=
  cokernel.map E.nativeFiveTermTransgression F.nativeFiveTermTransgression
    ((φ.hom 2 (by decide)).f (0, 1)) ((φ.hom 2 (by decide)).f (2, 0))
    φ.nativeFiveTermTransgression_naturality.symm

/-- **Original cokernel projection characteristic.** The actual target
coefficient followed by the original projection equals the induced quotient map.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermTransgressionCokernelMap_π :
    cokernel.π E.nativeFiveTermTransgression ≫ φ.nativeFiveTermTransgressionCokernelMap =
      (φ.hom 2 (by decide)).f (2, 0) ≫ cokernel.π F.nativeFiveTermTransgression := by
  simp only [nativeFiveTermTransgressionCokernelMap, cokernel.map, cokernel.π_desc]

end CategoryTheory.SpectralSequence
