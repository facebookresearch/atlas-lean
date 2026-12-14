/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstDifferential
public import MathlibExt.Algebra.Homology.SpectralSequence.FirstPageRow

/-!
# The same native first-page row as an integer complex

The existing native term comparisons and signed differential equation
give the whole first-page row comparison. Its objects and differential
come from the same chosen product-tail spectral sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The actual native E₁ row, retaining its original signed d₁. -/
def dualResolutionTailFirstPageRowIso (q : ℤ) :
    K.dualResolutionTailSpectralSequence.firstPageRow q ≅
      K.dualResolutionSignedHorizontalHomologyComplex q :=
  HomologicalComplex.isoOfComponents (fun p => K.dualResolutionTailE1TermIso p q)
    (fun p p' hp => by
      obtain rfl : p + 1 = p' := hp
      exact (K.dualResolutionTailE1TermIso_d p q).symm)

/-- Untwisting the existing all-integer phase gives the actual
unmodified horizontal column-homology complex. -/
def dualResolutionTailFirstPageRowUntwistedIso (q : ℤ) :
    K.dualResolutionTailSpectralSequence.firstPageRow q ≅
      K.dualResolutionHorizontalHomologyComplex q :=
  K.dualResolutionTailFirstPageRowIso q ≪≫
    (K.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistIso q

end HomologicalComplex₂
