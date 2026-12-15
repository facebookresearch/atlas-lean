/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConstantDifference
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTerm

/-!
# Compatible quotient lifting for an actual constant-kernel tower row

The computed zero constant lim-one object is the target of the ORIGINAL
raw six-term connecting map. That map is therefore zero, and native raw
six-term exactness proves the ordinary limit projection is epi. The short
exact row is the mathematical input; constant lim-one vanishing, connecting
vanishing and limit epimorphism are conclusions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
    (B : C) {A Z : ℕᵒᵖ ⥤ C}
    (f : (Functor.const ℕᵒᵖ).obj B ⟶ A) (g : A ⟶ Z) (w : f ≫ g = 0)

/-- The ORIGINAL raw connecting map vanishes by its computed constant lim-one target. -/
theorem constantKernelRoosConnecting_zero
    (hS : (ShortComplex.mk f g w).ShortExact) :
    sequentialRoosConnecting (ShortComplex.mk f g w) hS = 0 :=
  (sequentialLimOne_const_isZero B).eq_of_tgt _ _

/-- The actual constant-kernel short exact row has an epi quotient projection on limits. -/
theorem epi_limMap_of_constantKernel
    (hS : (ShortComplex.mk f g w).ShortExact) : Epi (limMap g) := by
  exact (sequentialLimitConnectingShortComplex_exact (ShortComplex.mk f g w) hS).epi_f_iff.2
    (constantKernelRoosConnecting_zero C B f g w hS)

end CategoryTheory.Limits
