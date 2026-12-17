/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/


module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# Finite quotients and first layers of actual product-resolution tails

The finite windows are cokernels of the original nested-tail inclusions.
Their adjacent-tail maps retain both quotient projections. The original
first-layer sequence is short exact by the public cokernel-triangle
construction. No infinite-window or stabilization assertion is made.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The actual finite quotient of two original product tails. The
entire integer resolution interval and original inclusion map are retained. -/
def dualResolutionFiniteTailQuotient (p r : ℤ) (hr : 0 ≤ r) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailMap p (p + r) (by omega))

/-- The original adjacent-tail inclusion induces the actual map
between equal-length physical quotient intervals. The later endpoint
map is retained, rather than identifying the two finite intervals. -/
def dualResolutionFiniteQuotientAdjacentTailMap (p r : ℤ) (hr : 0 ≤ r) :
    K.dualResolutionFiniteTailQuotient (p + 1) r hr ⟶
      K.dualResolutionFiniteTailQuotient p r hr :=
  cokernel.map (K.dualResolutionTailMap (p + 1) (p + 1 + r) (by omega))
    (K.dualResolutionTailMap p (p + r) (by omega))
    (K.dualResolutionTailMap (p + r) (p + 1 + r) (by omega))
    (K.dualResolutionTailMap p (p + 1) (by omega)) (by
      rw [K.dualResolutionTailMap_comp p (p + 1) (p + 1 + r) (by omega) (by omega),
        K.dualResolutionTailMap_comp p (p + r) (p + 1 + r) (by omega) (by omega)])

/-- The adjacent-tail quotient map retains both actual physical
quotient projections and the original tail inclusion. -/
@[reassoc]
theorem dualResolutionFiniteQuotientAdjacentTailMap_π (p r : ℤ) (hr : 0 ≤ r) :
    cokernel.π (K.dualResolutionTailMap (p + 1) (p + 1 + r) (by omega)) ≫
        K.dualResolutionFiniteQuotientAdjacentTailMap p r hr =
      K.dualResolutionTailMap p (p + 1) (by omega) ≫
        cokernel.π (K.dualResolutionTailMap p (p + r) (by omega)) := by
  dsimp only [dualResolutionFiniteQuotientAdjacentTailMap, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- The actual finite first-layer sequence at an arbitrary later cut:
the higher-tail quotient maps to the lower-tail quotient and then to the
same physical first layer. -/
def dualResolutionTailFirstLayerFiniteShortComplex (p b : ℤ) (hpb : p + 1 ≤ b) :
    CategoryTheory.ShortComplex (CochainComplex D ℤ) :=
  CategoryTheory.Abelian.cokernelTriangleSequence
    (K.dualResolutionTailMap (p + 1) b hpb)
    (K.dualResolutionTailMap p (p + 1) (by omega))
    (K.dualResolutionTailMap p b (by omega))
    (K.dualResolutionTailMap_comp p (p + 1) b (by omega) hpb)

theorem dualResolutionTailFirstLayerFiniteShortComplex_shortExact (p b : ℤ)
    (hpb : p + 1 ≤ b) :
    (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).ShortExact :=
  CategoryTheory.Abelian.cokernelTriangleSequence_shortExact _ _ _ _

end HomologicalComplex₂
