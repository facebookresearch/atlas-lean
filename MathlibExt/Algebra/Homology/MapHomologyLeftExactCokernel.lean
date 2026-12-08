/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MapHomologyLeftExact
public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyLeftExactCokernel

/-!
# Selected boundary-cokernel criteria for actual complex edges

The native degreewise short complex carries the actual incoming boundary
map into cycles. Preservation of that single cokernel, together with
the functor's left exactness, earns the genuine forward complex edge
isomorphism. No global preservation of homology is used.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [CategoryWithHomology C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [CategoryWithHomology D] [HasCokernels D]
  {I : Type uI} (c : ComplexShape I)
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  (K : HomologicalComplex C c) (n : I)
  [PreservesColimit (parallelPair (K.sc n).toCycles 0) F]

/-- Actual preservation of the selected incoming boundary cokernel earns this edge isomorphism. -/
theorem leftExactHomologyEdge_isIso_of_preservesBoundaryCokernel :
    IsIso (leftExactHomologyEdge c F K n) := by
  with_unfolding_all exact CategoryTheory.ShortComplex.leftExactHomologyEdge_isIso_of_preservesBoundaryCokernel
    (K.sc n) F

/-- The earned edge isomorphism retains the original forward edge as its homomorphism. -/
def leftExactHomologyEdgeSelectedIso :
    ((F.mapHomologicalComplex c).obj K).homology n ≅ F.obj (K.homology n) := by
  letI := leftExactHomologyEdge_isIso_of_preservesBoundaryCokernel c F K n
  exact asIso (leftExactHomologyEdge c F K n)

theorem leftExactHomologyEdgeSelectedIso_hom :
    (leftExactHomologyEdgeSelectedIso c F K n).hom = leftExactHomologyEdge c F K n := rfl

end HomologicalComplex
