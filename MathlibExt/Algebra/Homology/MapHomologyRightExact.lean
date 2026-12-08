/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyRightExactKernel
public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyRightExactComposition
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Additive

/-!
# Right-exact homology comparisons for complexes of any shape

The selected boundary cokernel at n gives F(Hⁿ(K)) → Hⁿ(F(K)). The
degree, complex shape, and native homology object are unchanged. The
comparison is natural in complex maps and functor transformations. Its
isomorphism criterion concerns the selected native cycle kernel, rather
than global exactness of F.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [CategoryWithHomology D]
  {I : Type uI} (c : ComplexShape I) (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (K : HomologicalComplex C c) (n : I)
  [PreservesColimit (parallelPair (K.sc n).f 0) F]

/-- Native short-complex lifting supplies the comparison without a cycle-kernel hypothesis. -/
def rightExactHomologyEdge :
    F.obj (K.homology n) ⟶ ((F.mapHomologicalComplex c).obj K).homology n := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge F (K.sc n)

/-- The actual homology inclusion determines the degreewise comparison. -/
theorem rightExactHomologyEdge_characteristic :
    rightExactHomologyEdge c F K n ≫ ((F.mapHomologicalComplex c).obj K).homologyι n =
      F.map (K.homologyι n) ≫ ShortComplex.CokernelEdge.opcyclesComparison F (K.sc n) := by
  with_unfolding_all exact ShortComplex.CokernelEdge.characteristic F (K.sc n)

/-- The selected comparison is natural in the original complex. -/
theorem rightExactHomologyEdge_map_naturality
    (L : HomologicalComplex C c) [PreservesColimit (parallelPair (L.sc n).f 0) F] (φ : K ⟶ L) :
    F.map (homologyMap φ n) ≫ rightExactHomologyEdge c F L n =
      rightExactHomologyEdge c F K n ≫ homologyMap ((F.mapHomologicalComplex c).map φ) n := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_map_naturality F (K.sc n) (L.sc n)
    ((shortComplexFunctor C c n).map φ)

/-- The selected comparison is natural in a transformation of the functor. -/
theorem rightExactHomologyEdge_naturality
    (G : C ⥤ D) [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (K.sc n).f 0) G] (τ : F ⟶ G) :
    τ.app (K.homology n) ≫ rightExactHomologyEdge c G K n =
      rightExactHomologyEdge c F K n ≫ homologyMap ((τ.mapHomologicalComplex c).app K) n := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_naturality F (K.sc n) G τ

/-- Monomorphy is controlled by the actual mapped homology inclusion. -/
theorem rightExactHomologyEdge_mono_iff :
    Mono (rightExactHomologyEdge c F K n) ↔ Mono (F.map (K.homologyι n)) := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_mono_iff F (K.sc n)

/-- Native kernel comparison is the precise obstruction to invertibility. -/
theorem rightExactHomologyEdge_isIso_iff_kernelComparison [HasKernels C] [HasKernels D] :
    IsIso (rightExactHomologyEdge c F K n) ↔
      IsIso (kernelComparison (K.sc n).fromOpcycles F) := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_isIso_iff_kernelComparison F (K.sc n)

/-- Preservation of the single actual cycle kernel is necessary and sufficient. -/
theorem rightExactHomologyEdge_isIso_iff_preservesCycleKernel [HasKernels C] [HasKernels D] :
    IsIso (rightExactHomologyEdge c F K n) ↔
      PreservesLimit (parallelPair (K.sc n).fromOpcycles 0) F := by
  with_unfolding_all exact ShortComplex.CokernelEdge.edge_isIso_iff_preservesCycleKernel F (K.sc n)

end HomologicalComplex
