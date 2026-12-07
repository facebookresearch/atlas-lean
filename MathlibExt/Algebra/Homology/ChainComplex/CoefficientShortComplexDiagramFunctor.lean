/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.CoefficientSequences
public import MathlibExt.Algebra.Homology.ShortComplex.NativeConeTriangleFunctor

/-!
# Short-complex diagrams with ground coefficients

The existing tensor short-complex functor and its actual short-complex
transformations assemble into a functor on diagrams. This gives simultaneous
short-complex and coefficient change using the existing tensor action.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ChainComplex

variable (R : Type u) [CommRing R]

/-- The existing coefficient short-complex construction, now functorial in
the original short-complex diagram as well as its coefficient module. -/
def coefficientShortComplexDiagramFunctor :
    ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ) ⥤
      (ModuleCat.{v} R ⥤ ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ)) where
  obj S := coefficientShortComplexFunctor R S
  map {S T} φ := coefficientShortComplexNatTrans R S φ
  map_id S := coefficientShortComplexNatTrans_id R S
  map_comp {S T U} φ ψ := coefficientShortComplexNatTrans_comp R S φ ψ

/-- Its actual coefficient component is the native tensor functor on the
original short-complex map. -/
theorem coefficientShortComplexDiagramFunctor_map_app
    {S T : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)}
    (φ : S ⟶ T) (M : ModuleCat.{v} R) :
    ((coefficientShortComplexDiagramFunctor.{u, v, w} R).map φ).app M =
      (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapShortComplex.map φ := rfl

/-- The two genuine changes commute before taking any homology. -/
@[reassoc]
theorem coefficientShortComplexDiagramFunctor_interchange
    {S T : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)}
    (φ : S ⟶ T) {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ((coefficientShortComplexDiagramFunctor.{u, v, w} R).obj S).map f ≫
        ((coefficientShortComplexDiagramFunctor.{u, v, w} R).map φ).app N =
      ((coefficientShortComplexDiagramFunctor.{u, v, w} R).map φ).app M ≫
        ((coefficientShortComplexDiagramFunctor.{u, v, w} R).obj T).map f :=
  ((coefficientShortComplexDiagramFunctor.{u, v, w} R).map φ).naturality f

/-- The actual coefficient short complex followed by the native cochain
embedding and native cone triangle, functorially in the original diagram. -/
def coefficientConeTriangleDiagramFunctor :
    ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ) ⥤
      (ModuleCat.{v} R ⥤
        Triangle (HomotopyCategory (ModuleCat.{max v w} R) (.up ℤ))) where
  obj S := coefficientShortComplexFunctor R S ⋙
    (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max v w} R)).mapShortComplex ⋙
      ShortComplex.nativeConeTriangleFunctor (ModuleCat.{max v w} R)
  map {S T} φ := whiskerRight
    (whiskerRight (coefficientShortComplexNatTrans R S φ)
      (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max v w} R)).mapShortComplex)
    (ShortComplex.nativeConeTriangleFunctor (ModuleCat.{max v w} R))
  map_id S := by
    rw [coefficientShortComplexNatTrans_id, whiskerRight_id, whiskerRight_id]
  map_comp {S T U} φ ψ := by
    rw [coefficientShortComplexNatTrans_comp, whiskerRight_comp, whiskerRight_comp]

end ChainComplex
