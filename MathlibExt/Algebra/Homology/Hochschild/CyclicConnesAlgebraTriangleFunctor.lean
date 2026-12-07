/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesAlgebraCoefficientFunctor
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientTriangleFunctor
public import MathlibExt.Algebra.Homology.ChainComplex.CoefficientShortComplexDiagramFunctor
public import MathlibExt.CategoryTheory.Triangulated.FunctorBoundaryWindow
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Algebra and coefficient naturality of native SBI triangles

The two actual cyclic-model short-complex functors, followed by the existing
ground-coefficient and cone functors, give functors of both input variables.
The original forward and reverse chain maps give natural triangle maps.
The forward map's actual homotopies earn its triangle-functor isomorphism.
Native homological boundary windows preserve that comparison and its inverse.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex₂

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k]
local notation "C" => ModuleCat.{max u v} k
local notation "E" => ModuleCat.{max u v w} k
local notation "Q" => HomotopyCategory.quotient E (.up ℤ)
local notation "Ext" => ComplexShape.embeddingDownNat.extendFunctor E
local notation "G" => ChainComplex.coefficientConeTriangleDiagramFunctor.{u, max u w, max u v} k
local notation "H" => HomotopyCategory.homologyFunctor E (.up ℤ) 0

/-- The original two-column inclusion/cokernel sequence as an actual algebra functor. -/
def alternatingSequenceAlgebraFunctor :
    AlgCat.{v} k ⥤ ShortComplex (ChainComplex C ℕ) :=
  Researcher.alternatingBicomplexAlgebraFunctor k ⋙
    partialTotalCokernelShortComplexFunctor (A := C) 1

/-- The corresponding regular Connes inclusion/cokernel algebra functor. -/
def regularSequenceAlgebraFunctor :
    AlgCat.{v} k ⥤ ShortComplex (ChainComplex C ℕ) :=
  Researcher.regularMixedBaseAlgebraFunctor k ⋙
    MixedComplex.connesBicomplexFunctor ⋙
      partialTotalCokernelShortComplexFunctor (A := C) 0

/-- The original forward prefix/full/tail comparison is a natural transformation. -/
def sequenceAlgebraTransformation :
    alternatingSequenceAlgebraFunctor k ⟶ regularSequenceAlgebraFunctor k where
  app A := sequenceComparison k A
  naturality _ _ f := sequenceComparison_algebra_naturality k f.hom

/-- The actual reverse prefix/full/tail comparison is natural on the same algebra category. -/
def reverseSequenceAlgebraTransformation :
    regularSequenceAlgebraFunctor k ⟶ alternatingSequenceAlgebraFunctor k where
  app A := reverseSequenceComparison k A
  naturality _ _ f := reverseSequenceComparison_algebra_naturality k _ f.hom

/-- The actual original SBI triangle, functorial in both algebra and coefficient module. -/
def alternatingAlgebraTriangleFunctor :
    AlgCat.{v} k ⥤
      (ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory E (.up ℤ))) :=
  alternatingSequenceAlgebraFunctor k ⋙ G

/-- The actual regular Connes SBI triangle functor in the same two input variables. -/
def regularAlgebraTriangleFunctor :
    AlgCat.{v} k ⥤
      (ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory E (.up ℤ))) :=
  regularSequenceAlgebraFunctor k ⋙ G

/-- Both original reverse chain-map legs give the actual reverse native cone map,
functorially in algebra and arbitrary ground coefficients. -/
def reverseAlgebraTriangleTransformation :
    regularAlgebraTriangleFunctor k ⟶ alternatingAlgebraTriangleFunctor k :=
  whiskerRight (reverseSequenceAlgebraTransformation k) G

/-- The original forward triangle comparison is a natural isomorphism in both variables.
Its component is the previously earned coefficient triangle isomorphism. -/
def algebraCoefficientTriangleComparison :
    alternatingAlgebraTriangleFunctor.{u, v, w} k ≅
      regularAlgebraTriangleFunctor.{u, v, w} k :=
  NatIso.ofComponents (fun A => coefficientTriangleComparison.{u, v, w} k A)
    (by
      intro A B f
      change G.map (alternatingSequenceAlgebraMap k f.hom) ≫
          G.map (sequenceComparison k B) =
        G.map (sequenceComparison k A) ≫ G.map (regularSequenceAlgebraMap k f.hom)
      simpa only [Functor.map_comp] using congrArg G.map
        (sequenceComparison_algebra_naturality k f.hom))

/-- The actual alternating triangles on simultaneous algebra/coefficient input pairs. -/
def simultaneousAlternatingTriangleFunctor :
    AlgCat.{v} k × ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory E (.up ℤ)) :=
  Functor.uncurry.obj (alternatingAlgebraTriangleFunctor.{u, v, w} k)

/-- The corresponding regular triangles on the identical input category. -/
def simultaneousRegularTriangleFunctor :
    AlgCat.{v} k × ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory E (.up ℤ)) :=
  Functor.uncurry.obj (regularAlgebraTriangleFunctor.{u, v, w} k)

/-- The earned triangle comparison, with simultaneous coefficient/algebra naturality. -/
def simultaneousTriangleComparison :
    simultaneousAlternatingTriangleFunctor.{u, v, w} k ≅
      simultaneousRegularTriangleFunctor.{u, v, w} k :=
  Functor.uncurry.mapIso (algebraCoefficientTriangleComparison.{u, v, w} k)

/-- The actual reverse cone map's first leg is the original coefficient reverse prefix map. -/
theorem reverseAlgebraTriangleTransformation_hom₁
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k) :
    (((reverseAlgebraTriangleTransformation.{u, v, w} k).app A).app M).hom₁ =
      Q.map (Ext.map (((reverseCoefficientSequenceComparison k A).app M).τ₁)) := rfl

/-- Its second leg is the original coefficient reverse full map. -/
theorem reverseAlgebraTriangleTransformation_hom₂
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k) :
    (((reverseAlgebraTriangleTransformation.{u, v, w} k).app A).app M).hom₂ =
      Q.map (Ext.map (((reverseCoefficientSequenceComparison k A).app M).τ₂)) := rfl

/-- The native homological window comparison, with all actual triangle maps
and boundary signs retained. Its isomorphism is earned by the mapped homotopies. -/
def simultaneousBoundaryWindowComparison
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    simultaneousAlternatingTriangleFunctor.{u, v, w} k ⋙
        Triangle.homologyBoundaryWindowFunctor H n₀ n₁ h ≅
      simultaneousRegularTriangleFunctor.{u, v, w} k ⋙
        Triangle.homologyBoundaryWindowFunctor H n₀ n₁ h :=
  isoWhiskerRight (simultaneousTriangleComparison.{u, v, w} k)
    (Triangle.homologyBoundaryWindowFunctor H n₀ n₁ h)

/-- The actual reverse cone map preserves the native boundary.
This statement uses its computed cone map and original reverse prefix leg. -/
@[reassoc]
theorem actualReverseTriangleBoundary
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (H.shift n₀).map
        (((reverseAlgebraTriangleTransformation.{u, v, w} k).app A).app M).hom₃ ≫
      H.homologySequenceδ
        ((alternatingCoefficientTriangleFunctor k A).obj M) n₀ n₁ h =
      H.homologySequenceδ
        ((regularCoefficientTriangleFunctor k A).obj M) n₀ n₁ h ≫
      (H.shift n₁).map (Q.map
        (Ext.map (((reverseCoefficientSequenceComparison k A).app M).τ₁))) := by
  have hn := H.homologySequenceδ_naturality
    (((reverseAlgebraTriangleTransformation.{u, v, w} k).app A).app M) n₀ n₁ h
  simpa only [reverseAlgebraTriangleTransformation_hom₁] using hn

/-- The earned inverse triangle comparison has the same actual reverse prefix leg
and native boundary coherence; its third component is its computed triangle inverse. -/
@[reassoc]
theorem earnedInverseTriangleBoundary
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (H.shift n₀).map ((coefficientTriangleComparison k A).inv.app M).hom₃ ≫
      H.homologySequenceδ
        ((alternatingCoefficientTriangleFunctor k A).obj M) n₀ n₁ h =
      H.homologySequenceδ
        ((regularCoefficientTriangleFunctor k A).obj M) n₀ n₁ h ≫
      (H.shift n₁).map
        (Q.map (Ext.map (coefficientPrefixHomotopyEquiv k A M).inv)) := by
  have hn := H.homologySequenceδ_naturality
    ((coefficientTriangleComparison k A).inv.app M) n₀ n₁ h
  simpa only [coefficientTriangleComparison_inv_hom₁] using hn

end ModuleCat.Algebra.Homology.Hochschild.CyclicConnes.SBIComparison
