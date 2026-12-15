/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonSnakeNaturality
public import MathlibExt.Algebra.Homology.HomologySequence.ExtensionSequenceFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Coefficient transformations of the comparison snake connector

Exact functors send a short exact sequence of complexes to a short exact
sequence. A coefficient natural transformation gives a commuting square
between the resulting compressed homology comparisons. Its maps on the
kernel and cokernel endpoints commute with the actual snake connector,
by the morphism of canonical snake inputs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace HomologicalComplex.HomologySequence.ComparisonKernel.FunctorTransport

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type uI} {c : ComplexShape I}
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S T : ShortComplex (HomologicalComplex C c)}

private theorem kernelMapCoefficientSquare (α : F ⟶ G) (φ : S ⟶ T) (j : I) :
    kernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) j ≫
        kernelMap (T.mapNatTrans (α.mapHomologicalComplex c)) j =
      kernelMap (S.mapNatTrans (α.mapHomologicalComplex c)) j ≫
        kernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) j := by
  rw [← kernelMap_comp, ← kernelMap_comp, comparisonCoefficientSquare]

/-- The coefficient transformation acts on the kernel endpoint of the snake connector. -/
def coefficientConnectingKernelMap (α : F ⟶ G) (φ : S ⟶ T) (j : I) :
    kernel (kernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) j) ⟶
      kernel (kernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) j) :=
  kernel.map _ _ (kernelMap (S.mapNatTrans (α.mapHomologicalComplex c)) j)
    (kernelMap (T.mapNatTrans (α.mapHomologicalComplex c)) j)
    (kernelMapCoefficientSquare α φ j)

/-- The coefficient transformation acts on the cokernel endpoint of the snake connector. -/
def coefficientConnectingCokernelMap (α : F ⟶ G) (φ : S ⟶ T) (i : I) :
    cokernel (cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) i) ⟶
      cokernel (cokernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) i) :=
  cokernel.map _ _ (cokernelMap (S.mapNatTrans (α.mapHomologicalComplex c)) i)
    (cokernelMap (T.mapNatTrans (α.mapHomologicalComplex c)) i)
    (cokernelMap_square _ _ _ _ (comparisonCoefficientSquare α φ) i)

/-- The coefficient kernel map preserves its original kernel inclusion. -/
@[reassoc]
theorem coefficientConnectingKernelMap_ι (α : F ⟶ G) (φ : S ⟶ T) (j : I) :
    coefficientConnectingKernelMap α φ j ≫
        kernel.ι (kernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) j) =
      kernel.ι (kernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) j) ≫
        kernelMap (S.mapNatTrans (α.mapHomologicalComplex c)) j :=
  kernel.lift_ι _ _ _

/-- The coefficient cokernel map preserves its original cokernel projection. -/
@[reassoc]
theorem π_coefficientConnectingCokernelMap (α : F ⟶ G) (φ : S ⟶ T) (i : I) :
    cokernel.π (cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) i) ≫
        coefficientConnectingCokernelMap α φ i =
      cokernelMap (T.mapNatTrans (α.mapHomologicalComplex c)) i ≫
        cokernel.π (cokernelMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) i) :=
  cokernel.π_desc _ _ _

/-- The actual compressed homology diagrams commute under the coefficient transformation. -/
theorem extensionSequenceCoefficientSquare (α : F ⟶ G) (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : I) (hij : c.Rel i j) :
    extensionSequenceMap ((F.mapHomologicalComplex c).mapShortComplex.map φ)
        (hS.map_of_exact (F.mapHomologicalComplex c))
        (hT.map_of_exact (F.mapHomologicalComplex c)) i j hij ≫
      extensionSequenceMap (T.mapNatTrans (α.mapHomologicalComplex c))
        (hT.map_of_exact (F.mapHomologicalComplex c))
        (hT.map_of_exact (G.mapHomologicalComplex c)) i j hij =
    extensionSequenceMap (S.mapNatTrans (α.mapHomologicalComplex c))
        (hS.map_of_exact (F.mapHomologicalComplex c))
        (hS.map_of_exact (G.mapHomologicalComplex c)) i j hij ≫
      extensionSequenceMap ((G.mapHomologicalComplex c).mapShortComplex.map φ)
        (hS.map_of_exact (G.mapHomologicalComplex c))
        (hT.map_of_exact (G.mapHomologicalComplex c)) i j hij := by
  rw [← extensionSequenceMap_comp, ← extensionSequenceMap_comp,
    comparisonCoefficientSquare]

/-- The coefficient endpoint maps commute with the genuine comparison snake connector. -/
@[reassoc]
theorem kernelCokernelConnecting_coefficient (α : F ⟶ G) (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : I) (hij : c.Rel i j) :
    kernelCokernelConnecting ((F.mapHomologicalComplex c).mapShortComplex.map φ)
        (hS.map_of_exact (F.mapHomologicalComplex c))
        (hT.map_of_exact (F.mapHomologicalComplex c)) i j hij ≫
      coefficientConnectingCokernelMap α φ i =
    coefficientConnectingKernelMap α φ j ≫
      kernelCokernelConnecting ((G.mapHomologicalComplex c).mapShortComplex.map φ)
        (hS.map_of_exact (G.mapHomologicalComplex c))
        (hT.map_of_exact (G.mapHomologicalComplex c)) i j hij := by
  let hSF := hS.map_of_exact (F.mapHomologicalComplex c)
  let hTF := hT.map_of_exact (F.mapHomologicalComplex c)
  let hSG := hS.map_of_exact (G.mapHomologicalComplex c)
  let hTG := hT.map_of_exact (G.mapHomologicalComplex c)
  simpa only [kernelCokernelConnecting, homologyComparisonSnakeInput,
    coefficientConnectingKernelMap, coefficientConnectingCokernelMap,
    extensionSequenceMap_τ₁, extensionSequenceMap_τ₃] using
    ShortComplex.comparisonSnake_connecting_naturality
      (extensionSequenceMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) hSF hTF i j hij)
      (extensionSequenceMap ((G.mapHomologicalComplex c).mapShortComplex.map φ) hSG hTG i j hij)
      (extensionSequenceMap (S.mapNatTrans (α.mapHomologicalComplex c)) hSF hSG i j hij)
      (extensionSequenceMap (T.mapNatTrans (α.mapHomologicalComplex c)) hTF hTG i j hij)
      (extensionSequenceCoefficientSquare α φ hS hT i j hij)
      (extensionSequence_shortExact _ hSF i j hij)
      (extensionSequence_shortExact _ hTF i j hij)
      (extensionSequence_shortExact _ hSG i j hij)
      (extensionSequence_shortExact _ hTG i j hij)

end HomologicalComplex.HomologySequence.ComparisonKernel.FunctorTransport
