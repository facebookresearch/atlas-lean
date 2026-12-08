/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyKernelComparison
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ZeroDifferentialPrimitives

/-!
# Primitive subcomplexes and homology of the primitive equation

The retained categorical primitive equation is an actual complex map.
Its native kernel is the primitive subcomplex. Additive homology gives
the genuine comparison into the kernel of the induced homology map.
This construction neither interchanges homology and kernels nor supplies
a homology coalgebra structure. It is natural for actual pointed dg
coalgebra maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

namespace HomologicalComplex.HomologyCoalgebra

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type*} {c : ComplexShape I}
  [MonoidalCategory (HomologicalComplex C c)]
  {K L : HomologicalComplex C c} [ComonObj K] [ComonObj L]

/-- The actual primitive subcomplex is the retained native primitive kernel. -/
abbrev primitiveSubcomplex (η : 𝟙_ (HomologicalComplex C c) ⟶ K) := ComonObj.primitives K η

/-- The target is the kernel of the actual primitive-equation homology map. -/
abbrev primitiveEquationHomologyKernel
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K) (n : I) :=
  kernel (homologyMap (ComonObj.primitiveEquation K η) n)

/-- Native additive homology supplies the actual primitive-subcomplex comparison. -/
def primitiveSubcomplexComparison
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K) (n : I) :
    (primitiveSubcomplex η).homology n ⟶ primitiveEquationHomologyKernel η n :=
  homologyKernelComparison (ComonObj.primitiveEquation K η) n

/-- Inclusion of the compared class is the original primitive inclusion on homology. -/
@[reassoc (attr := simp)]
theorem primitiveSubcomplexComparison_ι
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K) (n : I) :
    primitiveSubcomplexComparison η n ≫
      kernel.ι (homologyMap (ComonObj.primitiveEquation K η) n) =
    homologyMap (kernel.ι (ComonObj.primitiveEquation K η)) n :=
  homologyKernelComparison_ι _ _

/-- Actual pointed dg coalgebra maps induce the natural comparison square. -/
@[reassoc]
theorem primitiveSubcomplexComparison_naturality
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K)
    (η' : 𝟙_ (HomologicalComplex C c) ⟶ L)
    (f : K ⟶ L) [IsComonHom f] (hη : η ≫ f = η') (n : I) :
    homologyMap (ComonObj.primitivesMap η η' f hη) n ≫
        primitiveSubcomplexComparison η' n =
      primitiveSubcomplexComparison η n ≫
        homologyKernelMap (ComonObj.primitiveEquation K η) (ComonObj.primitiveEquation L η')
          f (f ⊗ₘ f) (ComonObj.primitiveEquation_naturality η η' f hη) n :=
  homologyKernelComparison_naturality _ _ _ _ _ _

end HomologicalComplex.HomologyCoalgebra
