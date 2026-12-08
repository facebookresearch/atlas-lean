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
# Primitive subcomplexes and the kernel comparison on homology

For a comonoid complex K equipped with a map η from the tensor unit, let
δ be its primitive-equation map. The primitive subcomplex is ker δ, and
additive homology gives the canonical map Hⁿ(ker δ) ⟶ ker(Hⁿ δ).
It is natural for comonoid maps that preserve η.

Identifying its target with primitives of a homology coalgebra requires
an actual homology comultiplication and tensor/homology structure
compatible with δ. The kernel comparison itself neither establishes
that structure nor asserts that homology commutes with the primitive kernel.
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

/-- The primitive subcomplex ker δ, where δ is the primitive-equation map for K and η. -/
abbrev primitiveSubcomplex (η : 𝟙_ (HomologicalComplex C c) ⟶ K) := ComonObj.primitives K η

/-- The kernel ker(Hⁿδ) of the primitive-equation map on homology.
Identification with homology primitives requires compatible tensor/homology structure. -/
abbrev primitiveEquationHomologyKernel
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K) (n : I) :=
  kernel (homologyMap (ComonObj.primitiveEquation K η) n)

/-- The canonical comparison Hⁿ(ker δ) ⟶ ker(Hⁿδ), without a homology-coalgebra identification. -/
def primitiveSubcomplexComparison
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K) (n : I) :
    (primitiveSubcomplex η).homology n ⟶ primitiveEquationHomologyKernel η n :=
  homologyKernelComparison (ComonObj.primitiveEquation K η) n

/-- Inclusion of the compared class is the primitive inclusion on homology. -/
@[reassoc (attr := simp)]
theorem primitiveSubcomplexComparison_ι
    (η : 𝟙_ (HomologicalComplex C c) ⟶ K) (n : I) :
    primitiveSubcomplexComparison η n ≫
      kernel.ι (homologyMap (ComonObj.primitiveEquation K η) n) =
    homologyMap (kernel.ι (ComonObj.primitiveEquation K η)) n :=
  homologyKernelComparison_ι _ _

/-- Pointed dg coalgebra maps induce the natural comparison square. -/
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
