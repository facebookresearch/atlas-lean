/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelNaturality
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Abstract weighted chain-endomorphism primary homology comparisons

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology. Let $K$ be an arbitrary-shape complex in $C$.
Actual chain endomorphisms with common-product factorizations, cross-divisible
cofactors and a weighted Bezout total give native primary kernel subcomplexes
and their finite biproduct comparison. Native additive homology then gives
the actual primary homology isomorphism. This construction uses no scalar
coefficient-ring representation and no assumed homology decomposition.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.AbstractWeightedOperators

universe uC vC uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable [HasKernels C] [HasFiniteBiproducts C] [CategoryWithHomology C]
variable {I : Type uI} {c : ComplexShape I}
variable (K : HomologicalComplex C c) {n : ℕ}

local instance complexHasKernels : HasKernels (HomologicalComplex C c) where
  has_limit f := HomologicalComplex.hasKernel_of_hasKernel_f f

local instance complexHasFiniteProducts : HasFiniteProducts (HomologicalComplex C c) where
  out n := by infer_instance

local instance complexHasFiniteBiproducts : HasFiniteBiproducts (HomologicalComplex C c) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (P : End K) (A T W : Fin n → End K)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ D : End K, T j = D * A i)
variable (htotal : ∑ i, W i * T i = 1)

/-- **Actual weighted primary homology comparison for arbitrary-shape complexes
in a preadditive category.**
For actual chain endomorphisms satisfying the structural common-product,
cofactor and weighted Bezout conditions, native homology of the original
product kernel is the finite biproduct of the actual primary homologies.

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology, and let $K$ be an arbitrary-shape complex in $C$. The product,
primary, cofactor and weight operators are actual chain endomorphisms, with the stated
structural factorizations and Bezout total.

Source: derived here.
-/
def weightedHomologyIso (j : I) :
    (kernel P.asHom).homology j ≅ ⨁ fun i => (kernel (A i).asHom).homology j :=
  (homologyFunctor (C) c j).mapIso
      (WeightedKernel.familyIso P A T W hAT hTA hAW hdiv htotal) ≪≫
    (homologyFunctor (C) c j).mapBiproduct
      (fun i => kernel (A i).asHom)

/-- **Every weighted primary homology projection is induced by the actual kernel map.**
For structural weighted chain-endomorphism data on an arbitrary-shape
complex in the preadditive category, the native finite homology comparison reads the homology
map of the original weighted primary kernel projection in each component.

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology, and let $K$ be an arbitrary-shape complex in $C$. The product,
primary, cofactor and weight operators are actual chain endomorphisms, with the stated
structural factorizations and Bezout total.

Source: derived here.
-/
@[reassoc] theorem weightedHomologyIso_hom_π (j : I) (i : Fin n) :
    (weightedHomologyIso K P A T W hAT hTA hAW hdiv htotal j).hom ≫
      biproduct.π (fun k => (kernel (A k).asHom).homology j) i =
        homologyMap (WeightedKernel.factorProjection P A T W hAT hAW i) j := by
  dsimp only [weightedHomologyIso]
  rw [Iso.trans_hom, Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π]
  rw [← (homologyFunctor (C) c j).map_comp,
    WeightedKernel.familyIso_hom_π]

/-- **Every inverse weighted primary homology summand is original kernel inclusion.**
For structural weighted chain-endomorphism data, native primary summand
inclusion followed by the inverse homology comparison is the original
kernel-inclusion homology map.

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology, and let $K$ be an arbitrary-shape complex in $C$. The product,
primary, cofactor and weight operators are actual chain endomorphisms, with the stated
structural factorizations and Bezout total.

Source: derived here.
-/
@[reassoc] theorem ι_weightedHomologyIso_inv (j : I) (i : Fin n) :
    biproduct.ι (fun k => (kernel (A k).asHom).homology j) i ≫
      (weightedHomologyIso K P A T W hAT hTA hAW hdiv htotal j).inv =
        homologyMap (WeightedKernel.factorInclusion P A T hTA i) j := by
  dsimp only [weightedHomologyIso]
  rw [Iso.trans_inv, ← Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc]
  rw [← (homologyFunctor (C) c j).map_comp,
    WeightedKernel.ι_familyIso_inv]

/-- **An actual zero common-product operator gives weighted decomposition of the whole complex.**
For structural weighted chain-endomorphism data on an arbitrary-shape
complex in the preadditive category, if the original product operator is zero, the native zero
kernel comparison gives $K\cong\bigoplus_i\ker A_i$ with original inverse addition.

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology, and let $K$ be an arbitrary-shape complex in $C$. The product,
primary, cofactor and weight operators are actual chain endomorphisms, with the stated
structural factorizations and Bezout total.

Source: derived here.
-/
def weightedWholeComplexIso (hP : P = 0) : K ≅ ⨁ fun i => kernel (A i).asHom :=
  (kernelIsoOfEq (congrArg End.asHom hP) ≪≫ kernelZeroIsoSource).symm ≪≫
    WeightedKernel.familyIso P A T W hAT hTA hAW hdiv htotal

/-- **Actual weighted whole-complex decomposition gives the genuine homology comparison.**
For structural weighted chain-endomorphism data whose original product is
zero, native homology of the original complex is the finite biproduct of
the actual primary homology objects, with no homology-vanishing premise.

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology, and let $K$ be an arbitrary-shape complex in $C$. The product,
primary, cofactor and weight operators are actual chain endomorphisms, with the stated
structural factorizations and Bezout total.

Source: derived here.
-/
def weightedWholeHomologyIso (hP : P = 0) (j : I) :
    K.homology j ≅ ⨁ fun i => (kernel (A i).asHom).homology j :=
  (homologyFunctor (C) c j).mapIso
      (weightedWholeComplexIso K P A T W hAT hTA hAW hdiv htotal hP) ≪≫
    (homologyFunctor (C) c j).mapBiproduct
      (fun i => kernel (A i).asHom)

end HomologicalComplex.AbstractWeightedOperators
