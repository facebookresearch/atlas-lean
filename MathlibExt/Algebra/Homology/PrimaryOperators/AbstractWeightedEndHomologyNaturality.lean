/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.AbstractWeightedEndHomology

/-!
# Native homology naturality of actual weighted chain-endomorphism comparisons

For complexes in a preadditive category of the same arbitrary shape, an original chain map
intertwining the common-product and primary operators induces native maps of
their actual kernel subcomplexes. The genuine finite-biproduct homology
comparisons commute with these maps. The proof uses the original inverse
addition and the native homology functor, without requiring an intertwiner
for the chosen weights or assuming the desired comparison square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.AbstractWeightedOperators

universe uC vC uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable [HasKernels C] [HasFiniteBiproducts C] [CategoryWithHomology C]
variable {I : Type uI} {c : ComplexShape I}
variable {K L : HomologicalComplex C c} {n : ℕ}

local instance complexHasKernelsNat : HasKernels (HomologicalComplex C c) where
  has_limit f := HomologicalComplex.hasKernel_of_hasKernel_f f

local instance complexHasFiniteProductsNat : HasFiniteProducts (HomologicalComplex C c) where
  out n := by infer_instance

local instance complexHasFiniteBiproductsNat : HasFiniteBiproducts (HomologicalComplex C c) :=
  HasFiniteBiproducts.of_hasFiniteProducts
variable (P : End K) (A T W : Fin n → End K)
variable (Q : End L) (B Z V : Fin n → End L)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ D : End K, T j = D * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable (hBZ : ∀ i, B i * Z i = Q) (hZB : ∀ i, Z i * B i = Q)
variable (hBV : ∀ i, Commute (B i) (V i))
variable (hdiv' : ∀ i j, i ≠ j → ∃ D : End L, Z j = D * B i)
variable (htotal' : ∑ i, V i * Z i = 1)
variable (f : K ⟶ L) (hP : P.asHom ≫ f = f ≫ Q.asHom)
variable (hA : ∀ i, (A i).asHom ≫ f = f ≫ (B i).asHom)

/-- **Genuine weighted primary homology comparisons are natural in original chain maps.**
Let $K,L$ be complexes in this preadditive category with the same arbitrary shape,
and let the two actual endomorphism families satisfy the structural weighted
factorization conditions. A chain map intertwining the product and primary
operators commutes with the original finite primary homology comparisons.

Let $C$ be a preadditive category with kernels, finite biproducts and
native homology. Let $K,L$ be complexes of the same arbitrary shape in $C$. The product,
primary, cofactor and weight operators are actual chain endomorphisms, with the stated
structural factorizations and Bezout total.

Source: derived here.
-/
theorem weightedHomologyIso_naturality (j : I) :
    homologyMap (kernel.map P.asHom Q.asHom f f hP) j ≫
        (weightedHomologyIso L Q B Z V hBZ hZB hBV hdiv' htotal' j).hom =
      (weightedHomologyIso K P A T W hAT hTA hAW hdiv htotal j).hom ≫
        biproduct.map (fun i =>
          homologyMap (kernel.map (A i).asHom (B i).asHom f f (hA i)) j) := by
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc, weightedHomologyIso_hom_π, Category.assoc,
    biproduct.map_π, ← Category.assoc, weightedHomologyIso_hom_π]
  have hh := congrArg (fun m : kernel P.asHom ⟶ ⨁ fun k => kernel (B k).asHom =>
      m ≫ biproduct.π _ i)
    (WeightedKernel.familyIso_hom_naturality P A T W Q B Z V
      hAT hTA hAW hdiv htotal hBZ hZB hBV hdiv' htotal' f hP hA)
  have hc : kernel.map P.asHom Q.asHom f f hP ≫
      WeightedKernel.factorProjection Q B Z V hBZ hBV i =
        WeightedKernel.factorProjection P A T W hAT hAW i ≫
          kernel.map (A i).asHom (B i).asHom f f (hA i) := by
    simpa only [Category.assoc, WeightedKernel.familyIso_hom_π,
      WeightedKernel.familyIso_hom_π_assoc, biproduct.map_π] using hh
  simpa only [homologyMap_comp] using congrArg (fun m => homologyMap m j) hc

end HomologicalComplex.AbstractWeightedOperators
