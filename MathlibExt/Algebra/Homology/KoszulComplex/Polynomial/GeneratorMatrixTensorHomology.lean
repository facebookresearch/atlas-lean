/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.GeneratorMatrixMaps
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Native tensor homology of actual polynomial matrix presentation maps

The tensor functor is applied to the original published matrix presentation map in its
actual source polynomial ring. The target is the restricted S-model. Native tensor maps
retain original coefficients and finite-column wedges. Native homology of these tensor
complexes gives all-degree maps and projection naturality without a flatness or injectivity
hypothesis on the coefficient map or coefficient module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace KoszulComplex

universe u v w t h c

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {I : Type v} [LinearOrder I] {J : Type t}

local notation "Pᴿ" => MvPolynomial I R
local notation "Pˢ" => MvPolynomial I S
local notation "N" => J →₀ Pˢ
local notation "T" C => (ModuleCat.tensorBifunctorAt.{max u v, c, max u v w t h} Pᴿ).obj C
local notation "Uᴿ" => ModuleCat.uliftFunctor.{max u v w t h, max u v} Pᴿ
local notation "Uᴺ" => ModuleCat.uliftFunctor.{max u v w t h, max v w t} Pˢ
local notation "Kᴿ" => (Uᴿ.mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (polynomialComplex (I := I) R)
local notation "Kᴺ" f b => ((Uᴺ ⋙ ModuleCat.restrictScalars (MvPolynomial.map f))
  .mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex Pˢ N (finsuppFunctional Pˢ b))

/-- The actual tensor image of the original coefficient-and-matrix presentation map. -/
def polynomialGeneratorMatrixTensorMap (C : ModuleCat.{c} Pᴿ) (f : R →+* S) (A : I → N)
    (b : J → Pˢ) (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) :=
  ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (polynomialGeneratorMatrixMap.{u, v, w, t, h} f A b hA)

/-- The original pure tensor retains its coefficient and the actual finite-column exterior word. -/
theorem polynomialGeneratorMatrixTensorMap_basis (C : ModuleCat.{c} Pᴿ) (f : R →+* S)
    (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i)
    (n : ℕ) (r : C) (s : Set.powersetCard I n) :
    ((polynomialGeneratorMatrixTensorMap C f A b hA).f n).hom
        (r ⊗ₜ[Pᴿ] ULift.up (polynomialExteriorBasis R n s)) =
      r ⊗ₜ[Pᴿ] ULift.up (exteriorPower.ιMulti Pˢ n
        (fun j => A (Set.powersetCard.ofFinEmbEquiv.symm s j))) := by
  change TensorProduct.map LinearMap.id ((polynomialGeneratorMatrixMap f A b hA).f n).hom
    (r ⊗ₜ[Pᴿ] ULift.up (polynomialExteriorBasis R n s)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, polynomialGeneratorMatrixMap_basis]

/-- Native homology of the actual source-ring tensor models has the matrix map in every degree. -/
def polynomialGeneratorMatrixTensorHomologyMap (C : ModuleCat.{c} Pᴿ) (f : R →+* S)
    (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) (n : ℕ) :=
  HomologicalComplex.homologyMap (polynomialGeneratorMatrixTensorMap C f A b hA) n

/-- Native cycle projections retain the actual matrix tensor map without an interchange Iso. -/
@[reassoc]
theorem polynomialGeneratorMatrixTensorHomologyMap_π (C : ModuleCat.{c} Pᴿ) (f : R →+* S)
    (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) (n : ℕ) :
    (((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj Kᴿ).homologyπ n ≫
        polynomialGeneratorMatrixTensorHomologyMap C f A b hA n =
      HomologicalComplex.cyclesMap (polynomialGeneratorMatrixTensorMap C f A b hA) n ≫
        (((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴺ f b)).homologyπ n := by
  change _ ≫ HomologicalComplex.homologyMap (polynomialGeneratorMatrixTensorMap C f A b hA) n = _
  exact HomologicalComplex.homologyπ_naturality _ _

/-- Original tensor homology inclusions retain the actual opcycle matrix map. -/
@[reassoc]
theorem polynomialGeneratorMatrixTensorHomologyMap_ι (C : ModuleCat.{c} Pᴿ) (f : R →+* S)
    (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) (n : ℕ) :
    polynomialGeneratorMatrixTensorHomologyMap C f A b hA n ≫
        (((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴺ f b)).homologyι n =
      (((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj Kᴿ).homologyι n ≫
        HomologicalComplex.opcyclesMap (polynomialGeneratorMatrixTensorMap C f A b hA) n := by
  change HomologicalComplex.homologyMap (polynomialGeneratorMatrixTensorMap C f A b hA) n ≫ _ = _
  exact HomologicalComplex.homologyι_naturality _ _

end KoszulComplex
