/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

public import MathlibExt.Algebra.Category.ModuleCat.AnnihilatorTuple
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactorScalar

/-!
# Tensoring arbitrarily indexed products with a finite projective module

Let `R` be a commutative ring and `N : ι → ModuleCat.{max v w} R` an arbitrary family. Let
`U : ModuleCat.{max v w} R` be a finite, categorically projective module. The canonical map
`U ⊗_R (∏ i, N i) → ∏ i, U ⊗_R N i` is an isomorphism, with `u ⊗ x ↦ (i ↦ u ⊗ x i)`.

There is also a comparison with `U` on the right, `(∏ i, N i) ⊗_R U → ∏ i, N i ⊗_R U`, given
by the coordinate projections. It is an isomorphism under the same finite-projective
hypothesis. The ring lives in universe u, the index type in w, and every module carrier in
max v w. This keeps the product in that module category. The integer-indexed case uses w=0
and retains the original carrier universe v; no smallness premise on R is imposed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat

universe u v w

variable (R : Type u) [CommRing R] {ι : Type w}

/-- Left finite-projective tensor factor commutes with arbitrary products.

For an arbitrarily indexed family of `R`-modules and a finite categorically projective module `U`,
the canonical map `U ⊗_R (∏ i : ι, N i) → ∏ i : ι, U ⊗_R N i` is bijective. -/
theorem tensorPiFiniteFactor_bijective (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R)
    [CategoryTheory.Projective U] [Module.Finite R U] :
    Function.Bijective (TensorProduct.piRightHom R R U (fun i => (N i).carrier)) := by
  classical
  let P := ModuleCat.of R (∀ i : ι, N i)
  let I := Module.annihilator R (P × P × U)
  let S := R ⧸ I
  have hP : I ≤ Module.annihilator R P :=
    annihilator_tuple_le_left R P P U
  have hU : I ≤ Module.annihilator R U :=
    annihilator_tuple_le_right R P P U
  have hN (i : ι) : I ≤ Module.annihilator R (N i) := by
    intro r hr
    rw [Module.mem_annihilator]
    intro x
    have hp := (Module.mem_annihilator.mp (hP hr)) (Pi.single i x : ∀ j : ι, N j)
    have hi := congrArg (fun y : ∀ j : ι, N j => y i) hp
    change r • ((Pi.single i x : ∀ j : ι, N j) i) = 0 at hi
    simpa only [Pi.single_eq_same] using hi
  let (i : ι) : Module S (N i) :=
    ((Module.isTorsionBySet_iff_subset_annihilator R (N i)).mpr (hN i)).module
  let : Module S U := ((Module.isTorsionBySet_iff_subset_annihilator R U).mpr hU).module
  let (i : ι) : IsScalarTower R S (N i) :=
    ((Module.isTorsionBySet_iff_subset_annihilator R (N i)).mpr (hN i)).isScalarTower
  let : IsScalarTower R S U :=
    ((Module.isTorsionBySet_iff_subset_annihilator R U).mpr hU).isScalarTower
  let : Small.{max v w} S := small_annihilatorQuotient R (P × P × U)
  let : CategoryTheory.Projective (ModuleCat.of S U) := annihilatorQuotient_projective R I U hU
  let : Module.Projective S U := ModuleCat.projective_of_module_projective (ModuleCat.of S U)
  let : Module.Finite S U := annihilatorQuotient_finite R I U hU
  have hs : Function.Surjective (algebraMap R S) := Ideal.Quotient.mk_surjective (I := I)
  let e := TensorProduct.piRightFiniteFactorOfSurjectiveScalars
    (R := R) (S := S) (U := U) (fun i => (N i).carrier) hs
  have he : e.toLinearMap = TensorProduct.piRightHom R R U (fun i => (N i).carrier) :=
    TensorProduct.piRightFiniteFactorOfSurjectiveScalars_toLinearMap (fun i => (N i).carrier) hs
  rw [← he]
  exact e.bijective

/-- Left finite-projective tensor factor gives a product isomorphism.

Bundle the bijective canonical product comparison as an isomorphism in `ModuleCat.{max v w} R` from
`U ⊗_R (∏ i : ι, N i)` to `∏ i : ι, U ⊗_R N i`. -/
def tensorPiFiniteFactorIso (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R)
    [CategoryTheory.Projective U] [Module.Finite R U] :
    ModuleCat.of R (U ⊗[R] (∀ i : ι, N i)) ≅
      ModuleCat.of R (∀ i : ι, U ⊗[R] N i) :=
  (LinearEquiv.ofBijective (TensorProduct.piRightHom R R U (fun i => (N i).carrier))
    (tensorPiFiniteFactor_bijective R N U)).toModuleIso

/-- Forward left-factor product isomorphism is the canonical tensor comparison.

The underlying linear map of the finite-projective left-factor product isomorphism is
`TensorProduct.piRightHom R R U (fun i => (N i).carrier)`. -/
theorem tensorPiFiniteFactorIso_hom (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R)
    [CategoryTheory.Projective U] [Module.Finite R U] :
    (tensorPiFiniteFactorIso R N U).hom.hom =
      TensorProduct.piRightHom R R U (fun i => (N i).carrier) := rfl

/-- Product-on-the-left comparison with the tensor factor on the right.

For any `U`, tensor each product projection with `U` to define `(∏ i : ι, N i) ⊗_R U →ₗ[R] ∏ i
: ι, N i ⊗_R U`. On a pure tensor it gives the family `i ↦ x i ⊗ u`. For finite `ι`,
this is the linear map underlying Mathlib's `TensorProduct.piLeft`. -/
def piLeftTensorComparison (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R) :
    (∀ i : ι, N i) ⊗[R] U →ₗ[R] ∀ i : ι, N i ⊗[R] U :=
  LinearMap.pi (fun i => (LinearMap.proj i).rTensor U)

/-- Right finite-projective tensor factor commutes with arbitrary products.

If `U` is finite and categorically projective, the canonical right-factor product
comparison is bijective. -/
theorem piLeftTensorComparison_bijective
    (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R)
    [CategoryTheory.Projective U] [Module.Finite R U] :
    Function.Bijective (piLeftTensorComparison R N U) := by
  let d := TensorProduct.comm R (∀ i : ι, N i) U
  let c := LinearEquiv.piCongrRight (fun i => TensorProduct.comm R U (N i))
  have h : piLeftTensorComparison R N U =
      c.toLinearMap.comp ((TensorProduct.piRightHom R R U (fun i => (N i).carrier)).comp
        d.toLinearMap) := by
    apply TensorProduct.ext'
    intro x u
    funext i
    rfl
  rw [h]
  exact c.bijective.comp ((tensorPiFiniteFactor_bijective R N U).comp d.bijective)

/-- Right finite-projective tensor factor gives a product isomorphism.

For finite categorically projective `U`, the right-factor product comparison gives an
isomorphism `(∏ i : ι, N i) ⊗_R U ≅ ∏ i : ι, N i ⊗_R U` in the chosen module universe.
For finite `ι`, this is Mathlib's `TensorProduct.piLeft`; finite projectivity of `U`
allows arbitrary `ι` here. -/
def piLeftTensorIso (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R)
    [CategoryTheory.Projective U] [Module.Finite R U] :
    ModuleCat.of R ((∀ i : ι, N i) ⊗[R] U) ≅ ModuleCat.of R (∀ i : ι, N i ⊗[R] U) :=
  (LinearEquiv.ofBijective (piLeftTensorComparison R N U)
    (piLeftTensorComparison_bijective R N U)).toModuleIso

/-- Forward right-factor product isomorphism is its projection comparison.

The underlying linear map of the right-factor product isomorphism is
`piLeftTensorComparison R N U`. -/
theorem piLeftTensorIso_hom (N : ι → ModuleCat.{max v w} R) (U : ModuleCat.{max v w} R)
    [CategoryTheory.Projective U] [Module.Finite R U] :
    (piLeftTensorIso R N U).hom.hom = piLeftTensorComparison R N U := rfl

end ModuleCat
