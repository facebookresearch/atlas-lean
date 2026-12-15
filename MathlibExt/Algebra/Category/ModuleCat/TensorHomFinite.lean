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

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Contraction
public import MathlibExt.Algebra.Category.ModuleCat.AnnihilatorTuple
public import MathlibExt.LinearAlgebra.TensorProduct.SurjectiveScalarHom

/-!
# Tensor–Hom comparison for a finite projective Hom domain

For a finite categorically projective module M, the contraction
Hom_R(M,J) ⊗ U → Hom_R(M,J ⊗ U), sending f ⊗ u to m ↦ f(m) ⊗ u, is an isomorphism.
The common annihilator quotient supplies a small scalar ring in the carrier universe;
no smallness hypothesis on R is needed. J and U are arbitrary.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat

universe u v

variable (R : Type u) [CommRing R]

/-- Let R be commutative in universe u and M,J,U R-modules in a common carrier universe v. Assume M
is projective as an object of R-Mod_v and finitely generated over R. Then χ:Hom_R(M,J)⊗_R
U→Hom_R(M,J⊗_R U), χ(f⊗u)(m)=f(m)⊗u, is bijective. The common annihilator quotient
R/Ann_R(M×J×U) supplies a scalar ring representable in v and preserves this same R-linear map,
so no such assumption on R is required. -/
theorem finiteProjectiveHomTensor_bijective (M J U : ModuleCat.{v} R)
    [CategoryTheory.Projective M] [Module.Finite R M] :
    Function.Bijective (TensorProduct.rTensorHomToHomRTensor (.id R) M J U) := by
  let I := Module.annihilator R (M × J × U)
  let S := R ⧸ I
  have hM : I ≤ Module.annihilator R M :=
    annihilator_tuple_le_left R M J U
  have hJ : I ≤ Module.annihilator R J :=
    annihilator_tuple_le_middle R M J U
  have hU : I ≤ Module.annihilator R U :=
    annihilator_tuple_le_right R M J U
  let : Module S M := ((Module.isTorsionBySet_iff_subset_annihilator R M).mpr hM).module
  let : Module S J := ((Module.isTorsionBySet_iff_subset_annihilator R J).mpr hJ).module
  let : Module S U := ((Module.isTorsionBySet_iff_subset_annihilator R U).mpr hU).module
  let : IsScalarTower R S M :=
    ((Module.isTorsionBySet_iff_subset_annihilator R M).mpr hM).isScalarTower
  let : IsScalarTower R S J :=
    ((Module.isTorsionBySet_iff_subset_annihilator R J).mpr hJ).isScalarTower
  let : IsScalarTower R S U :=
    ((Module.isTorsionBySet_iff_subset_annihilator R U).mpr hU).isScalarTower
  let : Small.{v} S := small_annihilatorQuotient R (M × J × U)
  let : CategoryTheory.Projective (ModuleCat.of S M) :=
    annihilatorQuotient_projective R I M hM
  let : Module.Projective S M :=
    ModuleCat.projective_of_module_projective (ModuleCat.of S M)
  let : Module.Finite S M := annihilatorQuotient_finite R I M hM
  have hs : Function.Surjective (algebraMap R S) := Ideal.Quotient.mk_surjective (I := I)
  let e := TensorProduct.rTensorHomEquivOfSurjectiveScalars
    (R := R) (S := S) (M := M) (J := J) (U := U) hs
  have he : e.toLinearMap = TensorProduct.rTensorHomToHomRTensor (.id R) M J U :=
    TensorProduct.rTensorHomEquivOfSurjectiveScalars_toLinearMap hs
  rw [← he]
  exact e.bijective

/-- Let R be commutative in universe u and M,J,U R-modules in a common carrier universe v. Assume M
is projective as an object of R-Mod_v and finitely generated over R. The contraction
χ(f⊗u)(m)=f(m)⊗u gives this R-module isomorphism Hom_R(M,J)⊗_R U≅Hom_R(M,J⊗_R U). Bijectivity is
obtained through the common annihilator quotient, and the returned isomorphism has the given
R-linear contraction as its forward map. -/
def finiteProjectiveHomTensorIso (M J U : ModuleCat.{v} R)
    [CategoryTheory.Projective M] [Module.Finite R M] :
    ModuleCat.of R ((M →ₗ[R] J) ⊗[R] U) ≅
      ModuleCat.of R (M →ₗ[R] J ⊗[R] U) :=
  (LinearEquiv.ofBijective (TensorProduct.rTensorHomToHomRTensor (.id R) M J U)
    (finiteProjectiveHomTensor_bijective R M J U)).toModuleIso

/-- Let R be commutative in universe u and M,J,U R-modules in a common carrier universe v. Assume M
is projective as an object of R-Mod_v and finitely generated over R. Let e:Hom_R(M,J)⊗_R
U≅Hom_R(M,J⊗_R U) be the annihilator-quotient comparison. Its forward linear map is exactly χ,
where χ(f⊗u)(m)=f(m)⊗u. The scalar quotient therefore does not change the final R-module
comparison. -/
theorem finiteProjectiveHomTensorIso_hom (M J U : ModuleCat.{v} R)
    [CategoryTheory.Projective M] [Module.Finite R M] :
    (finiteProjectiveHomTensorIso R M J U).hom.hom =
      TensorProduct.rTensorHomToHomRTensor (.id R) M J U := rfl

/-- The actual coefficient Iso has the canonical original R map as its forward
component; no Small R/world equality or desired comparison is a premise. -/
def finiteProjectiveHomTensorIsoOfAnnihilatorQuotient (M J U : ModuleCat.{v} R)
    [CategoryTheory.Projective M] [Module.Finite R M] :
    ModuleCat.of R ((M →ₗ[R] J) ⊗[R] U) ≅
      ModuleCat.of R (M →ₗ[R] J ⊗[R] U) :=
  (LinearEquiv.ofBijective (TensorProduct.rTensorHomToHomRTensor (.id R) M J U)
    (finiteProjectiveHomTensor_bijective R M J U)).toModuleIso

/-- Exact original forward-map receipt for the earned original-world coefficient Iso. -/
theorem finiteProjectiveHomTensorIsoOfAnnihilatorQuotient_hom (M J U : ModuleCat.{v} R)
    [CategoryTheory.Projective M] [Module.Finite R M] :
    (finiteProjectiveHomTensorIsoOfAnnihilatorQuotient R M J U).hom.hom =
      TensorProduct.rTensorHomToHomRTensor (.id R) M J U := rfl

/-- The earned inverse undoes the canonical original R coefficient map. -/
theorem finiteProjectiveHomTensorIsoOfAnnihilatorQuotient_inv_forward
    (M J U : ModuleCat.{v} R) [CategoryTheory.Projective M] [Module.Finite R M]
    (t : (M →ₗ[R] J) ⊗[R] U) :
    (finiteProjectiveHomTensorIsoOfAnnihilatorQuotient R M J U).inv.hom
        (TensorProduct.rTensorHomToHomRTensor (.id R) M J U t) = t := by
  let c := finiteProjectiveHomTensorIsoOfAnnihilatorQuotient R M J U
  have h := congrArg (fun f : ModuleCat.of R ((M →ₗ[R] J) ⊗[R] U) ⟶
      ModuleCat.of R ((M →ₗ[R] J) ⊗[R] U) => f.hom t) c.hom_inv_id
  simpa only [c, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply, finiteProjectiveHomTensorIsoOfAnnihilatorQuotient_hom] using h

/-- The canonical original R map recovers the original map from the earned inverse. -/
theorem finiteProjectiveHomTensorIsoOfAnnihilatorQuotient_forward_inv
    (M J U : ModuleCat.{v} R) [CategoryTheory.Projective M] [Module.Finite R M]
    (f : M →ₗ[R] J ⊗[R] U) :
    (finiteProjectiveHomTensorIsoOfAnnihilatorQuotient R M J U).hom.hom
        ((finiteProjectiveHomTensorIsoOfAnnihilatorQuotient R M J U).inv.hom f) = f := by
  let c := finiteProjectiveHomTensorIsoOfAnnihilatorQuotient R M J U
  have h := congrArg (fun g : ModuleCat.of R (M →ₗ[R] J ⊗[R] U) ⟶
      ModuleCat.of R (M →ₗ[R] J ⊗[R] U) => g.hom f) c.inv_hom_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

end ModuleCat
