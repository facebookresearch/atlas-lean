/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyProjectiveFlatFunctor
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientHomology

/-!
# Actual CE homology with trivial coefficient action

For a trivial Lie action, the canonical coefficient differential is
the existing CE differential tensored with the coefficient module.
The native tensor interchange identifies that coefficient complex
with the existing fixed-coefficient tensor functor image.

Projective actual CE terms and flat native CE homology earn its native
coefficient-homology comparison. The coefficient module itself need
not be flat. Actual Lie maps commute with this constructed comparison
through the existing native fixed-coefficient naturality theorem.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.UniverseTensor

universe u v

namespace ChevalleyEilenberg.TrivialCoefficientHomology

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R

variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : MC) [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M]
local notation "C" => (canonicalChainData R L).complex
local notation "F" => ModuleCat.originalCoefficientTensorFunctor R M
local notation "TC" => ModuleCat.originalCoefficientTensorComplex R C M

/-- The actual coefficient action/deletion term vanishes for a trivial Lie action. -/
theorem actionBoundary_zero (n : ℕ) : coefficientActionBoundary R L M n = 0 := by
  have h : (LieModule.toModuleHom R L M).toLinearMap = 0 := by
    apply TensorProduct.ext'
    intro x m
    simpa only [LieModule.toModuleHom_apply, LinearMap.zero_apply] using
      (LieModule.IsTrivial.trivial x m)
  have ht : ((LieModule.toModuleHom R L M).toLinearMap.lTensor (⋀[R]^n L)) = 0 := by
    apply TensorProduct.ext'
    intro a m
    simp only [LinearMap.lTensor_tmul, h, LinearMap.zero_apply, TensorProduct.tmul_zero]
  simp only [coefficientActionBoundary, ht, LinearMap.zero_comp, smul_zero]

/-- The actual coefficient differential is the native tensor of the CE differential. -/
theorem differential_eq_tensor (n : ℕ) :
    coefficientDifferential R L M n = (differential R L n).rTensor M := by
  rw [coefficientDifferential_eq_bracket_add_action, actionBoundary_zero, add_zero]

/-- Native tensor interchange identifies the actual trivial-action coefficient complex. -/
def complexIsoTensor : coefficientComplex R L M ≅ TC :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (TensorProduct.comm R (⋀[R]^n L) M).toModuleIso) (by
      intro i j hij
      change i = j + 1 at hij
      subst i
      rw [coefficientComplex_d_succ]
      change ModuleCat.ofHom (coefficientDifferential R L M j) ≫
          (TensorProduct.comm R (⋀[R]^j L) M).toModuleIso.hom =
        (TensorProduct.comm R (⋀[R]^(j + 1) L) M).toModuleIso.hom ≫ F.map (C.d (j + 1) j)
      rw [ChainData.complex_d_succ, differential_eq_tensor]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a m
      change TensorProduct.comm R (⋀[R]^j L) M ((differential R L j a) ⊗ₜ[R] m) =
        (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (differential R L j))
          (TensorProduct.comm R (⋀[R]^(j + 1) L) M (a ⊗ₜ[R] m))
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply])

/-- Every component uses the original native balanced tensor interchange. -/
@[simp] theorem complexIsoTensor_hom_f (n : ℕ) :
    (complexIsoTensor R L M).hom.f n =
      (TensorProduct.comm R (⋀[R]^n L) M).toModuleIso.hom := rfl

end ChevalleyEilenberg.TrivialCoefficientHomology

namespace ChevalleyEilenberg.HomologyProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Hn" n => HomologicalComplex.homologyFunctor MC (ComplexShape.down ℕ) n

variable (X : Eligible R) (M : MC)
  [LieRingModule X.obj.carrier M] [LieModule R X.obj.carrier M]
  [LieModule.IsTrivial X.obj.carrier M]
local notation "C" => (canonicalChainData R X.obj.carrier).complex
local notation "F" => ModuleCat.originalCoefficientTensorFunctor R M

/-- The native fixed-coefficient comparison earned by actual projective CE terms and flat homology. -/
def trivialCoefficientHomologyIso (n : ℕ) :
    (coefficientComplex R X.obj.carrier M).homology n ≅ F.obj (C.homology n) :=
  (Hn n).mapIso (TrivialCoefficientHomology.complexIsoTensor R X.obj.carrier M) ≪≫
    HomologicalComplex.flatCoefficientHomologyIso C
      (HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective C X.property.1)
      X.property.2 M n

/-- Its actual map is native homology of tensor interchange followed by the earned native comparison. -/
theorem trivialCoefficientHomologyIso_hom (n : ℕ) :
    (trivialCoefficientHomologyIso R X M n).hom =
      (Hn n).map (TrivialCoefficientHomology.complexIsoTensor R X.obj.carrier M).hom ≫
        (HomologicalComplex.flatCoefficientHomologyIso C
          (HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective C X.property.1)
          X.property.2 M n).hom := rfl

section LieMaps

variable {X Y : Eligible R} [LieRingModule Y.obj.carrier M] [LieModule R Y.obj.carrier M]
  [LieModule.IsTrivial Y.obj.carrier M]

/-- The actual trivial-coefficient chain Lie map uses the canonical exterior map and tensor interchange. -/
def trivialCoefficientLieMap (f : X ⟶ Y) :
    coefficientComplex R X.obj.carrier M ⟶ coefficientComplex R Y.obj.carrier M :=
  (TrivialCoefficientHomology.complexIsoTensor R X.obj.carrier M).hom ≫
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (nativeComplexMap R X.obj.carrier f.hom.lieHom) ≫
        (TrivialCoefficientHomology.complexIsoTensor R Y.obj.carrier M).inv

/-- The actual chain map has the canonical exterior Lie-map tensor on every coefficient degree. -/
theorem trivialCoefficientLieMap_f (f : X ⟶ Y) (n : ℕ) :
    (trivialCoefficientLieMap R M f).f n =
      ModuleCat.ofHom ((exteriorPower.map n f.hom.lieHom.toLinearMap).rTensor M) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a m
  change TensorProduct.comm R M (⋀[R]^n Y.obj.carrier)
    ((TensorProduct.map (LinearMap.id : M →ₗ[R] M)
      (exteriorPower.map n f.hom.lieHom.toLinearMap))
      (TensorProduct.comm R (⋀[R]^n X.obj.carrier) M (a ⊗ₜ[R] m))) = _
  simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.rTensor_tmul]

/-- Actual Lie-map homology maps commute with the earned trivial-coefficient comparisons. -/
@[reassoc] theorem trivialCoefficientHomologyIso_naturality (f : X ⟶ Y) (n : ℕ) :
    (Hn n).map (trivialCoefficientLieMap R M f) ≫
        (trivialCoefficientHomologyIso R Y M n).hom =
      (trivialCoefficientHomologyIso R X M n).hom ≫
        F.map (((functor R).map f).hom n) := by
  let CX := (canonicalChainData R X.obj.carrier).complex
  let CY := (canonicalChainData R Y.obj.carrier).complex
  have hX := HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective
    CX X.property.1
  have hY := HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective
    CY Y.property.1
  have h := HomologicalComplex.flatCoefficientHomologyIso_naturality
    (Q := CX) hX X.property.2 M hY Y.property.2
    (nativeComplexMap R X.obj.carrier f.hom.lieHom) n
  let eX := TrivialCoefficientHomology.complexIsoTensor R X.obj.carrier M
  let eY := TrivialCoefficientHomology.complexIsoTensor R Y.obj.carrier M
  let cX := HomologicalComplex.flatCoefficientHomologyIso CX hX X.property.2 M n
  let cY := HomologicalComplex.flatCoefficientHomologyIso CY hY Y.property.2 M n
  have hi : (Hn n).map eY.inv ≫ (Hn n).map eY.hom ≫ cY.hom = cY.hom := by
    rw [← Category.assoc, ← (Hn n).map_comp, Iso.inv_hom_id,
      (Hn n).map_id, Category.id_comp]
  calc
    _ = (Hn n).map eX.hom ≫
        (Hn n).map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (nativeComplexMap R X.obj.carrier f.hom.lieHom)) ≫
        (Hn n).map eY.inv ≫ (Hn n).map eY.hom ≫ cY.hom := by
      simp only [trivialCoefficientLieMap, trivialCoefficientHomologyIso_hom,
        (Hn n).map_comp, Category.assoc]
    _ = (Hn n).map eX.hom ≫
        (Hn n).map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (nativeComplexMap R X.obj.carrier f.hom.lieHom)) ≫ cY.hom := by rw [hi]
    _ = (Hn n).map eX.hom ≫ cX.hom ≫
        F.map (HomologicalComplex.homologyMap
          (nativeComplexMap R X.obj.carrier f.hom.lieHom) n) := by rw [h]
    _ = _ := rfl

end LieMaps

end ChevalleyEilenberg.HomologyProjectiveFlat
