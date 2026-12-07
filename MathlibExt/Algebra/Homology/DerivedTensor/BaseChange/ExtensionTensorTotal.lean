/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.TensorTotalProjection

/-!
# Actual scalar extension preserves tensor totals and their unit

Native scalar extension is a left adjoint, so it preserves all total-fiber coproducts.
The actual module scalar-distribution comparison therefore totalizes to an isomorphism
between extension of a tensor total and the tensor of the extended complexes. This holds
for arbitrary unbounded complexes and nonflat scalar homomorphisms. It is an actual complex
isomorphism and makes no assertion that extension preserves arbitrary cochain QIs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

local instance extensionModules_additive (f : R →+* S) :
    (extendModules.{u, u, 0} f).Additive := extendModules_additive.{u, u, 0} f

/-- Native left-adjoint scalar extension preserves every infinite total-degree coproduct. -/
theorem extension_preservesTotalCoproducts (f : R →+* S) (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete (HomologicalComplex₂.TotalFiber
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) n))
      (ModuleCat.extendScalars f) := by
  infer_instance

/-- Actual module tensor distribution commutes with both bicomplex differentials. -/
def extensionTensorBicomplexIso (f : R →+* S) (P L : Complex R) :
    HomologicalComplex₂.mapBicomplex (extendModules.{u, u, 0} f) (tensorBicomplex P L) ≅
      tensorBicomplex ((extension f).obj P) ((extension f).obj L) := by
  letI := extendModules_additive.{u, u, 0} f
  exact HomologicalComplex.Hom.isoOfComponents
    (fun i => HomologicalComplex.Hom.isoOfComponents
      (fun j => extensionTensorIso f (P.X i) (L.X j)) (fun j k _ => by
        simpa only [Functor.map_id, id_tensorHom] using
          (extensionTensorIso_naturality f (𝟙 (P.X i)) (L.d j k)).symm))
    (fun i k _ => by
      ext j
      simpa only [Functor.map_id, tensorHom_id] using
        (extensionTensorIso_naturality f (P.d i k) (𝟙 (L.X j))).symm)

/-- The actual scalar-extension tensor comparison totalizes over all infinite fibers.
No coefficient support condition or scalar-flatness premise is supplied. -/
def extensionTensorTotalIso (f : R →+* S) (P L : Complex R) :
    (extension f).obj (P ⊗ L) ≅ (extension f).obj P ⊗ (extension f).obj L := by
  letI := extendModules_additive.{u, u, 0} f
  exact HomologicalComplex₂.mapTotalIso (extendModules.{u, u, 0} f) (ComplexShape.up ℤ)
      (tensorBicomplex P L) ≪≫
    HomologicalComplex₂.total.mapIso (extensionTensorBicomplexIso f P L) (ComplexShape.up ℤ)

/-- Actual native scalar extension carries the cochain coefficient unit to the target unit. -/
def extensionComplexUnitIso (f : R →+* S) :
    (extension f).obj (𝟙_ (Complex R)) ≅ 𝟙_ (Complex S) := by
  letI := extendModules_additive.{u, u, 0} f
  exact (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars f)
      (ComplexShape.up ℤ) 0).app (𝟙_ (ModuleCat.{u} R)) ≪≫
    (CochainComplex.singleFunctor (ModuleCat.{u} S) 0).mapIso (extensionModuleUnitIso f)

end ModuleCat.DerivedTensor.BaseChange
