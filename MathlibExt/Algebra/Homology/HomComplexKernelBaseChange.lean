/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexKernelLift
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coefficient change of the original homogeneous kernel lift

An additive functor maps an arbitrary homogeneous cochain, without a
cocycle or exactness hypothesis. Its native kernel comparison carries the
mapped original kernel lift to the lift of the mapped cochain. The proof
uses the original kernel inclusions and the native functorial cochain map.

The scalar-extension specialization uses the native extension/restriction
adjunction to earn additivity. No flatness of the coefficient ring, the
source complex, or the augmented complex is assumed. The comparison is an
actual map; it is identified with the native kernel isomorphism when that
particular kernel is preserved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe uC vC uD vD

section AdditiveFunctor

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasFiniteLimits C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasFiniteLimits D]
  (Φ : C ⥤ D) [Φ.Additive]
  {P A B : CochainComplex C ℤ} {n : ℤ}

/-- The mapped annihilation equation uses the native cochain map and the
actual mapped augmentation. It is earned from the original equation. -/
theorem map_augmentation_annihilated (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    (f.map Φ).comp (ofHom ((Φ.mapHomologicalComplex (.up ℤ)).map ε))
      (add_zero n) = 0 := by
  rw [← map_ofHom, ← map_comp, hf, Cochain.map_zero]

/-- The native kernel comparison preserves the original inclusion after
mapping a homogeneous cochain. It does not require preservation of kernels. -/
theorem map_comp_kernelComparison_ι (ε : A ⟶ B) (z : Cochain P (kernel ε) n) :
    ((z.map Φ).comp
        (ofHom (kernelComparison ε (Φ.mapHomologicalComplex (.up ℤ)))) (add_zero n)).comp
      (ofHom (kernel.ι ((Φ.mapHomologicalComplex (.up ℤ)).map ε))) (add_zero n) =
      (z.comp (ofHom (kernel.ι ε)) (add_zero n)).map Φ := by
  rw [comp_assoc_of_second_is_zero_cochain, ← ofHom_comp,
    kernelComparison_comp_ι, ← map_ofHom, ← map_comp]

/-- Mapping the original homogeneous lift and using the native kernel
comparison gives the lift of the actual mapped cochain, in every integer degree. -/
theorem map_liftKernel_comp_kernelComparison (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    ((liftKernel ε f hf).map Φ).comp
        (ofHom (kernelComparison ε (Φ.mapHomologicalComplex (.up ℤ)))) (add_zero n) =
      liftKernel ((Φ.mapHomologicalComplex (.up ℤ)).map ε) (f.map Φ)
        (map_augmentation_annihilated Φ ε f hf) := by
  apply comp_ofHom_kernel_injective ((Φ.mapHomologicalComplex (.up ℤ)).map ε)
  simpa only [liftKernel_comp_ι] using
    map_comp_kernelComparison_ι Φ ε (liftKernel ε f hf)

/-- If the functor preserves this actual kernel diagram, the comparison in
the homogeneous lift law is the hom of the native kernel isomorphism. -/
theorem map_liftKernel_comp_preservesKernelIso (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0)
    [PreservesLimit (parallelPair ε 0) (Φ.mapHomologicalComplex (.up ℤ))] :
    ((liftKernel ε f hf).map Φ).comp
        (ofHom ((PreservesKernel.iso (Φ.mapHomologicalComplex (.up ℤ)) ε).hom))
        (add_zero n) =
      liftKernel ((Φ.mapHomologicalComplex (.up ℤ)).map ε) (f.map Φ)
        (map_augmentation_annihilated Φ ε f hf) := by
  rw [PreservesKernel.iso_hom]
  exact map_liftKernel_comp_kernelComparison Φ ε f hf

end AdditiveFunctor

section ScalarExtension

universe uR uS uM

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

/-- Additivity of native scalar extension follows from its left adjunction
and the native finite-colimit criterion. The module universe is the one used
by the actual extension/restriction adjunction. -/
local instance extendScalars_additive (σ : R →+* S) :
    (ModuleCat.extendScalars.{uR, uS, max uM uS} σ).Additive := by
  exact (CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _) _ (by
    rw [ObjectProperty.preservesFiniteColimits_iff]
    infer_instance)

/-- For any coefficient-ring map, scalar extension transports the original
homogeneous kernel lift through its native kernel comparison. Flatness is not
an input, and the comparison is not asserted to be invertible. -/
theorem extendScalars_liftKernel_comp_kernelComparison (σ : R →+* S)
    {P A B : CochainComplex (ModuleCat.{max uM uS} R) ℤ} {n : ℤ}
    (ε : A ⟶ B) (f : Cochain P A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    ((liftKernel ε f hf).map (ModuleCat.extendScalars.{uR, uS, max uM uS} σ)).comp
        (ofHom (kernelComparison ε
          ((ModuleCat.extendScalars.{uR, uS, max uM uS} σ).mapHomologicalComplex (.up ℤ))))
        (add_zero n) =
      liftKernel
        (((ModuleCat.extendScalars.{uR, uS, max uM uS} σ).mapHomologicalComplex
          (.up ℤ)).map ε)
        (f.map (ModuleCat.extendScalars.{uR, uS, max uM uS} σ))
        (map_augmentation_annihilated
          (ModuleCat.extendScalars.{uR, uS, max uM uS} σ) ε f hf) :=
  map_liftKernel_comp_kernelComparison
    (ModuleCat.extendScalars.{uR, uS, max uM uS} σ) ε f hf

end ScalarExtension

end CochainComplex.HomComplex.Cochain
