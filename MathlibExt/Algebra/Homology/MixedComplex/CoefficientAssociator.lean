/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Coefficients
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Associating independent mixed-complex coefficients

Combining two coefficient modules agrees with applying their tensor functors successively.
The comparison is the native tensor associator in every chain degree and commutes with `B`.
All three module carrier universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w z

namespace ModuleCat

variable (R : Type u) [CommRing R]

/-- The native tensor associator as a comparison of heterogeneous coefficient functors. -/
@[implicit_reducible]
def tensorAssociatorAt (M : ModuleCat.{v} R) (N : ModuleCat.{w} R) :
    ((tensorBifunctorAt R).obj (tensorObjAt R M N) :
        ModuleCat.{z} R ⥤ ModuleCat.{max v w z} R) ≅
      ((tensorBifunctorAt R).obj N : ModuleCat.{z} R ⥤ ModuleCat.{max w z} R) ⋙
        ((tensorBifunctorAt R).obj M : ModuleCat.{max w z} R ⥤ ModuleCat.{max v w z} R) :=
  NatIso.ofComponents (fun P =>
    { hom := ModuleCat.ofHom (TensorProduct.assoc R M N P).toLinearMap
      inv := ModuleCat.ofHom (TensorProduct.assoc R M N P).symm.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        ext x
        exact (TensorProduct.assoc R M N P).symm_apply_apply x
      inv_hom_id := by
        apply ModuleCat.hom_ext
        ext x
        exact (TensorProduct.assoc R M N P).apply_symm_apply x }) (by
    intro P Q f
    apply ModuleCat.hom_ext
    change (TensorProduct.assoc R M N Q).toLinearMap.comp
        (TensorProduct.map (LinearMap.id : M ⊗[R] N →ₗ[R] M ⊗[R] N) f.hom) =
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M)
        (TensorProduct.map (LinearMap.id : N →ₗ[R] N) f.hom)).comp
          (TensorProduct.assoc R M N P).toLinearMap
    simpa only [TensorProduct.map_id] using
      (TensorProduct.map_map_comp_assoc_eq (LinearMap.id : M →ₗ[R] M)
        (LinearMap.id : N →ₗ[R] N) f.hom).symm)

end ModuleCat

namespace MixedComplex

variable (R : Type u) [CommRing R]

/-- Combine two coefficient modules or apply their actions successively, with the same
chain and mixed operators under the native associator. -/
@[implicit_reducible]
def coefficientAssociator (M : ModuleCat.{v} R) (N : ModuleCat.{w} R) :
    ((coefficientFunctor R).obj (ModuleCat.tensorObjAt R M N) :
        MixedComplex (ModuleCat.{z} R) ⥤ MixedComplex (ModuleCat.{max v w z} R)) ≅
      ((coefficientFunctor R).obj N :
        MixedComplex (ModuleCat.{z} R) ⥤ MixedComplex (ModuleCat.{max w z} R)) ⋙
      ((coefficientFunctor R).obj M :
        MixedComplex (ModuleCat.{max w z} R) ⥤ MixedComplex (ModuleCat.{max v w z} R)) :=
  (ModuleCat.tensorAssociatorAt R M N).mapMixedComplex

/-- The comparison retains the native associator value on pure coefficient tensors. -/
@[simp]
theorem coefficientAssociator_hom_f_tmul (M : ModuleCat.{v} R) (N : ModuleCat.{w} R)
    (K : MixedComplex (ModuleCat.{z} R)) (i : ℕ)
    (m : M) (n : N) (x : K.underlying.X i) :
    (((coefficientAssociator R M N).hom.app K).underlying.f i).hom
        ((m ⊗ₜ[R] n) ⊗ₜ[R] x) =
      m ⊗ₜ[R] (n ⊗ₜ[R] x) :=
  TensorProduct.assoc_tmul (R := R) m n x

end MixedComplex
