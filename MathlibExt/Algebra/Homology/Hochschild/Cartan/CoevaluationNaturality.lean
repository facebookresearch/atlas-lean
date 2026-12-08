/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionCoevaluation

/-!
# Actual finite-projective coevaluation naturality and gauge covariance

Native rank-one tensor maps commute with coefficient postcomposition,
source dual precomposition and gauge conjugation. Injectivity of the
earned tensor–Hom equivalence then gives the actual coevaluation
sliding identity and its gauge image. The coevaluation element is
the native identity preimage, without chosen output isomorphisms.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

variable (A : Type v) [CommRing A]
  {M : Type w} [AddCommGroup M] [Module A M]
  {N : Type w'} [AddCommGroup N] [Module A N]

/-- The actual native rank-one map retains coefficient postcomposition. -/
theorem dualTensorHom_postcompose (f : M →ₗ[A] N) (x : Module.Dual A M ⊗[A] M) :
    dualTensorHom A M N (TensorProduct.map LinearMap.id f x) =
      f.comp (dualTensorHom A M M x) := by
  refine TensorProduct.inductionOn x (fun g m => ?_) (fun x y hx hy => ?_)
  · ext n
    change g n • f m = f (g n • m)
    exact (f.map_smul _ _).symm
  · rw [map_add, map_add, map_add, LinearMap.comp_add, hx, hy]

/-- The actual native rank-one map retains precomposition through the source dual. -/
theorem dualTensorHom_precompose (f : M →ₗ[A] N) (x : Module.Dual A N ⊗[A] N) :
    dualTensorHom A M N (TensorProduct.map f.dualMap LinearMap.id x) =
      (dualTensorHom A N N x).comp f := by
  refine TensorProduct.inductionOn x (fun g n => ?_) (fun x y hx hy => ?_)
  · ext m
    rfl
  · rw [map_add, map_add, map_add, LinearMap.add_comp, hx, hy]

/-- Native gauge maps retain the actual conjugation of the rank-one coefficient map. -/
theorem dualTensorHom_gauge (g : M ≃ₗ[A] N) (x : Module.Dual A M ⊗[A] M) :
    dualTensorHom A N N (TensorProduct.map g.symm.toLinearMap.dualMap g.toLinearMap x) =
      g.conj (dualTensorHom A M M x) := by
  refine TensorProduct.inductionOn x (fun f m => ?_) (fun x y hx hy => ?_)
  · ext n
    change f (g.symm n) • g m = g (f (g.symm n) • m)
    exact (g.map_smul _ _).symm
  · rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Module.Finite A M] [Module.Projective A M]
  [Module.Finite A N] [Module.Projective A N]

/-- The actual canonical coevaluation elements satisfy the coefficient sliding identity. -/
theorem coevaluation_sliding (f : M →ₗ[A] N) :
    TensorProduct.map LinearMap.id f (coevaluation A M) =
      TensorProduct.map f.dualMap LinearMap.id (coevaluation A N) := by
  apply (dualTensorHomEquiv A M N).injective
  change dualTensorHom A M N (TensorProduct.map LinearMap.id f (coevaluation A M)) =
    dualTensorHom A M N (TensorProduct.map f.dualMap LinearMap.id (coevaluation A N))
  rw [dualTensorHom_postcompose, dualTensorHom_precompose, dualTensorHom_coevaluation,
    dualTensorHom_coevaluation, LinearMap.comp_id, LinearMap.id_comp]

/-- The actual finite-projective coevaluation is carried to the target canonical coevaluation by the native gauge map. -/
theorem coevaluation_gauge (g : M ≃ₗ[A] N) :
    TensorProduct.map g.symm.toLinearMap.dualMap g.toLinearMap (coevaluation A M) = coevaluation A N := by
  apply (dualTensorHomEquiv A N N).injective
  change dualTensorHom A N N (TensorProduct.map g.symm.toLinearMap.dualMap g.toLinearMap (coevaluation A M)) =
    dualTensorHom A N N (coevaluation A N)
  rw [dualTensorHom_gauge, dualTensorHom_coevaluation, dualTensorHom_coevaluation, LinearEquiv.conj_id]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
