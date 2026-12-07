/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.InducedConnectionNaturality

/-!
# Actual evaluation and double-dual coefficient connection maps

Native tensor evaluation preserves the induced Hom/tensor connection
by its explicit evaluation equation. The native double-dual map
likewise intertwines the original and double-dual connections.
No reflexivity, projectivity or double-dual isomorphism is assumed.
Their coefficient Lie naturality uses the existing native maps.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w w' w₁ w₂ z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

section Linear

variable (A : Type v) [CommRing A]
  {M : Type w} [AddCommGroup M] [Module A M]
  {N : Type w'} [AddCommGroup N] [Module A N]

/-- Actual A-balanced evaluation is the native tensor lift of the native identity bilinear map. -/
def evaluationMap : (M →ₗ[A] N) ⊗[A] M →ₗ[A] N :=
  TensorProduct.lift (LinearMap.id : (M →ₗ[A] N) →ₗ[A] M →ₗ[A] N)

@[simp]
theorem evaluationMap_tmul (f : M →ₗ[A] N) (m : M) :
    evaluationMap A (f ⊗ₜ[A] m) = f m := rfl

/-- The actual canonical double-dual map is the native flipped identity linear map. -/
def doubleDualMap : M →ₗ[A] ((M →ₗ[A] A) →ₗ[A] A) :=
  (LinearMap.id : (M →ₗ[A] A) →ₗ[A] M →ₗ[A] A).flip

@[simp]
theorem doubleDualMap_apply (m : M) (f : M →ₗ[A] A) : doubleDualMap A m f = f m := rfl

end Linear

section Connections

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual balanced evaluation map intertwines the induced tensor/Hom connection with the target connection. -/
theorem evaluationMap_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (x : (M →ₗ[A] N) ⊗[A] M) :
    evaluationMap A ((tensorConnection k A D (homConnection k A D cM cN) cM).map x) =
      cN.map (evaluationMap A x) := by
  refine TensorProduct.inductionOn x (fun f m => ?_) (fun x y hx hy => ?_)
  · rw [tensorConnection_tmul, map_add, evaluationMap_tmul, evaluationMap_tmul, evaluationMap_tmul]
    exact evaluation k A D cM cN f m
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The actual double-dual map intertwines coefficient connections without a reflexivity hypothesis. -/
theorem doubleDualMap_connection (D : Derivation k A A) (c : CoefficientConnection k A M D) (m : M) :
    (dualConnection k A D (dualConnection k A D c)).map (doubleDualMap A m) =
      doubleDualMap A (c.map m) := by
  ext f
  change D (f m) - (D (f m) - f (c.map m)) = f (c.map m)
  abel

end Connections

section NativeCoefficientMaps

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {M N : Type (max u v z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [SMulCommClass k A M] [SMulCommClass k A N]
  [IsScalarTower k A M] [IsScalarTower k A N]

/-- Native raw coefficient Lie maps retain the actual induced evaluation connection square. -/
@[reassoc]
theorem evaluationLieChainMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    CoefficientLie.chainMap k A ((M →ₗ[A] N) ⊗[A] M) D
        (tensorConnection k A D (homConnection k A D cM cN) cM) ≫
      Symmetric.coefficientChainMap (AlgHom.id k A) ((evaluationMap A).restrictScalars k)
        (fun a x => (evaluationMap A).map_smul a x) =
      Symmetric.coefficientChainMap (AlgHom.id k A) ((evaluationMap A).restrictScalars k)
        (fun a x => (evaluationMap A).map_smul a x) ≫ CoefficientLie.chainMap k A N D cN :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) ((evaluationMap A).restrictScalars k)
    (fun a x => (evaluationMap A).map_smul a x) D D
    (tensorConnection k A D (homConnection k A D cM cN) cM) cN (fun _ => rfl)
    (evaluationMap_connection k A D cM cN)

/-- The normalized native coefficient Lie maps retain the same actual evaluation square. -/
@[reassoc]
theorem evaluationNormalizedLieChainMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    CoefficientLie.normalizedChainMap k A ((M →ₗ[A] N) ⊗[A] M) D
        (tensorConnection k A D (homConnection k A D cM cN) cM) ≫
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((evaluationMap A).restrictScalars k)
        (fun a x => (evaluationMap A).map_smul a x) =
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((evaluationMap A).restrictScalars k)
        (fun a x => (evaluationMap A).map_smul a x) ≫ CoefficientLie.normalizedChainMap k A N D cN :=
  CoefficientLie.normalizedChainMap_naturality (AlgHom.id k A) ((evaluationMap A).restrictScalars k)
    (fun a x => (evaluationMap A).map_smul a x) D D
    (tensorConnection k A D (homConnection k A D cM cN) cM) cN (fun _ => rfl)
    (evaluationMap_connection k A D cM cN)

/-- The actual native double-dual coefficient map preserves the raw Lie chain operation. -/
@[reassoc]
theorem doubleDualLieChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A M D c ≫
        Symmetric.coefficientChainMap (AlgHom.id k A) ((doubleDualMap A).restrictScalars k)
          (fun a m => (doubleDualMap A).map_smul a m) =
      Symmetric.coefficientChainMap (AlgHom.id k A) ((doubleDualMap A).restrictScalars k)
          (fun a m => (doubleDualMap A).map_smul a m) ≫
        CoefficientLie.chainMap k A ((M →ₗ[A] A) →ₗ[A] A) D (dualConnection k A D (dualConnection k A D c)) :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) ((doubleDualMap A).restrictScalars k)
    (fun a m => (doubleDualMap A).map_smul a m) D D c (dualConnection k A D (dualConnection k A D c))
    (fun _ => rfl) (fun m => (doubleDualMap_connection k A D c m).symm)

end NativeCoefficientMaps

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
