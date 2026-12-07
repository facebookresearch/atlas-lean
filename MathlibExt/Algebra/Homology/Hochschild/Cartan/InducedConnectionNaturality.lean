/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.DualConnection
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Naturality of the actual induced coefficient connections

The native linear composition maps give pre/postcomposition on
Hom coefficients; the native tensor map gives the balanced tensor
coefficient change. Actual connection intertwiners earn the induced
intertwining equations. The existing coefficient Lie and homology
functors then supply raw/normalized Hochschild naturality in their
explicit native common-height interface.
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
  {M' : Type w₁} [AddCommGroup M'] [Module A M']
  {N' : Type w₂} [AddCommGroup N'] [Module A N']

/-- Actual Hom pre/postcomposition is constructed from native linear composition maps. -/
def homMap (f : M' →ₗ[A] M) (g : N →ₗ[A] N') : (M →ₗ[A] N) →ₗ[A] (M' →ₗ[A] N') :=
  (LinearMap.llcomp A M' N N' g).comp (LinearMap.lcomp A N f)

@[simp]
theorem homMap_apply (f : M' →ₗ[A] M) (g : N →ₗ[A] N') (t : M →ₗ[A] N) (m : M') :
    homMap A f g t m = g (t (f m)) := rfl

end Linear

section Connections

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  {M' : Type w₁} [AddCommGroup M'] [Module k M'] [Module A M']
  [SMulCommClass k A M'] [IsScalarTower k A M']
  {N' : Type w₂} [AddCommGroup N'] [Module k N'] [Module A N']
  [SMulCommClass k A N'] [IsScalarTower k A N']

/-- Actual coefficient intertwiners earn naturality of the induced Hom connection. -/
theorem homConnection_homMap (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM'.map m) = cM.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) (t : M →ₗ[A] N) :
    homMap A f g ((homConnection k A D cM cN).map t) =
      (homConnection k A D cM' cN').map (homMap A f g t) := by
  ext m
  change g (cN.map (t (f m)) - t (cM.map (f m))) =
    cN'.map (g (t (f m))) - g (t (f (cM'.map m)))
  rw [map_sub, hf, ← hg]

/-- Actual coefficient intertwiners earn naturality of the balanced tensor connection. -/
theorem tensorConnection_map (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM.map m) = cM'.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) (x : M ⊗[A] N) :
    TensorProduct.map f g ((tensorConnection k A D cM cN).map x) =
      (tensorConnection k A D cM' cN').map (TensorProduct.map f g x) := by
  refine TensorProduct.inductionOn x (fun m n => ?_) (fun x y hx hy => ?_)
  · rw [tensorConnection_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, tensorConnection_tmul, hf, hg]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

end Connections

section NativeCoefficientMaps

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {M N M' N' : Type (max u v z)}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module k M] [Module k N] [Module k M'] [Module k N']
  [Module A M] [Module A N] [Module A M'] [Module A N']
  [SMulCommClass k A M] [SMulCommClass k A N]
  [SMulCommClass k A M'] [SMulCommClass k A N']
  [IsScalarTower k A M] [IsScalarTower k A N]
  [IsScalarTower k A M'] [IsScalarTower k A N']

/-- The actual native raw coefficient map on Hom modules intertwines the induced Hom Lie chain maps. -/
@[reassoc]
theorem homLieChainMap_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM'.map m) = cM.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) :
    CoefficientLie.chainMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) ≫
        Symmetric.coefficientChainMap (AlgHom.id k A) ((homMap A f g).restrictScalars k)
          (fun a t => (homMap A f g).map_smul a t) =
      Symmetric.coefficientChainMap (AlgHom.id k A) ((homMap A f g).restrictScalars k)
          (fun a t => (homMap A f g).map_smul a t) ≫
        CoefficientLie.chainMap k A (M' →ₗ[A] N') D (homConnection k A D cM' cN') :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) ((homMap A f g).restrictScalars k)
    (fun a t => (homMap A f g).map_smul a t) D D (homConnection k A D cM cN)
    (homConnection k A D cM' cN') (fun _ => rfl) (homConnection_homMap k A D cM cN cM' cN' f g hf hg)

/-- The actual normalized coefficient map on Hom modules has the same induced Lie chain naturality. -/
@[reassoc]
theorem homNormalizedLieChainMap_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM'.map m) = cM.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) :
    CoefficientLie.normalizedChainMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) ≫
        Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((homMap A f g).restrictScalars k)
          (fun a t => (homMap A f g).map_smul a t) =
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((homMap A f g).restrictScalars k)
          (fun a t => (homMap A f g).map_smul a t) ≫
        CoefficientLie.normalizedChainMap k A (M' →ₗ[A] N') D (homConnection k A D cM' cN') :=
  CoefficientLie.normalizedChainMap_naturality (AlgHom.id k A) ((homMap A f g).restrictScalars k)
    (fun a t => (homMap A f g).map_smul a t) D D (homConnection k A D cM cN)
    (homConnection k A D cM' cN') (fun _ => rfl) (homConnection_homMap k A D cM cN cM' cN' f g hf hg)

/-- The actual native tensor coefficient map intertwines the earned tensor Lie chain maps. -/
@[reassoc]
theorem tensorLieChainMap_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM.map m) = cM'.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) :
    CoefficientLie.chainMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) ≫
        Symmetric.coefficientChainMap (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
          (fun a x => (TensorProduct.map f g).map_smul a x) =
      Symmetric.coefficientChainMap (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
          (fun a x => (TensorProduct.map f g).map_smul a x) ≫
        CoefficientLie.chainMap k A (M' ⊗[A] N') D (tensorConnection k A D cM' cN') :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
    (fun a x => (TensorProduct.map f g).map_smul a x) D D (tensorConnection k A D cM cN)
    (tensorConnection k A D cM' cN') (fun _ => rfl) (tensorConnection_map k A D cM cN cM' cN' f g hf hg)

/-- The actual normalized tensor coefficient map retains the same induced Lie naturality. -/
@[reassoc]
theorem tensorNormalizedLieChainMap_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM.map m) = cM'.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) :
    CoefficientLie.normalizedChainMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) ≫
        Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
          (fun a x => (TensorProduct.map f g).map_smul a x) =
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
          (fun a x => (TensorProduct.map f g).map_smul a x) ≫
        CoefficientLie.normalizedChainMap k A (M' ⊗[A] N') D (tensorConnection k A D cM' cN') :=
  CoefficientLie.normalizedChainMap_naturality (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
    (fun a x => (TensorProduct.map f g).map_smul a x) D D (tensorConnection k A D cM cN)
    (tensorConnection k A D cM' cN') (fun _ => rfl) (tensorConnection_map k A D cM cN cM' cN' f g hf hg)

/-- Native Hom coefficient homology maps preserve the actual induced Lie operation. -/
@[reassoc]
theorem homLieHomology_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM'.map m) = cM.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) (i : ℕ) :
    CoefficientLie.homologyMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) i ≫
        HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id k A)
          ((homMap A f g).restrictScalars k) (fun a t => (homMap A f g).map_smul a t)) i =
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id k A)
          ((homMap A f g).restrictScalars k) (fun a t => (homMap A f g).map_smul a t)) i ≫
        CoefficientLie.homologyMap k A (M' →ₗ[A] N') D (homConnection k A D cM' cN') i :=
  CoefficientLie.homologyMap_naturality (AlgHom.id k A) ((homMap A f g).restrictScalars k)
    (fun a t => (homMap A f g).map_smul a t) D D (homConnection k A D cM cN)
    (homConnection k A D cM' cN') (fun _ => rfl) (homConnection_homMap k A D cM cN cM' cN' f g hf hg) i

/-- Native normalized Hom coefficient homology maps retain the same induced operation. -/
@[reassoc]
theorem homNormalizedLieHomology_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM'.map m) = cM.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) (i : ℕ) :
    CoefficientLie.normalizedHomologyMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) i ≫
        HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap (AlgHom.id k A)
          ((homMap A f g).restrictScalars k) (fun a t => (homMap A f g).map_smul a t)) i =
      HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap (AlgHom.id k A)
          ((homMap A f g).restrictScalars k) (fun a t => (homMap A f g).map_smul a t)) i ≫
        CoefficientLie.normalizedHomologyMap k A (M' →ₗ[A] N') D (homConnection k A D cM' cN') i :=
  CoefficientLie.normalizedHomologyMap_naturality (AlgHom.id k A) ((homMap A f g).restrictScalars k)
    (fun a t => (homMap A f g).map_smul a t) D D (homConnection k A D cM cN)
    (homConnection k A D cM' cN') (fun _ => rfl) (homConnection_homMap k A D cM cN cM' cN' f g hf hg) i

/-- Native tensor coefficient homology maps preserve the earned balanced tensor Lie operation. -/
@[reassoc]
theorem tensorLieHomology_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM.map m) = cM'.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) (i : ℕ) :
    CoefficientLie.homologyMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) i ≫
        HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id k A)
          ((TensorProduct.map f g).restrictScalars k) (fun a x => (TensorProduct.map f g).map_smul a x)) i =
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id k A)
          ((TensorProduct.map f g).restrictScalars k) (fun a x => (TensorProduct.map f g).map_smul a x)) i ≫
        CoefficientLie.homologyMap k A (M' ⊗[A] N') D (tensorConnection k A D cM' cN') i :=
  CoefficientLie.homologyMap_naturality (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
    (fun a x => (TensorProduct.map f g).map_smul a x) D D (tensorConnection k A D cM cN)
    (tensorConnection k A D cM' cN') (fun _ => rfl) (tensorConnection_map k A D cM cN cM' cN' f g hf hg) i

/-- Native normalized tensor coefficient homology maps retain the same balanced induced connection. -/
@[reassoc]
theorem tensorNormalizedLieHomology_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cM' : CoefficientConnection k A M' D) (cN' : CoefficientConnection k A N' D)
    (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : ∀ m, f (cM.map m) = cM'.map (f m))
    (hg : ∀ n, g (cN.map n) = cN'.map (g n)) (i : ℕ) :
    CoefficientLie.normalizedHomologyMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) i ≫
        HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap (AlgHom.id k A)
          ((TensorProduct.map f g).restrictScalars k) (fun a x => (TensorProduct.map f g).map_smul a x)) i =
      HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap (AlgHom.id k A)
          ((TensorProduct.map f g).restrictScalars k) (fun a x => (TensorProduct.map f g).map_smul a x)) i ≫
        CoefficientLie.normalizedHomologyMap k A (M' ⊗[A] N') D (tensorConnection k A D cM' cN') i :=
  CoefficientLie.normalizedHomologyMap_naturality (AlgHom.id k A) ((TensorProduct.map f g).restrictScalars k)
    (fun a x => (TensorProduct.map f g).map_smul a x) D D (tensorConnection k A D cM cN)
    (tensorConnection k A D cM' cN') (fun _ => rfl) (tensorConnection_map k A D cM cN cM' cN' f g hf hg) i

end NativeCoefficientMaps

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
