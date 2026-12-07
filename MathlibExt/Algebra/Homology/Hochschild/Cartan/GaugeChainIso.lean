/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeCurvature

/-!
# Actual gauge isomorphisms of coefficient Hochschild complexes

The raw and normalized maps are the existing native coefficient maps
for id_A and the ground restriction of the A-linear equivalence.
Their native identity and composition laws earn the inverse maps.
Normalization retains its existing strict coefficient-map square.
No new Hochschild objects or differentials are constructed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M N P : Type (max u v z)} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P] [Module A M] [Module A N] [Module A P]
  [SMulCommClass k A M] [SMulCommClass k A N] [SMulCommClass k A P]
  [IsScalarTower k A M] [IsScalarTower k A N] [IsScalarTower k A P]

/-- The actual native coefficient chain map associated to the specified gauge. -/
def rawMap (g : M ≃ₗ[A] N) : Symmetric.chainComplex k A M ⟶ Symmetric.chainComplex k A N :=
  Symmetric.coefficientChainMap.{u, v, v, z} (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m)

/-- The actual normalized coefficient map associated to the same gauge. -/
def normalizedMap (g : M ≃ₗ[A] N) :
    Symmetric.normalizedChainComplex k A M ⟶ Symmetric.normalizedChainComplex k A N :=
  Symmetric.normalizedCoefficientMap.{u, v, v, z} (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m)

/-- The raw gauge map changes only the actual coefficient head. -/
theorem rawMap_f_tprod (g : M ≃ₗ[A] N) (n : ℕ) (m : M) (a : Fin n → A) :
    ((rawMap k A g).f n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      g m ⊗ₜ[k] PiTensorProduct.tprod k a := by
  simpa only [rawMap, Symmetric.coefficientChainMap_f, ModuleCat.hom_ofHom,
    ModuleCat.Algebra.Hochschild.linearMap_tprod, AlgHom.id_apply]

/-- The normalized gauge map retains all represented quotient-tail factors. -/
theorem normalizedMap_f_tprod (g : M ≃ₗ[A] N) (n : ℕ) (m : M) (a : Fin n → A) :
    ((normalizedMap k A g).f n).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      g m ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i)) := by
  simpa only [normalizedMap, AlgHom.id_apply] using Symmetric.normalizedCoefficientMap_f_tprod
    (AlgHom.id k A) (g.restrictScalars k).toLinearMap (fun a m => g.map_smul a m) n m a

/-- The native raw coefficient map of the identity gauge is the identity chain map. -/
theorem rawMap_refl : rawMap k A (LinearEquiv.refl A M) = 𝟙 (Symmetric.chainComplex k A M) := by
  exact Symmetric.coefficientChainMap_id

/-- The native normalized coefficient map of the identity gauge is the identity. -/
theorem normalizedMap_refl :
    normalizedMap k A (LinearEquiv.refl A M) = 𝟙 (Symmetric.normalizedChainComplex k A M) := by
  exact Symmetric.normalizedCoefficientMap_id

/-- Native raw coefficient maps compose along the actual composition of gauges. -/
@[reassoc]
theorem rawMap_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) :
    rawMap k A g ≫ rawMap k A h = rawMap k A (g.trans h) := by
  unfold rawMap
  rw [Symmetric.coefficientChainMap_comp]
  have hm : (h.restrictScalars k).toLinearMap.comp (g.restrictScalars k).toLinearMap =
      ((g.trans h).restrictScalars k).toLinearMap := rfl
  have ha : (AlgHom.id k A).comp (AlgHom.id k A) = AlgHom.id k A := by ext a; rfl
  rw [hm, ha]

/-- Native normalized coefficient maps have the same actual gauge composition law. -/
@[reassoc]
theorem normalizedMap_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) :
    normalizedMap k A g ≫ normalizedMap k A h = normalizedMap k A (g.trans h) := by
  unfold normalizedMap
  rw [Symmetric.normalizedCoefficientMap_comp]
  have hm : (h.restrictScalars k).toLinearMap.comp (g.restrictScalars k).toLinearMap =
      ((g.trans h).restrictScalars k).toLinearMap := rfl
  have ha : (AlgHom.id k A).comp (AlgHom.id k A) = AlgHom.id k A := by ext a; rfl
  rw [hm, ha]

/-- The actual raw coefficient gauge isomorphism is earned from native coefficient-map composition. -/
def chainIso (g : M ≃ₗ[A] N) : Symmetric.chainComplex k A M ≅ Symmetric.chainComplex k A N where
  hom := rawMap k A g
  inv := rawMap k A g.symm
  hom_inv_id := by
    rw [rawMap_trans]
    have h : g.trans g.symm = LinearEquiv.refl A M := by ext m; exact g.symm_apply_apply m
    rw [h, rawMap_refl]
  inv_hom_id := by
    rw [rawMap_trans]
    have h : g.symm.trans g = LinearEquiv.refl A N := by ext n; exact g.apply_symm_apply n
    rw [h, rawMap_refl]

/-- The actual normalized coefficient gauge isomorphism uses the same native inverse maps. -/
def normalizedChainIso (g : M ≃ₗ[A] N) :
    Symmetric.normalizedChainComplex k A M ≅ Symmetric.normalizedChainComplex k A N where
  hom := normalizedMap k A g
  inv := normalizedMap k A g.symm
  hom_inv_id := by
    rw [normalizedMap_trans]
    have h : g.trans g.symm = LinearEquiv.refl A M := by ext m; exact g.symm_apply_apply m
    rw [h, normalizedMap_refl]
  inv_hom_id := by
    rw [normalizedMap_trans]
    have h : g.symm.trans g = LinearEquiv.refl A N := by ext n; exact g.apply_symm_apply n
    rw [h, normalizedMap_refl]

/-- The actual raw coefficient gauge isomorphisms compose with the specified gauges. -/
theorem chainIso_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) :
    chainIso k A (g.trans h) = chainIso k A g ≪≫ chainIso k A h := by
  apply Iso.ext
  exact (rawMap_trans k A g h).symm

/-- The actual normalized gauge isomorphisms have the same composition law. -/
theorem normalizedChainIso_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) :
    normalizedChainIso k A (g.trans h) = normalizedChainIso k A g ≪≫ normalizedChainIso k A h := by
  apply Iso.ext
  exact (normalizedMap_trans k A g h).symm

/-- The native normalization chain map has its actual strict gauge square. -/
@[reassoc]
theorem normalization_chainIso (g : M ≃ₗ[A] N) :
    Symmetric.normalizationProjection k A M ≫ (normalizedChainIso k A g).hom =
      (chainIso k A g).hom ≫ Symmetric.normalizationProjection k A N :=
  Symmetric.normalizationProjection_coefficientMap (AlgHom.id k A)
    (g.restrictScalars k).toLinearMap (fun a m => g.map_smul a m)

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
