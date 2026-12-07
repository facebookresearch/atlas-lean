/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeRegular

/-!
# Transporting actual connection intertwiners

The native linear arrow equivalence transports an A-linear map f
to h f g⁻¹. If f intertwines the specified coefficient connections,
the transported map intertwines the transported connections. Native
coefficient-map composition earns the raw and normalized commuting
squares, without a new coefficient or Hochschild engine.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w' w'' w₁ w₂ w₃ z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

section Linear

variable (A : Type v) [CommRing A]
  {M : Type w} {N : Type w'} {P : Type w''} {M' : Type w₁} {N' : Type w₂} {P' : Type w₃}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module A M] [Module A N] [Module A P] [Module A M'] [Module A N'] [Module A P']

/-- The actual transported A-linear map is the native arrow equivalence. -/
abbrev transportMap (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N') (f : M →ₗ[A] N) : M' →ₗ[A] N' :=
  LinearEquiv.arrowCongr g h f

@[simp]
theorem transportMap_apply (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N') (f : M →ₗ[A] N) (m : M') :
    transportMap A g h f m = h (f (g.symm m)) := rfl

/-- Native arrow transport preserves actual composition of coefficient maps. -/
theorem transportMap_comp (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N') (q : P ≃ₗ[A] P')
    (f : M →ₗ[A] N) (f' : N →ₗ[A] P) :
    transportMap A g q (f'.comp f) = (transportMap A h q f').comp (transportMap A g h f) :=
  LinearEquiv.arrowCongr_comp g h q f f'

/-- The actual identity coefficient map transports to the identity. -/
theorem transportMap_id (g : M ≃ₗ[A] M') :
    transportMap A g g (LinearMap.id : M →ₗ[A] M) = LinearMap.id :=
  LinearEquiv.conj_id g

end Linear

section Connections

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} {N : Type w'} {M' : Type w₁} {N' : Type w₂}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module k M] [Module k N] [Module k M'] [Module k N']
  [Module A M] [Module A N] [Module A M'] [Module A N']
  [SMulCommClass k A M] [SMulCommClass k A N]
  [SMulCommClass k A M'] [SMulCommClass k A N']
  [IsScalarTower k A M] [IsScalarTower k A N]
  [IsScalarTower k A M'] [IsScalarTower k A N']

/-- The actual transported coefficient map intertwines the transported connections. -/
theorem transportMap_intertwines (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N') (f : M →ₗ[A] N)
    (D : Derivation k A A) (c : CoefficientConnection k A M D) (e : CoefficientConnection k A N D)
    (hf : ∀ m, f (c.map m) = e.map (f m)) (m : M') :
    transportMap A g h f ((transport k A g D c).map m) =
      (transport k A h D e).map (transportMap A g h f m) := by
  simp only [transportMap_apply, transport_map_apply, g.symm_apply_apply,
    h.symm_apply_apply, hf]

end Connections

section NativeCoefficientMaps

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M N M' N' : Type (max u v z)}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module k M] [Module k N] [Module k M'] [Module k N']
  [Module A M] [Module A N] [Module A M'] [Module A N']
  [SMulCommClass k A M] [SMulCommClass k A N]
  [SMulCommClass k A M'] [SMulCommClass k A N']
  [IsScalarTower k A M] [IsScalarTower k A N]
  [IsScalarTower k A M'] [IsScalarTower k A N']

/-- Native raw coefficient maps form the actual square of a transported coefficient map. -/
@[reassoc]
theorem raw_transportMap_square (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N') (f : M →ₗ[A] N) :
    rawMap k A g ≫ Symmetric.coefficientChainMap (AlgHom.id k A)
        ((transportMap A g h f).restrictScalars k) (fun a m => (transportMap A g h f).map_smul a m) =
      Symmetric.coefficientChainMap (AlgHom.id k A) (f.restrictScalars k)
        (fun a m => f.map_smul a m) ≫ rawMap k A h := by
  unfold rawMap
  rw [Symmetric.coefficientChainMap_comp, Symmetric.coefficientChainMap_comp]
  have hm : ((transportMap A g h f).restrictScalars k).comp (g.restrictScalars k).toLinearMap =
      (h.restrictScalars k).toLinearMap.comp (f.restrictScalars k) := by
    ext m
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, transportMap_apply,
      g.symm_apply_apply]
  rw [hm]

/-- Native normalized coefficient maps retain that same actual transport square. -/
@[reassoc]
theorem normalized_transportMap_square (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N') (f : M →ₗ[A] N) :
    normalizedMap k A g ≫ Symmetric.normalizedCoefficientMap (AlgHom.id k A)
        ((transportMap A g h f).restrictScalars k) (fun a m => (transportMap A g h f).map_smul a m) =
      Symmetric.normalizedCoefficientMap (AlgHom.id k A) (f.restrictScalars k)
        (fun a m => f.map_smul a m) ≫ normalizedMap k A h := by
  unfold normalizedMap
  rw [Symmetric.normalizedCoefficientMap_comp, Symmetric.normalizedCoefficientMap_comp]
  have hm : ((transportMap A g h f).restrictScalars k).comp (g.restrictScalars k).toLinearMap =
      (h.restrictScalars k).toLinearMap.comp (f.restrictScalars k) := by
    ext m
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, transportMap_apply,
      g.symm_apply_apply]
  rw [hm]

end NativeCoefficientMaps

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
