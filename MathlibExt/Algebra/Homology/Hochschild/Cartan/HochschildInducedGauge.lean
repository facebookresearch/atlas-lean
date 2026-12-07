/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ProductConnection

/-!
# Actual Hochschild gauge covariance for induced coefficients

The constructed Hom, tensor and dual connections use the original
native coefficient gauge isomorphisms. Their earned connection
transport equations give conjugation of the actual raw/normalized
Lie chain maps and homology maps. Curvature covariance retains
all selected component connections. No derived outcome is an input.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M N M' N' : Type (max u v z)}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module k M] [Module k N] [Module k M'] [Module k N']
  [Module A M] [Module A N] [Module A M'] [Module A N']
  [SMulCommClass k A M] [SMulCommClass k A N]
  [SMulCommClass k A M'] [SMulCommClass k A N']
  [IsScalarTower k A M] [IsScalarTower k A N]
  [IsScalarTower k A M'] [IsScalarTower k A N']

/-- The actual raw induced Hom Lie chain map is conjugated by the native coefficient Hom gauge. -/
theorem homLieChainMap_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) :
    CoefficientLie.chainMap k A (M' →ₗ[A] N') D
        (homConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)) =
      (Gauge.chainIso k A (LinearEquiv.arrowCongr g h)).inv ≫
        CoefficientLie.chainMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) ≫
          (Gauge.chainIso k A (LinearEquiv.arrowCongr g h)).hom := by
  have hc := Gauge.chainMap_conjugation k A (LinearEquiv.arrowCongr g h) D (homConnection k A D cM cN)
  rw [homConnection_gauge] at hc
  exact hc

/-- The normalized induced Hom Lie chain map retains the same actual coefficient gauge conjugation. -/
theorem homNormalizedLieChainMap_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) :
    CoefficientLie.normalizedChainMap k A (M' →ₗ[A] N') D
        (homConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)) =
      (Gauge.normalizedChainIso k A (LinearEquiv.arrowCongr g h)).inv ≫
        CoefficientLie.normalizedChainMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) ≫
          (Gauge.normalizedChainIso k A (LinearEquiv.arrowCongr g h)).hom := by
  have hc := Gauge.normalizedChainMap_conjugation k A (LinearEquiv.arrowCongr g h) D
    (homConnection k A D cM cN)
  rw [homConnection_gauge] at hc
  exact hc

/-- The actual induced Hom Lie operation on Hochschild homology is conjugated by the native gauge image. -/
theorem homLieHomology_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (i : ℕ) :
    CoefficientLie.homologyMap k A (M' →ₗ[A] N') D
        (homConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)) i =
      (Gauge.homologyIso k A (LinearEquiv.arrowCongr g h) i).inv ≫
        CoefficientLie.homologyMap k A (M →ₗ[A] N) D (homConnection k A D cM cN) i ≫
          (Gauge.homologyIso k A (LinearEquiv.arrowCongr g h) i).hom := by
  have hc := Gauge.homology_conjugation k A (LinearEquiv.arrowCongr g h) D (homConnection k A D cM cN) i
  rw [homConnection_gauge] at hc
  exact hc

/-- The actual raw tensor Lie chain map is conjugated through the native tensor coefficient gauge. -/
theorem tensorLieChainMap_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) :
    CoefficientLie.chainMap k A (M' ⊗[A] N') D
        (tensorConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)) =
      (Gauge.chainIso k A (TensorProduct.congr g h)).inv ≫
        CoefficientLie.chainMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) ≫
          (Gauge.chainIso k A (TensorProduct.congr g h)).hom := by
  have hc := Gauge.chainMap_conjugation k A (TensorProduct.congr g h) D (tensorConnection k A D cM cN)
  rw [tensorConnection_gauge] at hc
  exact hc

/-- The actual normalized tensor Lie chain map has the same native coefficient gauge conjugation. -/
theorem tensorNormalizedLieChainMap_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) :
    CoefficientLie.normalizedChainMap k A (M' ⊗[A] N') D
        (tensorConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)) =
      (Gauge.normalizedChainIso k A (TensorProduct.congr g h)).inv ≫
        CoefficientLie.normalizedChainMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) ≫
          (Gauge.normalizedChainIso k A (TensorProduct.congr g h)).hom := by
  have hc := Gauge.normalizedChainMap_conjugation k A (TensorProduct.congr g h) D
    (tensorConnection k A D cM cN)
  rw [tensorConnection_gauge] at hc
  exact hc

/-- The actual tensor Lie homology operation is conjugated through the native coefficient homology gauge. -/
theorem tensorLieHomology_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (i : ℕ) :
    CoefficientLie.homologyMap k A (M' ⊗[A] N') D
        (tensorConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)) i =
      (Gauge.homologyIso k A (TensorProduct.congr g h) i).inv ≫
        CoefficientLie.homologyMap k A (M ⊗[A] N) D (tensorConnection k A D cM cN) i ≫
          (Gauge.homologyIso k A (TensorProduct.congr g h) i).hom := by
  have hc := Gauge.homology_conjugation k A (TensorProduct.congr g h) D (tensorConnection k A D cM cN) i
  rw [tensorConnection_gauge] at hc
  exact hc

/-- The actual dual Lie homology operation uses the native contravariant dual coefficient gauge. -/
theorem dualLieHomology_gauge (g : M ≃ₗ[A] M') (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (i : ℕ) :
    CoefficientLie.homologyMap k A (M' →ₗ[A] A) D (dualConnection k A D (Gauge.transport k A g D c)) i =
      (Gauge.homologyIso k A (LinearEquiv.arrowCongr g (LinearEquiv.refl A A)) i).inv ≫
        CoefficientLie.homologyMap k A (M →ₗ[A] A) D (dualConnection k A D c) i ≫
          (Gauge.homologyIso k A (LinearEquiv.arrowCongr g (LinearEquiv.refl A A)) i).hom := by
  have hc := Gauge.homology_conjugation k A (LinearEquiv.arrowCongr g (LinearEquiv.refl A A)) D
    (dualConnection k A D c) i
  rw [dualConnection_gauge] at hc
  exact hc

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
