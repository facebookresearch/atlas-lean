/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeChainIso

/-!
# Gauge covariance of the actual coefficient Cartan maps

The specified A-linear equivalence intertwines the original and
transported connections. The canonical coefficient naturality
theorems therefore give strict raw and normalized Lie squares.
The native coefficient isomorphisms turn those squares into actual
conjugation equations. Contraction and curvature retain their
original coefficient maps, signs and chosen connection data.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M N : Type (max u v z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [SMulCommClass k A M] [SMulCommClass k A N]
  [IsScalarTower k A M] [IsScalarTower k A N]

/-- The native raw Lie chain maps have their actual gauge square. -/
@[reassoc]
theorem chainMap_square (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A M D c ≫ (chainIso k A g).hom =
      (chainIso k A g).hom ≫ CoefficientLie.chainMap k A N D (transport k A g D c) :=
  CoefficientLie.chainMap_naturality (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m) D D c (transport k A g D c) (fun _ => rfl)
    (intertwines k A g D c)

/-- The actual normalized coefficient Lie chain maps have the same strict gauge square. -/
@[reassoc]
theorem normalizedChainMap_square (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    CoefficientLie.normalizedChainMap k A M D c ≫ (normalizedChainIso k A g).hom =
      (normalizedChainIso k A g).hom ≫
        CoefficientLie.normalizedChainMap k A N D (transport k A g D c) :=
  CoefficientLie.normalizedChainMap_naturality (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m) D D c (transport k A g D c) (fun _ => rfl)
    (intertwines k A g D c)

/-- The transported raw Lie chain map is the actual conjugated original chain map. -/
theorem chainMap_conjugation (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A N D (transport k A g D c) =
      (chainIso k A g).inv ≫ CoefficientLie.chainMap k A M D c ≫ (chainIso k A g).hom := by
  have h := congrArg (fun f => (chainIso k A g).inv ≫ f) (chainMap_square k A g D c)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.symm

/-- The actual normalized Lie chain operation is conjugated by the native normalized gauge isomorphism. -/
theorem normalizedChainMap_conjugation (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    CoefficientLie.normalizedChainMap k A N D (transport k A g D c) =
      (normalizedChainIso k A g).inv ≫ CoefficientLie.normalizedChainMap k A M D c ≫
        (normalizedChainIso k A g).hom := by
  have h := congrArg (fun f => (normalizedChainIso k A g).inv ≫ f)
    (normalizedChainMap_square k A g D c)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.symm

/-- Conjugating an A-linear endomorphism gives exactly the transported zero-derivation connection. -/
theorem transport_zeroConnection (g : M ≃ₗ[A] N) (t : M →ₗ[A] M) :
    transport k A g 0 (CoefficientLie.zeroConnection k A M t) =
      CoefficientLie.zeroConnection k A N (g.conj t) := by
  apply ext_map k A
  ext n
  rfl

/-- The actual coefficient endomorphism chain map is conjugated by the gauge isomorphism. -/
theorem endChainMap_conjugation (g : M ≃ₗ[A] N) (t : M →ₗ[A] M) :
    CoefficientLie.endChainMap k A N (g.conj t) =
      (chainIso k A g).inv ≫ CoefficientLie.endChainMap k A M t ≫ (chainIso k A g).hom := by
  have h := chainMap_conjugation k A g 0 (CoefficientLie.zeroConnection k A M t)
  rw [transport_zeroConnection] at h
  exact h

/-- The same actual conjugation holds on the normalized coefficient chain complex. -/
theorem normalizedEndChainMap_conjugation (g : M ≃ₗ[A] N) (t : M →ₗ[A] M) :
    CoefficientLie.normalizedEndChainMap k A N (g.conj t) =
      (normalizedChainIso k A g).inv ≫ CoefficientLie.normalizedEndChainMap k A M t ≫
        (normalizedChainIso k A g).hom := by
  have h := normalizedChainMap_conjugation k A g 0 (CoefficientLie.zeroConnection k A M t)
  rw [transport_zeroConnection] at h
  exact h

/-- The actual curvature chain action is conjugated, with all three connection maps transported. -/
theorem curvature_chainMap_conjugation (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientLie.endChainMap k A N (CoefficientConnection.curvature k A N D E
        (transport k A g D c) (transport k A g E e) (transport k A g ⁅D, E⁆ r)) =
      (chainIso k A g).inv ≫ CoefficientLie.endChainMap k A M
        (CoefficientConnection.curvature k A M D E c e r) ≫ (chainIso k A g).hom := by
  rw [curvature_conjugation, endChainMap_conjugation]

/-- The normalized curvature action retains the actual gauge conjugation equation. -/
theorem curvature_normalizedChainMap_conjugation (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientLie.normalizedEndChainMap k A N (CoefficientConnection.curvature k A N D E
        (transport k A g D c) (transport k A g E e) (transport k A g ⁅D, E⁆ r)) =
      (normalizedChainIso k A g).inv ≫ CoefficientLie.normalizedEndChainMap k A M
        (CoefficientConnection.curvature k A M D E c e r) ≫ (normalizedChainIso k A g).hom := by
  rw [curvature_conjugation, normalizedEndChainMap_conjugation]

/-- The actual last-factor contraction has its strict raw coefficient gauge square. -/
@[reassoc]
theorem contraction_square (g : M ≃ₗ[A] N) (E : Derivation k A A) (n : ℕ) :
    Coefficients.contraction k A M E n ≫ (chainIso k A g).hom.f n =
      (chainIso k A g).hom.f (n + 1) ≫ Coefficients.contraction k A N E n :=
  (Coefficients.coefficientChainMap_contraction (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m) E E (fun _ => rfl) n).symm

/-- The actual normalized last-factor contraction has the same gauge square and degree. -/
@[reassoc]
theorem normalized_contraction_square (g : M ≃ₗ[A] N) (E : Derivation k A A) (n : ℕ) :
    Coefficients.normalizedContraction k A M E n ≫ (normalizedChainIso k A g).hom.f n =
      (normalizedChainIso k A g).hom.f (n + 1) ≫ Coefficients.normalizedContraction k A N E n :=
  (Coefficients.normalizedCoefficientMap_contraction (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m) E E (fun _ => rfl) n).symm

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
