/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeCovariance

/-!
# Actual gauge isomorphisms and covariance on Hochschild homology

The homology isomorphisms are native images of the earned coefficient
chain isomorphisms. Their conjugation equations follow from the strict
chain-map equations. Contraction retains its incoming degree n+1,
and the actual normalization map preserves the gauge squares.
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

local notation "H" => HomologicalComplex.homologyFunctor (ModuleCat.{max u v z} k) (ComplexShape.down ℕ)

/-- The actual raw coefficient gauge isomorphism on the existing Hochschild homology objects. -/
def homologyIso (g : M ≃ₗ[A] N) (n : ℕ) :
    (Symmetric.chainComplex k A M).homology n ≅ (Symmetric.chainComplex k A N).homology n :=
  (H n).mapIso (chainIso k A g)

/-- The actual normalized gauge isomorphism on the existing normalized homology objects. -/
def normalizedHomologyIso (g : M ≃ₗ[A] N) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A M).homology n ≅
      (Symmetric.normalizedChainComplex k A N).homology n :=
  (H n).mapIso (normalizedChainIso k A g)

/-- Native homology sends the actual raw Lie gauge square to the actual homology square. -/
@[reassoc]
theorem homology_square (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.homologyMap k A M D c n ≫ (homologyIso k A g n).hom =
      (homologyIso k A g n).hom ≫ CoefficientLie.homologyMap k A N D (transport k A g D c) n := by
  have h := congrArg (H n).map (chainMap_square k A g D c)
  simpa only [Functor.map_comp, CoefficientLie.homologyMap, homologyIso] using h

/-- The actual normalized homology maps retain the gauge square. -/
@[reassoc]
theorem normalized_homology_square (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.normalizedHomologyMap k A M D c n ≫ (normalizedHomologyIso k A g n).hom =
      (normalizedHomologyIso k A g n).hom ≫
        CoefficientLie.normalizedHomologyMap k A N D (transport k A g D c) n := by
  have h := congrArg (H n).map (normalizedChainMap_square k A g D c)
  simpa only [Functor.map_comp, CoefficientLie.normalizedHomologyMap, normalizedHomologyIso] using h

/-- The transported raw homology operation is the actual conjugated original operation. -/
theorem homology_conjugation (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.homologyMap k A N D (transport k A g D c) n =
      (homologyIso k A g n).inv ≫ CoefficientLie.homologyMap k A M D c n ≫
        (homologyIso k A g n).hom := by
  have h := congrArg (H n).map (chainMap_conjugation k A g D c)
  simpa only [Functor.map_comp, CoefficientLie.homologyMap, homologyIso] using h

/-- The actual normalized homology Lie operation is likewise conjugated. -/
theorem normalized_homology_conjugation (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.normalizedHomologyMap k A N D (transport k A g D c) n =
      (normalizedHomologyIso k A g n).inv ≫ CoefficientLie.normalizedHomologyMap k A M D c n ≫
        (normalizedHomologyIso k A g n).hom := by
  have h := congrArg (H n).map (normalizedChainMap_conjugation k A g D c)
  simpa only [Functor.map_comp, CoefficientLie.normalizedHomologyMap, normalizedHomologyIso] using h

/-- The actual raw curvature action on homology is conjugated, with every selected connection transported. -/
theorem curvature_homology_conjugation (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (n : ℕ) :
    CoefficientLie.endHomologyMap k A N (CoefficientConnection.curvature k A N D E
        (transport k A g D c) (transport k A g E e) (transport k A g ⁅D, E⁆ r)) n =
      (homologyIso k A g n).inv ≫ CoefficientLie.endHomologyMap k A M
        (CoefficientConnection.curvature k A M D E c e r) n ≫ (homologyIso k A g n).hom := by
  have h := congrArg (H n).map (curvature_chainMap_conjugation k A g D E c e r)
  simpa only [Functor.map_comp, CoefficientLie.endHomologyMap, homologyIso] using h

/-- The normalized curvature homology action has the same actual conjugation equation. -/
theorem curvature_normalizedHomology_conjugation (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (n : ℕ) :
    CoefficientLie.normalizedEndHomologyMap k A N (CoefficientConnection.curvature k A N D E
        (transport k A g D c) (transport k A g E e) (transport k A g ⁅D, E⁆ r)) n =
      (normalizedHomologyIso k A g n).inv ≫ CoefficientLie.normalizedEndHomologyMap k A M
        (CoefficientConnection.curvature k A M D E c e r) n ≫ (normalizedHomologyIso k A g n).hom := by
  have h := congrArg (H n).map (curvature_normalizedChainMap_conjugation k A g D E c e r)
  simpa only [Functor.map_comp, CoefficientLie.normalizedEndHomologyMap, normalizedHomologyIso] using h

/-- The actual raw degree-lowering homology contraction commutes with the coefficient gauge isomorphism. -/
@[reassoc]
theorem homology_contraction_square (g : M ≃ₗ[A] N) (E : Derivation k A A) (n : ℕ) :
    Coefficients.homologyContraction k A M E n ≫ (homologyIso k A g n).hom =
      (homologyIso k A g (n + 1)).hom ≫ Coefficients.homologyContraction k A N E n :=
  Coefficients.homologyContraction_naturality (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m) E E (fun _ => rfl) n

/-- The normalized homology contraction has the same actual gauge square. -/
@[reassoc]
theorem normalized_homology_contraction_square (g : M ≃ₗ[A] N) (E : Derivation k A A) (n : ℕ) :
    Coefficients.normalizedHomologyContraction k A M E n ≫ (normalizedHomologyIso k A g n).hom =
      (normalizedHomologyIso k A g (n + 1)).hom ≫ Coefficients.normalizedHomologyContraction k A N E n :=
  Coefficients.normalizedHomologyContraction_naturality (AlgHom.id k A) (g.restrictScalars k).toLinearMap
    (fun a m => g.map_smul a m) E E (fun _ => rfl) n

/-- Native normalization preserves the actual coefficient gauge isomorphisms on homology. -/
@[reassoc]
theorem normalization_homologyIso (g : M ≃ₗ[A] N) (n : ℕ) :
    HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) n ≫
        (normalizedHomologyIso k A g n).hom =
      (homologyIso k A g n).hom ≫
        HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A N) n := by
  have h := congrArg (H n).map (normalization_chainIso k A g)
  simpa only [Functor.map_comp, homologyIso, normalizedHomologyIso] using h

variable {P : Type (max u v z)} [AddCommGroup P] [Module k P] [Module A P]
  [SMulCommClass k A P] [IsScalarTower k A P]

/-- The actual raw homology isomorphisms compose along the actual coefficient gauges. -/
theorem homologyIso_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) (n : ℕ) :
    homologyIso k A (g.trans h) n = homologyIso k A g n ≪≫ homologyIso k A h n := by
  apply Iso.ext
  change (H n).map (rawMap k A (g.trans h)) = (H n).map (rawMap k A g) ≫ (H n).map (rawMap k A h)
  rw [← Functor.map_comp, rawMap_trans]

/-- The normalized homology isomorphisms retain the same actual gauge composition. -/
theorem normalizedHomologyIso_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) (n : ℕ) :
    normalizedHomologyIso k A (g.trans h) n =
      normalizedHomologyIso k A g n ≪≫ normalizedHomologyIso k A h n := by
  apply Iso.ext
  change (H n).map (normalizedMap k A (g.trans h)) =
    (H n).map (normalizedMap k A g) ≫ (H n).map (normalizedMap k A h)
  rw [← Functor.map_comp, normalizedMap_trans]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
