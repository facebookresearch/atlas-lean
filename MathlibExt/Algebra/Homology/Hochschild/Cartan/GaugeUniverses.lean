/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugePotential

/-!
# Actual coefficient gauge transport at independent carrier heights

The native ULift module equivalences lift an A-linear gauge while
retaining its original values. The already earned lifted connection
commutes with that transport. Native coefficient and homology
isomorphisms then supply the actual conjugation equations at a
common explicit lift height, without adding global instances.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w w' z l l'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

section Linear

variable (A : Type v) [CommRing A]
  {M : Type w} [AddCommGroup M] [Module A M]
  {N : Type w'} [AddCommGroup N] [Module A N]

/-- The actual lifted gauge uses only the existing native ULift linear equivalences. -/
def liftGauge (g : M ≃ₗ[A] N) : ULift.{l} M ≃ₗ[A] ULift.{l'} N :=
  (ULift.moduleEquiv : ULift.{l} M ≃ₗ[A] M).trans
    (g.trans (ULift.moduleEquiv : ULift.{l'} N ≃ₗ[A] N).symm)

@[simp]
theorem liftGauge_apply (g : M ≃ₗ[A] N) (m : ULift.{l} M) :
    (liftGauge A g : ULift.{l} M ≃ₗ[A] ULift.{l'} N) m = ULift.up (g m.down) := rfl

@[simp]
theorem liftGauge_symm_apply (g : M ≃ₗ[A] N) (n : ULift.{l'} N) :
    (liftGauge A g : ULift.{l} M ≃ₗ[A] ULift.{l'} N).symm n = ULift.up (g.symm n.down) := rfl

end Linear

section Connections

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- Lifting the actual coefficient connection commutes with transport by the actual lifted gauge. -/
theorem transport_lift (g : M ≃ₗ[A] N) (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    transport k A (liftGauge A g : ULift.{l} M ≃ₗ[A] ULift.{l'} N) D
        (CoefficientLie.liftConnection k A M D c) =
      (CoefficientLie.liftConnection k A N D (transport k A g D c) :
        CoefficientConnection k A (ULift.{l'} N) D) := by
  apply ext_map k A
  ext n
  simp only [transport_map_apply, CoefficientLie.liftConnection_map_apply,
    liftGauge_apply, liftGauge_symm_apply]

local notation "M'" => ULift.{max u v w w' z} M
local notation "N'" => ULift.{max u v w w' z} N

/-- The actual raw coefficient gauge isomorphism at one explicit common height. -/
def chainIsoAt (g : M ≃ₗ[A] N) : Symmetric.chainComplex k A M' ≅ Symmetric.chainComplex k A N' :=
  chainIso k A (liftGauge A g)

/-- The actual normalized coefficient gauge isomorphism at that same common height. -/
def normalizedChainIsoAt (g : M ≃ₗ[A] N) :
    Symmetric.normalizedChainComplex k A M' ≅ Symmetric.normalizedChainComplex k A N' :=
  normalizedChainIso k A (liftGauge A g)

/-- Every original coefficient value is retained in the actual lifted raw tensor map. -/
theorem chainIsoAt_f_tprod (g : M ≃ₗ[A] N) (n : ℕ) (m : M) (a : Fin n → A) :
    (((chainIsoAt k A g).hom).f n).hom (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      ULift.up (g m) ⊗ₜ[k] PiTensorProduct.tprod k a := by
  simpa only [chainIsoAt, chainIso, liftGauge_apply] using
    rawMap_f_tprod k A (liftGauge A g) n (ULift.up m : M') a

/-- The same original values are retained in the actual lifted normalized tensor map. -/
theorem normalizedChainIsoAt_f_tprod (g : M ≃ₗ[A] N) (n : ℕ) (m : M) (a : Fin n → A) :
    (((normalizedChainIsoAt k A g).hom).f n).hom
        (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      ULift.up (g m) ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i)) := by
  simpa only [normalizedChainIsoAt, normalizedChainIso, liftGauge_apply] using
    normalizedMap_f_tprod k A (liftGauge A g) n (ULift.up m : M') a

/-- Independent-height coefficient Lie maps have the actual raw gauge conjugation equation after lifting. -/
theorem chainMap_conjugationAt (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    CoefficientLie.chainMap k A N' D (CoefficientLie.liftConnection k A N D (transport k A g D c)) =
      (chainIsoAt k A g).inv ≫ CoefficientLie.chainMap k A M' D
        (CoefficientLie.liftConnection k A M D c) ≫ (chainIsoAt k A g).hom := by
  have h := chainMap_conjugation k A (liftGauge A g : M' ≃ₗ[A] N') D
    (CoefficientLie.liftConnection k A M D c : CoefficientConnection k A M' D)
  rw [transport_lift] at h
  exact h

/-- The actual normalized Lie chain maps retain the same independent-height conjugation. -/
theorem normalizedChainMap_conjugationAt (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    CoefficientLie.normalizedChainMap k A N' D
        (CoefficientLie.liftConnection k A N D (transport k A g D c)) =
      (normalizedChainIsoAt k A g).inv ≫ CoefficientLie.normalizedChainMap k A M' D
        (CoefficientLie.liftConnection k A M D c) ≫ (normalizedChainIsoAt k A g).hom := by
  have h := normalizedChainMap_conjugation k A (liftGauge A g : M' ≃ₗ[A] N') D
    (CoefficientLie.liftConnection k A M D c : CoefficientConnection k A M' D)
  rw [transport_lift] at h
  exact h

/-- The actual raw homology gauge isomorphism for independently sized original coefficient carriers. -/
def homologyIsoAt (g : M ≃ₗ[A] N) (n : ℕ) :
    (Symmetric.chainComplex k A M').homology n ≅ (Symmetric.chainComplex k A N').homology n :=
  homologyIso k A (liftGauge A g) n

/-- The actual normalized homology gauge isomorphism at the same independent-height interface. -/
def normalizedHomologyIsoAt (g : M ≃ₗ[A] N) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A M').homology n ≅
      (Symmetric.normalizedChainComplex k A N').homology n :=
  normalizedHomologyIso k A (liftGauge A g) n

/-- Independent-height Lie homology operations have the actual gauge conjugation equation. -/
theorem homology_conjugationAt (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : ℕ) :
    CoefficientLie.homologyMap k A N' D
        (CoefficientLie.liftConnection k A N D (transport k A g D c)) n =
      (homologyIsoAt k A g n).inv ≫ CoefficientLie.homologyMap k A M' D
        (CoefficientLie.liftConnection k A M D c) n ≫ (homologyIsoAt k A g n).hom := by
  have h := homology_conjugation k A (liftGauge A g : M' ≃ₗ[A] N') D
    (CoefficientLie.liftConnection k A M D c : CoefficientConnection k A M' D) n
  rw [transport_lift] at h
  exact h

end Connections

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
