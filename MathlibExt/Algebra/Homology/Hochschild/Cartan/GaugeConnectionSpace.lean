/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeUniverses

/-!
# Actual connection spaces and relative gauge potentials

A specified D-connection gives an actual equivalence between the
other D-connections and A-linear coefficient endomorphisms, by
subtraction and addition of the reference connection. Transport by
an A-linear gauge is an actual equivalence of connection spaces.
The relative potential is conjugated when both the connection and
its reference are transported. These equivalences are earned from
the coefficient maps; no homology outcome is an input.
-/

@[expose] public noncomputable section

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual inverse-gauge transport makes transport an equivalence of coefficient connection spaces. -/
def transportEquiv (g : M ≃ₗ[A] N) (D : Derivation k A A) :
    CoefficientConnection k A M D ≃ CoefficientConnection k A N D where
  toFun := transport k A g D
  invFun := transport k A g.symm D
  left_inv := transport_symm k A g D
  right_inv c := by simpa only [LinearEquiv.symm_symm] using transport_symm k A g.symm D c

/-- An actual connection is reconstructed from its A-linear difference from the reference connection. -/
theorem addEnd_difference_reference (D : Derivation k A A)
    (reference c : CoefficientConnection k A M D) :
    CoefficientConnection.addEnd k A M D reference
        (CoefficientConnection.difference k A M D c reference) = c := by
  apply ext_map k A
  ext m
  change reference.map m + (c.map m - reference.map m) = c.map m
  abel

/-- A chosen actual reference connection gives the exact coefficient-potential coordinate equivalence. -/
def relativePotentialEquiv (D : Derivation k A A) (reference : CoefficientConnection k A M D) :
    CoefficientConnection k A M D ≃ (M →ₗ[A] M) where
  toFun c := CoefficientConnection.difference k A M D c reference
  invFun t := CoefficientConnection.addEnd k A M D reference t
  left_inv := addEnd_difference_reference k A D reference
  right_inv := CoefficientConnection.addEnd_difference k A M D reference

/-- Transport of both actual connections conjugates their relative coefficient potential. -/
theorem relativePotential_transport (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (reference c : CoefficientConnection k A M D) :
    relativePotentialEquiv k A D (transport k A g D reference) (transport k A g D c) =
      g.conj (relativePotentialEquiv k A D reference c) :=
  transport_difference k A g D c reference

/-- The native gauge shift is precisely the relative potential from the original actual connection. -/
theorem shift_relativePotential (g : M ≃ₗ[A] M) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    relativePotentialEquiv k A D c (transport k A g D c) = shift k A g D c := rfl

/-- The inverse connection chart retains the actual addition of an A-linear endomorphism. -/
theorem relativePotentialEquiv_symm_apply (D : Derivation k A A)
    (reference : CoefficientConnection k A M D) (t : M →ₗ[A] M) :
    (relativePotentialEquiv k A D reference).symm t =
      CoefficientConnection.addEnd k A M D reference t := rfl

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
