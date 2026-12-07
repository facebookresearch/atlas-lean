/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieUniverses

/-!
# Transporting actual coefficient connections by A-linear equivalences

For an A-linear equivalence g : M≃N, the transported D-connection
has map g ∇ g⁻¹. A-linearity of g and g⁻¹ transports the original
module Leibniz rule. Identity, inverse and composition laws are
proved on these actual coefficient maps, retaining independent
ground, algebra and coefficient carrier universes.
-/

@[expose] public noncomputable section

universe u v w w' w''

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- Equality of the actual coefficient map determines a connection; the remaining field is a proof. -/
theorem ext_map {D : Derivation k A A} {c e : CoefficientConnection k A M D}
    (h : c.map = e.map) : c = e := by
  cases c with
  | mk cm hc =>
    cases e with
    | mk em he =>
      dsimp at h
      subst em
      rfl

/-- The transported connection is constructed from the actual A-linear equivalence and module Leibniz. -/
def transport (g : M ≃ₗ[A] N) (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientConnection k A N D where
  map := (g.restrictScalars k).conj c.map
  leibniz a n := by
    change g (c.map (g.symm (a • n))) = D a • n + a • g (c.map (g.symm n))
    rw [g.symm.map_smul, c.leibniz, map_add, g.map_smul, g.map_smul, g.apply_symm_apply]

/-- The transport map retains its actual conjugation formula. -/
@[simp]
theorem transport_map_apply (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (n : N) :
    (transport k A g D c).map n = g (c.map (g.symm n)) := rfl

/-- The equivalence intertwines the original and transported coefficient connections. -/
theorem intertwines (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (m : M) :
    g (c.map m) = (transport k A g D c).map (g m) := by
  rw [transport_map_apply, g.symm_apply_apply]

/-- Transport by the identity equivalence leaves the actual connection unchanged. -/
theorem transport_refl (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    transport k A (LinearEquiv.refl A M) D c = c := by
  apply ext_map k A
  ext m
  rfl

/-- Transport back along the inverse equivalence recovers the original coefficient connection. -/
theorem transport_symm (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    transport k A g.symm D (transport k A g D c) = c := by
  apply ext_map k A
  ext m
  simp only [transport_map_apply, LinearEquiv.symm_symm, g.symm_apply_apply]

variable {P : Type w''} [AddCommGroup P] [Module k P] [Module A P]
  [SMulCommClass k A P] [IsScalarTower k A P]

/-- Successive transports are transport by the actual composite A-linear equivalence. -/
theorem transport_trans (g : M ≃ₗ[A] N) (h : N ≃ₗ[A] P) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    transport k A h D (transport k A g D c) = transport k A (g.trans h) D c := by
  apply ext_map k A
  ext p
  rfl

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
