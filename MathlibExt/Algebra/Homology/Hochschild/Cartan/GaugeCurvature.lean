/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeTransport

/-!
# Gauge covariance of earned connection brackets and curvature

Conjugating the two connection maps conjugates their actual bracket.
The A-linear difference of same-derivation connections and the actual
curvature are likewise conjugated by the specified equivalence.
Vanishing curvature is therefore preserved in both directions; no
flatness or prescribed bracket action is an input field.
-/

@[expose] public noncomputable section

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual earned connection bracket transports through the specified gauge. -/
theorem transport_bracket (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) :
    transport k A g ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) =
      CoefficientConnection.bracket k A N D E (transport k A g D c) (transport k A g E e) := by
  apply ext_map k A
  ext n
  simp only [transport_map_apply, CoefficientConnection.bracket_map,
    LinearMap.sub_apply, LinearMap.comp_apply, map_sub, g.symm_apply_apply]

/-- The actual A-linear coefficient difference is conjugated by gauge transport. -/
theorem transport_difference (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c e : CoefficientConnection k A M D) :
    CoefficientConnection.difference k A N D (transport k A g D c) (transport k A g D e) =
      g.conj (CoefficientConnection.difference k A M D c e) := by
  ext n
  change g (c.map (g.symm n)) - g (e.map (g.symm n)) =
    g (c.map (g.symm n) - e.map (g.symm n))
  exact (map_sub g _ _).symm

/-- Curvature is the actual conjugated A-linear endomorphism, with every chosen connection transported. -/
theorem curvature_conjugation (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientConnection.curvature k A N D E (transport k A g D c)
        (transport k A g E e) (transport k A g ⁅D, E⁆ r) =
      g.conj (CoefficientConnection.curvature k A M D E c e r) := by
  dsimp only [CoefficientConnection.curvature]
  rw [← transport_bracket, transport_difference]

/-- Gauge transport preserves and reflects vanishing of the actual curvature. -/
theorem curvature_zero_iff (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientConnection.curvature k A N D E (transport k A g D c)
        (transport k A g E e) (transport k A g ⁅D, E⁆ r) = 0 ↔
      CoefficientConnection.curvature k A M D E c e r = 0 := by
  rw [curvature_conjugation]
  constructor
  · intro h
    ext m
    have hm := DFunLike.congr_fun h (g m)
    apply g.injective
    simpa only [LinearEquiv.conj_apply_apply, g.symm_apply_apply, LinearMap.zero_apply, map_zero] using hm
  · intro h
    ext n
    simp only [LinearEquiv.conj_apply_apply, h, LinearMap.zero_apply, map_zero]

/-- Adding an actual A-linear potential commutes with transport, with the potential conjugated. -/
theorem transport_addEnd (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (t : M →ₗ[A] M) :
    transport k A g D (CoefficientConnection.addEnd k A M D c t) =
      CoefficientConnection.addEnd k A N D (transport k A g D c) (g.conj t) := by
  apply ext_map k A
  ext n
  change g (c.map (g.symm n) + t (g.symm n)) =
    g (c.map (g.symm n)) + g (t (g.symm n))
  exact map_add g _ _

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
