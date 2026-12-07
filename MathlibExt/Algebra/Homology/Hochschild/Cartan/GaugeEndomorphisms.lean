/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeConnectionSpace

/-!
# Gauge covariance and curvature of endomorphism differentiation

The actual A-linear endomorphism derivative is the connection
commutator. Native gauge conjugation transports that derivative.
The discrepancy of its D/E commutator from the specified bracket
connection is the actual commutator with coefficient curvature.
The proof expands the existing coefficient maps and cancels the
cross terms; no flatness or curvature identity is supplied as a field.
-/

@[expose] public noncomputable section

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- Actual endomorphism differentiation is transported by native gauge conjugation. -/
theorem endDerivative_transport (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (t : M →ₗ[A] M) :
    endDerivative k A D (transport k A g D c) (g.conj t) =
      g.conj (endDerivative k A D c t) := by
  ext n
  change g (c.map (g.symm (g (t (g.symm n))))) -
      g (t (g.symm (g (c.map (g.symm n))))) =
    g (c.map (t (g.symm n)) - t (c.map (g.symm n)))
  rw [g.symm_apply_apply, g.symm_apply_apply, map_sub]

/-- The actual curvature of endomorphism differentiation acts by commutator with the coefficient curvature. -/
theorem endDerivative_curvature (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (t : M →ₗ[A] M) :
    endDerivative k A D c (endDerivative k A E e t) -
        endDerivative k A E e (endDerivative k A D c t) - endDerivative k A ⁅D, E⁆ r t =
      (CoefficientConnection.curvature k A M D E c e r).comp t -
        t.comp (CoefficientConnection.curvature k A M D E c e r) := by
  ext m
  change (c.map (e.map (t m) - t (e.map m)) -
      (e.map (t (c.map m)) - t (e.map (c.map m)))) -
    (e.map (c.map (t m) - t (c.map m)) -
      (c.map (t (e.map m)) - t (c.map (e.map m)))) -
    (r.map (t m) - t (r.map m)) =
    (c.map (e.map (t m)) - e.map (c.map (t m)) - r.map (t m)) -
      t (c.map (e.map m) - e.map (c.map m) - r.map m)
  simp only [map_sub]
  abel

/-- Vanishing actual coefficient curvature gives the earned endomorphism bracket equation. -/
theorem endDerivative_bracket_of_curvature_zero (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆)
    (h : CoefficientConnection.curvature k A M D E c e r = 0) (t : M →ₗ[A] M) :
    endDerivative k A D c (endDerivative k A E e t) -
        endDerivative k A E e (endDerivative k A D c t) = endDerivative k A ⁅D, E⁆ r t := by
  have hc := endDerivative_curvature k A D E c e r t
  rw [h, LinearMap.zero_comp, LinearMap.comp_zero, sub_self] at hc
  exact sub_eq_zero.mp hc

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
