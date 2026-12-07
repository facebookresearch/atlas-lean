/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeMorphisms

/-!
# Actual A-linear gauge shifts of a coefficient connection

The commutator of a connection with an A-linear endomorphism is
A-linear: the two D(a)-terms cancel by module Leibniz. Its actual
product rule gives endomorphism differentiation. The gauge shift
∇ᵍ−∇ is the A-linear difference of the two connections and equals
−(∇g−g∇)g⁻¹. It satisfies the actual composition cocycle law for
the native conjugation action on A-linear endomorphisms.
-/

@[expose] public noncomputable section

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The actual connection commutator with an A-linear endomorphism is earned to be A-linear. -/
def endDerivative (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (t : M →ₗ[A] M) : M →ₗ[A] M where
  toFun m := c.map (t m) - t (c.map m)
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    rw [t.map_smul, c.leibniz, c.leibniz, map_add, t.map_smul, t.map_smul, smul_sub]
    abel

/-- Ground restriction preserves the literal connection commutator. -/
theorem endDerivative_restrictScalars (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (t : M →ₗ[A] M) :
    (endDerivative k A D c t).restrictScalars k =
      c.map.comp (t.restrictScalars k) - (t.restrictScalars k).comp c.map :=
  LinearMap.ext (fun _ => rfl)

/-- Differentiating A-linear endomorphism composition obeys the actual product rule. -/
theorem endDerivative_comp (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (s t : M →ₗ[A] M) :
    endDerivative k A D c (s.comp t) =
      (endDerivative k A D c s).comp t + s.comp (endDerivative k A D c t) := by
  ext m
  change c.map (s (t m)) - s (t (c.map m)) =
    (c.map (s (t m)) - s (c.map (t m))) + s (c.map (t m) - t (c.map m))
  rw [map_sub]
  abel

/-- The actual identity endomorphism has zero covariant derivative. -/
theorem endDerivative_id (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    endDerivative k A D c (LinearMap.id : M →ₗ[A] M) = 0 := by
  ext m
  exact sub_self _

/-- The actual A-linear gauge potential is the difference ∇ᵍ−∇. -/
def shift (g : M ≃ₗ[A] M) (D : Derivation k A A) (c : CoefficientConnection k A M D) : M →ₗ[A] M :=
  CoefficientConnection.difference k A M D (transport k A g D c) c

/-- Adding the actual gauge shift reconstructs the transported connection. -/
theorem transport_eq_addShift (g : M ≃ₗ[A] M) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    transport k A g D c = CoefficientConnection.addEnd k A M D c (shift k A g D c) := by
  apply ext_map k A
  ext m
  change (transport k A g D c).map m =
    c.map m + ((transport k A g D c).map m - c.map m)
  abel

/-- The actual gauge shift is minus the differentiated gauge followed by its actual inverse. -/
theorem shift_eq_neg_endDerivative (g : M ≃ₗ[A] M) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    shift k A g D c = -((endDerivative k A D c g.toLinearMap).comp g.symm.toLinearMap) := by
  ext m
  change g (c.map (g.symm m)) - c.map m =
    -(c.map (g (g.symm m)) - g (c.map (g.symm m)))
  rw [g.apply_symm_apply]
  abel

/-- The identity gauge has zero actual shift. -/
theorem shift_refl (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    shift k A (LinearEquiv.refl A M) D c = 0 := by
  ext m
  change (transport k A (LinearEquiv.refl A M) D c).map m - c.map m = 0
  rw [transport_refl, sub_self]

/-- Gauge shifts obey the actual composition cocycle law for native endomorphism conjugation. -/
theorem shift_trans (g h : M ≃ₗ[A] M) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    shift k A (g.trans h) D c = shift k A h D c + h.conj (shift k A g D c) := by
  ext m
  change (transport k A (g.trans h) D c).map m - c.map m =
    ((transport k A h D c).map m - c.map m) +
      h ((transport k A g D c).map (h.symm m) - c.map (h.symm m))
  rw [← transport_trans, transport_map_apply, map_sub]
  abel

/-- The actual inverse-gauge shift is determined by the original shift and native conjugation. -/
theorem shift_symm (g : M ≃ₗ[A] M) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    shift k A g.symm D c = -(g.symm.conj (shift k A g D c)) := by
  have h := shift_trans k A g g.symm D c
  have hg : g.trans g.symm = LinearEquiv.refl A M := by ext m; exact g.symm_apply_apply m
  rw [hg, shift_refl] at h
  ext m
  have hm := DFunLike.congr_fun h m
  change 0 = shift k A g.symm D c m + g.symm.conj (shift k A g D c) m at hm
  change shift k A g.symm D c m = -(g.symm.conj (shift k A g D c) m)
  calc
    _ = (shift k A g.symm D c m + g.symm.conj (shift k A g D c) m) -
        g.symm.conj (shift k A g D c) m := by abel
    _ = _ := by rw [← hm, zero_sub]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
