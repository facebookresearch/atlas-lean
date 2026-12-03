/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
import MathlibExt.RingTheory.RamificationInertia.LowerRamificationFiltration

namespace MathlibExt.RingTheory

open Ideal IsLocalRing PowerSeries
open scoped PowerSeries

section Rescaling

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "S" => PowerSeries (ZMod 3)
local notation "U" => (ZMod 3)ˣ

noncomputable local instance scalingAction : MulSemiringAction U S where
  smul u := rescale (u : ZMod 3)
  one_smul f := by change rescale (1 : ZMod 3) f = f; rw [rescale_one]; rfl
  mul_smul u v f := by
    change rescale ((↑(u * v) : ZMod 3)) f = rescale (u : ZMod 3) (rescale (v : ZMod 3) f)
    rw [rescale_rescale, Units.val_mul, mul_comm]
  smul_zero u := map_zero (rescale (u : ZMod 3))
  smul_add u := map_add (rescale (u : ZMod 3))
  smul_one u := map_one (rescale (u : ZMod 3))
  smul_mul u := map_mul (rescale (u : ZMod 3))

-- Use the same action for inertia and for the coefficient calculations, rather than scalar
-- multiplication by units, which also acts on the series ring.
noncomputable local instance (priority := high) : MulAction U S := scalingAction.toMulAction

noncomputable local instance (priority := high) : SMul U S where
  smul u := rescale (u : ZMod 3)

local notation "F" => ramificationGroup U (maximalIdeal S)

private theorem coeff_smul (u : U) (f : S) (n : ℕ) :
    coeff n (u • f) = (u : ZMod 3) ^ n * coeff n f :=
  coeff_rescale f (u : ZMod 3) n

-- The exponent at -1 is zero, so even the nonidentity rescaling belongs.
example : F (-1) = ⊤ := by
  ext u
  rw [mem_ramificationGroup]
  simp

-- Every rescaling fixes the constant coefficient, hence acts trivially on the residue field.
private theorem zero_eq_top : F 0 = ⊤ := by
  ext u
  rw [mem_ramificationGroup, show ((0 : ℤ) + 1).toNat = 1 by decide, pow_one]
  refine iff_of_true (fun f => ?_) (Subgroup.mem_top u)
  rw [maximalIdeal_eq_span_X, Ideal.mem_span_singleton, X_dvd_iff,
    ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul, pow_zero, one_mul, sub_self]

example : F 0 = inertia U (maximalIdeal S) := by
  ext u
  rw [mem_ramificationGroup, mem_inertia, show ((0 : ℤ) + 1).toNat = 1 by decide, pow_one]

-- From index 1 on, testing on X forces the scaling unit to be 1 (look at coefficient 1).
private theorem tail_eq_bot (i : ℤ) (hi : 1 ≤ i) : F i = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun u hu => ?_
  have hx := mem_ramificationGroup.mp hu (X : S)
  rw [maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    X_pow_dvd_iff] at hx
  have hc := hx 1 (by omega)
  rw [map_sub, coeff_smul, pow_one, coeff_X, ite_eq_left rfl, mul_one] at hc
  exact Units.ext (sub_eq_zero.mp hc)

-- Thus there is a strict drop between 0 and 1. Normality also follows independently from
-- commutativity of the scaling group, at every index.
example : F 1 < F 0 := by
  have hmem : (-1 : U) ∈ F 0 := zero_eq_top ▸ Subgroup.mem_top _
  rw [tail_eq_bot 1 le_rfl]
  refine bot_lt_iff_ne_bot.mpr fun h => ?_
  have hx := Subgroup.mem_bot.mp (h ▸ hmem)
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  exact hne (congrArg Units.val hx)

example (i : ℤ) : (F i).Normal :=
  ⟨fun u hu g => by simpa only [mul_comm g u, mul_assoc, mul_inv_cancel, mul_one] using hu⟩

end Rescaling

-- The field-level client uses the canonical Gal(L/K) action on the ring of integers.
-- Faithfulness on that ring is derived from faithfulness on its fraction field.
example (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsGalois K L] [FiniteDimensional K L] :
    let B := ↥(integralClosure A L)
    letI := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
    let P := maximalIdeal B
    let F := ramificationGroup (L ≃ₐ[K] L) P
    Antitone F ∧ (∀ i, (F i).Normal) ∧ F (-1) = ⊤ ∧ F 0 = inertia (L ≃ₐ[K] L) P ∧
      ∃ N : ℤ, ∀ i, N ≤ i → F i = ⊥ := by
  let B := ↥(integralClosure A L)
  let _ := IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K L B
  let _ := integralClosure.isFractionRing_of_finite_extension (A := A) K L
  let _ := IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A B K L
  let _ : FaithfulSMul (L ≃ₐ[K] L) B := IsGaloisGroup.faithful A
  exact lower_ramification_filtration (L ≃ₐ[K] L) B

end MathlibExt.RingTheory
