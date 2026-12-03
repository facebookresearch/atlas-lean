/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler
public import Mathlib.Algebra.DualNumber

/-!
# Tangent vectors of a local algebra as dual-number points

Let `R` be a local `k`-algebra whose residue field is `k`. The `k`-linear forms on the cotangent
space `𝔪/𝔪²` of `R` correspond to the `k`-algebra maps `φ : R → k[ε]` with `φ(𝔪) ⊆ εk`: a form
`f` gives `r ↦ c(r) + f[r - c(r)] ε`, where `c(r) ∈ k` lifts the residue of `r`, and `φ` gives
`[m] ↦` the `ε`-coefficient of `φ m`.

## Main results

* `IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber`.
-/

public noncomputable section

namespace IsLocalRing

open TrivSqZeroExt CotangentSpaceKaehler

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

namespace CotangentSpaceDualNumber

variable (hres : Function.Surjective (algebraMap k (ResidueField R)))

include hres in
-- On `𝔪/𝔪²`, an element of `R` acts as its residue `c(r) ∈ k`.
private lemma smul_eq_lift_smul (r : R) (v : CotangentSpace R) : r • v = lift hres r • v := by
  obtain ⟨n, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  rw [← algebraMap_smul R (lift hres r), ← sub_eq_zero, ← sub_smul, ← map_smul,
    Ideal.toCotangent_eq_zero, Submodule.coe_smul, smul_eq_mul, pow_two]
  exact Ideal.mul_mem_mul (sub_lift_mem hres r) n.2

-- The dual-number point `r ↦ c(r) + f[r - c(r)] ε` of a form `f` on `𝔪/𝔪²`.
private def toAlgHom (f : Module.Dual k (CotangentSpace R)) : R →ₐ[k] DualNumber k where
  toFun r := inl (lift hres r) + inr (f (derivation hres r))
  map_one' := by
    rw [show lift hres 1 = 1 by rw [lift_eq_iff, map_one, map_one], Derivation.map_one_eq_zero,
      map_zero, inr_zero, add_zero, inl_one]
  map_mul' r s := by
    rw [Derivation.leibniz, smul_eq_lift_smul hres r, smul_eq_lift_smul hres s, map_add,
      map_smul, map_smul, lift_mul]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  map_zero' := by
    rw [show lift hres 0 = 0 from lift_of_mem hres (maximalIdeal R).zero_mem, map_zero, map_zero,
      inl_zero, inr_zero, add_zero]
  map_add' r s := by
    rw [lift_add, map_add, map_add, inl_add, inr_add]
    abel
  commutes' c := by
    rw [lift_algebraMap, Derivation.map_algebraMap, map_zero, inr_zero, add_zero]
    rfl

private lemma fst_toAlgHom (f : Module.Dual k (CotangentSpace R)) (r : R) :
    (toAlgHom hres f r).fst = lift hres r := by
  simp [toAlgHom]

private lemma snd_toAlgHom (f : Module.Dual k (CotangentSpace R)) (r : R) :
    (toAlgHom hres f r).snd = f (derivation hres r) := by
  simp [toAlgHom]

include hres in
-- A `k`-algebra map `R → k[ε]` with `φ(𝔪) ⊆ εk` has constant term `c(r)`.
lemma fst_eq_lift (φ : R →ₐ[k] DualNumber k) (hφ : ∀ m ∈ maximalIdeal R, (φ m).fst = 0)
    (r : R) : (φ r).fst = lift hres r := by
  have h := hφ _ (sub_lift_mem hres r)
  rw [map_sub, fst_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h

-- The `R`-linear map `𝔪 → κ`, `m ↦` the `ε`-coefficient of `φ m`.
private def sndLinear (φ : R →ₐ[k] DualNumber k) (hφ : ∀ m ∈ maximalIdeal R, (φ m).fst = 0) :
    maximalIdeal R →ₗ[R] ResidueField R where
  toFun m := algebraMap k _ (φ m).snd
  map_add' m n := by simp
  map_smul' r m := by
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, snd_mul, fst_eq_lift hres φ hφ, hφ _ m.2,
      smul_eq_mul, MulOpposite.op_zero, zero_smul, add_zero, map_mul, algebraMap_lift]
    rfl

-- The form `[m] ↦` the `ε`-coefficient of `φ m` on `𝔪/𝔪²`.
private def toDual (φ : R →ₐ[k] DualNumber k) (hφ : ∀ m ∈ maximalIdeal R, (φ m).fst = 0) :
    Module.Dual k (CotangentSpace R) :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField R))
      ⟨(algebraMap k (ResidueField R)).injective, hres⟩).symm.toLinearMap ∘ₗ
    ((maximalIdeal R • ⊤ : Submodule R (maximalIdeal R)).liftQ (sndLinear hres φ hφ) (by
      refine Submodule.smul_le.2 fun a ha n _ => ?_
      change algebraMap k _ (φ (a • n : maximalIdeal R)).snd = 0
      rw [Submodule.coe_smul, smul_eq_mul, map_mul, snd_mul, hφ _ ha, hφ _ n.2, zero_smul,
        MulOpposite.op_zero, zero_smul, add_zero, map_zero])).restrictScalars k

private lemma toDual_toCotangent (φ : R →ₐ[k] DualNumber k)
    (hφ : ∀ m ∈ maximalIdeal R, (φ m).fst = 0) (m : maximalIdeal R) :
    toDual hres φ hφ ((maximalIdeal R).toCotangent m) = (φ m).snd := by
  change (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField R))
      ⟨(algebraMap k (ResidueField R)).injective, hres⟩).symm
    (algebraMap k (ResidueField R) (φ m).snd) = _
  rw [LinearEquiv.symm_apply_eq]
  rfl

end CotangentSpaceDualNumber

open CotangentSpaceDualNumber in
-- The `k`-linear forms on `𝔪/𝔪²` of a local `k`-algebra with residue field `k` are its
-- `k`-algebra maps to the dual numbers `k[ε]` mapping `𝔪` into `εk`.
def dualCotangentSpaceEquivAlgHomDualNumber
    (hres : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.Dual k (CotangentSpace R) ≃
      {φ : R →ₐ[k] DualNumber k // ∀ m ∈ maximalIdeal R, (φ m).fst = 0} where
  toFun f := ⟨toAlgHom hres f, fun m hm => by rw [fst_toAlgHom, lift_of_mem hres hm]⟩
  invFun φ := toDual hres φ.1 φ.2
  left_inv f := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    rw [toDual_toCotangent, snd_toAlgHom, derivation_of_mem]
  right_inv φ := by
    refine Subtype.ext (AlgHom.ext fun r => ?_)
    ext
    · rw [fst_toAlgHom, fst_eq_lift hres φ.1 φ.2]
    · rw [snd_toAlgHom]
      change toDual hres φ.1 φ.2 ((maximalIdeal R).toCotangent ⟨_, sub_lift_mem hres r⟩) = _
      rw [toDual_toCotangent, map_sub, snd_sub, AlgHom.commutes, algebraMap_eq_inl, snd_inl,
        sub_zero]

end IsLocalRing
