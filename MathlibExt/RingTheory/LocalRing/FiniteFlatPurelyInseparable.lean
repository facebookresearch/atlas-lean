/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite flat algebras with local generic fibre

Let `R` be an integrally closed local domain with fraction field `K` (for example a discrete
valuation ring), and `A` a finite flat `R`-algebra such that `K ⊗[R] A` is a local ring whose
residue field is purely inseparable over `K`. Then `A` is a local ring, and every element of `A`
has a `q ^ n`-th power congruent modulo the maximal ideal of `A` to an element of `R`, with `q`
the exponential characteristic of `K`.

Let `q` be the exponential characteristic of `K`. Each element of `A` has a `q ^ n`-th power whose
image in the residue field `L` of `K ⊗[R] A` lies in `K`; being integral over `R`, it lies in `R`.
The kernel of `A → L` consists of nilpotent elements, since `A` embeds in the artinian local ring
`K ⊗[R] A`. So an element of `A` is a unit as soon as the corresponding element of `R` is, and
`(1 - a) ^ q ^ n` corresponds to `1 - r` when `a ^ q ^ n` corresponds to `r`.

## Main results

* `isLocalRing_and_pow_sub_algebraMap_mem_nonunits`
-/

@[expose] public section

open TensorProduct

variable {R K A : Type*} [CommRing R] [IsIntegrallyClosed R] [IsLocalRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A] [Module.Finite R A]
  [Module.Flat R A]

omit [IsIntegrallyClosed R] [IsLocalRing R] [Module.Finite R A] in
-- A flat algebra over a domain embeds in its base change to the fraction field.
private theorem injective_includeRight_of_flat :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := A) (Algebra.linearMap R K)
    (IsFractionRing.injective R K)
  intro a b hab
  apply (TensorProduct.lid R A).symm.injective
  apply h
  simpa using hab

/-- **Finite flat algebras with local generic fibre.** Let `R` be an integrally closed local
domain with fraction field `K` (for example a discrete valuation ring), and let `A` be a finite
flat `R`-algebra such that `K ⊗[R] A` is a local ring whose residue field is purely inseparable
over `K`. Then `A` is a local ring, and for every `a : A` some power `a ^ q ^ n`, with `q` the
exponential characteristic of `K`, is congruent modulo the maximal ideal of `A` to an element of
`R`.

Source: B. Conrad, *Minimal models for elliptic curves* (21 November 2015), §3, p. 6, as motivation:
the step through which Stein factorization gives the geometric connectedness of the special fibre
over a discrete valuation ring. -/
theorem isLocalRing_and_pow_sub_algebraMap_mem_nonunits [IsLocalRing (K ⊗[R] A)]
    [IsPurelyInseparable K (IsLocalRing.ResidueField (K ⊗[R] A))] :
    IsLocalRing A ∧ ∀ a : A, ∃ (n : ℕ) (r : R),
      a ^ ringExpChar K ^ n - algebraMap R A r ∈ nonunits A := by
  set L := IsLocalRing.ResidueField (K ⊗[R] A)
  set q := ringExpChar K
  have : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
  -- the map `A → L`
  let φ : A →ₐ[R] L :=
    (IsScalarTower.toAlgHom R (K ⊗[R] A) L).comp Algebra.TensorProduct.includeRight
  have : Nontrivial A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A).toRingHom.domain_nontrivial
  have : IsArtinianRing (K ⊗[R] A) := IsArtinianRing.of_finite K _
  -- the kernel of `φ` consists of nilpotent elements
  have hker : ∀ a, φ a = 0 → IsNilpotent a := by
    intro a ha
    have hm : (1 : K) ⊗ₜ[R] a ∈ IsLocalRing.maximalIdeal (K ⊗[R] A) :=
      (IsLocalRing.residue_eq_zero_iff _).mp ha
    obtain ⟨N, hN⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr hm
    refine ⟨N, injective_includeRight_of_flat (R := R) (K := K) ?_⟩
    rw [map_pow, map_zero]
    exact hN
  -- every element of `A` has a `q ^ n`-th power whose image comes from `R`
  have hpow : ∀ a : A, ∃ (n : ℕ) (r : R), φ a ^ q ^ n = algebraMap R L r := by
    intro a
    obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K q (φ a)
    have hi : IsIntegral R (φ a ^ q ^ n) := ((Algebra.IsIntegral.isIntegral a).map φ).pow _
    rw [← hc] at hi
    have hci : IsIntegral R c :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).mp hi
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hci
    exact ⟨n, r, by rw [← hc, ← IsScalarTower.algebraMap_apply]⟩
  have hsub : ∀ (b : A) (n : ℕ) (r : R), φ b ^ q ^ n = algebraMap R L r →
      IsNilpotent (b ^ q ^ n - algebraMap R A r) := fun b n r h =>
    hker _ (by rw [map_sub, map_pow, h, AlgHom.commutes, sub_self])
  -- an element whose power corresponds to a unit of `R` is a unit
  have hunit : ∀ (b : A) (n : ℕ) (r : R), φ b ^ q ^ n = algebraMap R L r → IsUnit r →
      IsUnit b := by
    intro b n r h hr
    have hu := (hsub b n r h).isUnit_add_left_of_commute (hr.map (algebraMap R A))
      (Commute.all _ _)
    rw [add_sub_cancel] at hu
    exact (isUnit_pow_iff (pow_ne_zero _ (expChar_pos K q).ne')).mp hu
  have hloc : IsLocalRing A := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨n, r, h⟩ := hpow a
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with hr | hr
    · exact Or.inl (hunit a n r h hr)
    · refine Or.inr (hunit (1 - a) n (1 - r) ?_ hr)
      rw [map_sub, map_one, sub_pow_expChar_pow, one_pow, h, map_sub, map_one]
  refine ⟨hloc, fun a => ?_⟩
  obtain ⟨n, r, h⟩ := hpow a
  exact ⟨n, r, (hsub a n r h).not_isUnit⟩
