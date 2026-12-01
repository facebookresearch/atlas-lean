/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Associated primes of a principal ideal in a normal domain

In a noetherian integrally closed domain `R`, every associated prime of `R / (a)`, for `a ≠ 0`, has
height one (`IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes`).

The proof is the determinant trick. Let `P` be the annihilator of the class of `c`, and localize
at `P`, with maximal ideal `𝔪`. Then `c/a` is not in the localization `R_P`, but `(c/a) 𝔪 ⊆ R_P`.
If `(c/a) 𝔪 ⊆ 𝔪`, then `c/a` is integral over `R_P` (`isIntegral_of_smul_mem_submodule`), hence
lies in `R_P`, which is impossible. So `(c/a) u` is a unit for some `u ∈ 𝔪`, and then `𝔪 = (u)`;
by Krull's height theorem `P` has height at most one, and `P ≠ 0` as it contains `a`.
-/

@[expose] public section

namespace IsIntegrallyClosed

/-- **Associated primes of a principal ideal in a normal domain have height one.** Let `R` be a
noetherian integrally closed domain and `a ∈ R` nonzero. Every associated prime `P` of the
`R`-module `R / (a)` has height one.

This is the step behind the fact that a noetherian normal domain is the intersection of its
localizations at the primes of height one. The proof is the determinant trick: with `P` the
annihilator of the class of `c`, the element `c / a` of the fraction field maps the maximal ideal
of `R_P` into `R_P` but does not lie in `R_P`; it cannot map that maximal ideal into itself, since
it would then be integral over `R_P`, so the maximal ideal of `R_P` is principal.

Source: B. Conrad, "Minimal models for elliptic curves", notes, version of 21 November 2015,
Theorem 2.6 and its proof, p. 3 ("any normal noetherian domain is the intersection of its
localizations at height 1 primes"). -/
theorem height_eq_one_of_mem_associatedPrimes {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {a : R} (ha : a ≠ 0) {P : Ideal R}
    (hP : P ∈ associatedPrimes R (R ⧸ Ideal.span {a})) : P.height = 1 := by
  obtain ⟨hPprime, x, hx⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {a} := fun r => by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have haP : a ∈ P := (hPc a).mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))
  have hP0 : P ≠ ⊥ := fun h => ha (by rw [h] at haP; exact (Submodule.mem_bot R).mp haP)
  refine le_antisymm ?_
    (Order.one_le_iff_ne_zero.mpr (by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]))
  -- the local ring `A = R_P`
  set A := Localization.AtPrime P
  have hle := P.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A P.primeCompl hle
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hinj : Function.Injective (algebraMap R A) := IsLocalization.injective A hle
  set c' := algebraMap R A c
  set a' := algebraMap R A a
  have ha' : a' ≠ 0 := fun h => ha (hinj (h.trans (map_zero _).symm))
  have hspan : Ideal.span {a'} = (Ideal.span {a}).map (algebraMap R A) := by
    rw [Ideal.map_span, Set.image_singleton]
  -- `c / a ∉ A`
  have hc' : c' ∉ Ideal.span {a'} := by
    intro h
    rw [hspan] at h
    obtain ⟨⟨⟨b, hb⟩, ⟨s, hs⟩⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).mp h
    rw [← map_mul] at hbs
    obtain ⟨⟨t, ht⟩, htb⟩ := (IsLocalization.eq_iff_exists P.primeCompl A).mp hbs
    have hmem : (t * s) * c ∈ Ideal.span {a} := by
      have : t * b ∈ Ideal.span {a} := Ideal.mul_mem_left _ t hb
      rw [← htb] at this
      rwa [show t * (c * s) = (t * s) * c by ring] at this
    rcases hPprime.mem_or_mem ((hPc _).mpr hmem) with h | h
    · exact ht h
    · exact hs h
  have hc'0 : c' ≠ 0 := fun h => hc' (h ▸ Ideal.zero_mem _)
  -- `(c / a) 𝔪 ⊆ A`
  have hm : ∀ z ∈ IsLocalRing.maximalIdeal A, ∃ v, z * c' = a' * v := fun z hz => by
    have hJ : P.map (algebraMap R A) ≤ (Ideal.span {a'}).colon {c'} := by
      refine Ideal.map_le_iff_le_comap.mpr fun r hr => ?_
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul, hspan]
      exact Ideal.mem_map_of_mem _ ((hPc r).mp hr)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A] at hz
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp
      ((Submodule.mem_colon_singleton.mp (hJ hz)) : z • c' ∈ Ideal.span {a'})
    exact ⟨v, by rw [← smul_eq_mul, ← hv, mul_comm]⟩
  have ham : a' ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A]
    exact Ideal.mem_map_of_mem _ haP
  -- the maximal ideal of `A` is principal
  obtain ⟨u, hu⟩ : ∃ u, IsLocalRing.maximalIdeal A = Ideal.span {u} := by
    by_cases hcase : ∃ u ∈ IsLocalRing.maximalIdeal A,
        ∀ v ∈ IsLocalRing.maximalIdeal A, u * c' ≠ a' * v
    · obtain ⟨u, hum, huv⟩ := hcase
      obtain ⟨w, hw⟩ := hm u hum
      have hwu : IsUnit w := by
        by_contra hnu
        exact huv w ((IsLocalRing.mem_maximalIdeal w).mpr hnu) hw
      refine ⟨u, le_antisymm (fun z hz => ?_) (Ideal.span_le.mpr (by simpa using hum))⟩
      obtain ⟨v, hv⟩ := hm z hz
      refine Ideal.mem_span_singleton'.mpr ⟨v * ↑hwu.unit⁻¹, ?_⟩
      have h1 : c' * (z * w) = c' * (u * v) := by
        linear_combination w * hv - v * hw
      have h2 := mul_left_cancel₀ hc'0 h1
      calc v * ↑hwu.unit⁻¹ * u = u * v * ↑hwu.unit⁻¹ := by ring
        _ = z * w * ↑hwu.unit⁻¹ := by rw [h2]
        _ = z := by rw [mul_assoc, show w * ↑hwu.unit⁻¹ = 1 from hwu.mul_val_inv, mul_one]
    · push Not at hcase
      exfalso
      -- `c / a` is integral over `A`
      set K := FractionRing A
      set y : K := algebraMap A K c' / algebraMap A K a'
      have hinjK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
      have ha'K : algebraMap A K a' ≠ 0 := fun h => ha' (hinjK (h.trans (map_zero _).symm))
      let N : Submodule A K :=
        Submodule.map (Algebra.linearMap A K) (IsLocalRing.maximalIdeal A : Submodule A A)
      have hN0 : N ≠ ⊥ := fun h => ha'K (by
        have : algebraMap A K a' ∈ N := Submodule.mem_map_of_mem ham
        rwa [h, Submodule.mem_bot] at this)
      have hNfg : N.FG := (IsNoetherian.noetherian _).map _
      have hy : ∀ n ∈ N, y • n ∈ N := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨v, hvm, hv⟩ := hcase z hz
        refine ⟨v, hvm, ?_⟩
        simp only [Algebra.linearMap_apply, smul_eq_mul, y]
        rw [div_mul_eq_mul_div, eq_div_iff ha'K, ← map_mul, ← map_mul, mul_comm c' z, hv, mul_comm]
      obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp
        (isIntegral_of_smul_mem_submodule N hN0 hNfg y hy)
      apply hc'
      refine Ideal.mem_span_singleton'.mpr ⟨w, hinjK ?_⟩
      rw [map_mul, hw, div_mul_cancel₀ _ ha'K]
  have hdim : ringKrullDim A ≤ 1 := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal A).trans ?_
    rw [hu]
    have := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (Set.finite_singleton u)
    rw [Set.ncard_singleton] at this
    exact_mod_cast this
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P A] at hdim
  exact_mod_cast hdim

end IsIntegrallyClosed
