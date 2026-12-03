/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# The valuation ring of a number field at a prime, as a subring of `ℂ`

* `MetaMathlibExt.NumberFieldLocalRing.localRing_properties`: the image in `ℂ` of the localization
  of `𝓞 K` at a nonzero prime `v` is a discrete valuation ring with finite residue field, isomorphic
  to `𝓞 K ⧸ v` (`MetaMathlibExt.NumberFieldLocalRing.resEquiv`).
-/

@[expose] public section

open IsDedekindDomain NumberField

namespace MetaMathlibExt.NumberFieldLocalRing

variable {K : Type*} [Field K] [NumberField K] (σK : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))

/-- The valuation ring of `K` at `v`, as a subalgebra of `K` over `𝓞 K`: the localization of `𝓞 K`
at the complement of the prime `v`, realized inside `K` (`Localization.subalgebra.ofField`). -/
noncomputable abbrev locSub : Subalgebra (𝓞 K) K :=
  Localization.subalgebra.ofField K v.asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

/-- The image `σK(locSub v) ⊆ ℂ` of the valuation ring of `K` at `v` under the embedding
`σK : K →+* ℂ`, as a subring of `ℂ`. -/
noncomputable def localRing : Subring ℂ := (locSub v).toSubring.map σK

/-- The ring isomorphism `locSub v ≃+* localRing σK v`, `x ↦ σK x`, given by the injectivity of
`σK`. -/
noncomputable def locEquiv : locSub v ≃+* localRing σK v :=
  (locSub v).toSubring.equivMapOfInjective σK σK.injective

noncomputable instance : Algebra (𝓞 K) (localRing σK v) :=
  ((locEquiv σK v).toRingHom.comp (algebraMap (𝓞 K) (locSub v))).toAlgebra

/-- The isomorphism `locEquiv σK v`, `x ↦ σK x`, as an isomorphism of `𝓞 K`-algebras. -/
noncomputable def locAlgEquiv : locSub v ≃ₐ[𝓞 K] localRing σK v :=
  { locEquiv σK v with commutes' := fun _ ↦ rfl }

instance : IsLocalization.AtPrime (localRing σK v) v.asIdeal :=
  have : IsLocalization v.asIdeal.primeCompl (locSub v) :=
    Localization.subalgebra.isLocalization_ofField K _ _
  IsLocalization.isLocalization_of_algEquiv _ (locAlgEquiv σK v)

instance : IsDomain (localRing σK v) := inferInstance

instance : IsDiscreteValuationRing (localRing σK v) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.ne_bot _

/-- For `x ∈ 𝓞 K`, the image of `x` in `localRing σK v`, viewed in `ℂ`, is `σK x`. -/
theorem algebraMap_coe (x : 𝓞 K) : ((algebraMap (𝓞 K) (localRing σK v) x : localRing σK v) : ℂ) =
    σK x := rfl

/-- For `x ∈ 𝓞 K`, `σK x` lies in `localRing σK v`. -/
theorem coe_mem (x : 𝓞 K) : σK x ∈ localRing σK v :=
  (algebraMap (𝓞 K) (localRing σK v) x).2

instance : v.asIdeal.IsMaximal := v.isMaximal

/-- The isomorphism of `𝓞 K`-algebras `𝓞 K ⧸ v ≃ₐ ResidueField (localRing σK v)` sending the class
of `x` to the residue of the image of `x` (`resEquiv_mk`). -/
noncomputable def resEquiv :
    (𝓞 K ⧸ v.asIdeal) ≃ₐ[𝓞 K] IsLocalRing.ResidueField (localRing σK v) :=
  IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _

/-- For `x ∈ 𝓞 K`, `resEquiv σK v` sends the class of `x` modulo `v` to the residue of the image of
`x` in `localRing σK v`. -/
theorem resEquiv_mk (x : 𝓞 K) :
    resEquiv σK v (Ideal.Quotient.mk _ x) =
      IsLocalRing.residue _ (algebraMap (𝓞 K) (localRing σK v) x) :=
  (resEquiv σK v).commutes x

instance : Finite (IsLocalRing.ResidueField (localRing σK v)) :=
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Finite.of_equiv _ (resEquiv σK v).toEquiv

/-- For `x ∈ 𝓞 K`, the image of `x` in `localRing σK v` lies in its maximal ideal if and only if
`x ∈ v`. -/
theorem algebraMap_mem_maximalIdeal_iff (x : 𝓞 K) :
    algebraMap (𝓞 K) (localRing σK v) x ∈ IsLocalRing.maximalIdeal (localRing σK v) ↔
      x ∈ v.asIdeal := by
  rw [← IsLocalRing.residue_eq_zero_iff, ← resEquiv_mk, map_eq_zero_iff _ (resEquiv σK v).injective,
    Ideal.Quotient.eq_zero_iff_mem]

/-- For `r : 𝓞 K →+* ZMod ℓ` surjective with kernel `v`, the ring isomorphism
`ResidueField (localRing σK v) ≃+* ZMod ℓ` obtained from the inverse of `resEquiv σK v`, the
identification `𝓞 K ⧸ v = 𝓞 K ⧸ ker r` and the isomorphism `𝓞 K ⧸ ker r ≃+* ZMod ℓ` induced by
`r`; it sends the residue of the image of `x` to `r x` (`resZModEquiv_residue`). -/
noncomputable def resZModEquiv {ℓ : ℕ} (r : 𝓞 K →+* ZMod ℓ) (hr : Function.Surjective r)
    (hker : RingHom.ker r = v.asIdeal) :
    IsLocalRing.ResidueField (localRing σK v) ≃+* ZMod ℓ :=
  (resEquiv σK v).toRingEquiv.symm.trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hr))

/-- For `r : 𝓞 K →+* ZMod ℓ` surjective with kernel `v` and `x ∈ 𝓞 K`, `resZModEquiv` sends the
residue of the image of `x` in `localRing σK v` to `r x`. -/
theorem resZModEquiv_residue {ℓ : ℕ} (r : 𝓞 K →+* ZMod ℓ) (hr : Function.Surjective r)
    (hker : RingHom.ker r = v.asIdeal) (x : 𝓞 K) :
    resZModEquiv σK v r hr hker
      (IsLocalRing.residue _ (algebraMap (𝓞 K) (localRing σK v) x)) = r x := by
  rw [← resEquiv_mk]
  simp only [resZModEquiv, RingEquiv.trans_apply]
  erw [(resEquiv σK v).toRingEquiv.symm_apply_apply]
  rfl

/-- For `x ∈ 𝓞 K` nonzero, the set of primes `ℓ` such that some nonzero prime `w` of `𝓞 K`
contains both `x` and `ℓ` is finite. -/
theorem finite_bad_primes {x : 𝓞 K} (hx : x ≠ 0) :
    {ℓ : ℕ | ℓ.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 K), x ∈ w.asIdeal ∧
      (ℓ : 𝓞 K) ∈ w.asIdeal}.Finite := by
  classical
  have hS : {w : HeightOneSpectrum (𝓞 K) | x ∈ w.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {x}) (by
      rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])).subset fun w hw ↦ ?_
    exact Ideal.dvd_span_singleton.2 hw
  refine (hS.biUnion fun w _ ↦ (show Set.Subsingleton
    {ℓ : ℕ | ℓ.Prime ∧ (ℓ : 𝓞 K) ∈ w.asIdeal} from ?_).finite).subset ?_
  · rintro ℓ ⟨hℓ, hℓw⟩ ℓ' ⟨hℓ', hℓ'w⟩
    by_contra hne
    have hcop : IsCoprime (ℓ : ℤ) (ℓ' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hℓ hℓ').2 hne)
    obtain ⟨u, t, h⟩ := hcop.map (Int.castRingHom (𝓞 K))
    simp only [eq_intCast, Int.cast_natCast] at h
    exact w.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ add_mem (w.asIdeal.mul_mem_left _ hℓw)
      (w.asIdeal.mul_mem_left _ hℓ'w)))
  · rintro ℓ ⟨hℓ, w, hxw, hℓw⟩
    exact Set.mem_biUnion hxw ⟨hℓ, hℓw⟩

/-- **The valuation ring of a number field at a prime, inside `ℂ`.** Let `K` be a number field,
`σK : K → ℂ` an embedding and `v` a nonzero prime of `𝓞 K`. The image `localRing σK v ⊆ ℂ` of the
valuation ring of `K` at `v` (the localization of `𝓞 K` at `v`) satisfies:
1. it is a discrete valuation ring;
2. its residue field is finite (it is isomorphic to `𝓞 K ⧸ v` by `resEquiv`);
3. `σK x ∈ localRing σK v` for every `x ∈ 𝓞 K`;
4. for every `x ∈ 𝓞 K`, the image of `x` lies in the maximal ideal exactly when `x ∈ v`.

This is the ring `𝒪` of Deligne–Serre's Théorème 6.7 at a place `λ` of a number field.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §6.6, p. 521 (`𝒪` a discrete valuation ring with finite residue field
contained in `ℂ`). -/
theorem localRing_properties :
    IsDiscreteValuationRing (localRing σK v) ∧ Finite (IsLocalRing.ResidueField (localRing σK v)) ∧
      (∀ x : 𝓞 K, σK x ∈ localRing σK v) ∧
      ∀ x : 𝓞 K, algebraMap (𝓞 K) (localRing σK v) x ∈
        IsLocalRing.maximalIdeal (localRing σK v) ↔ x ∈ v.asIdeal :=
  ⟨inferInstance, inferInstance, coe_mem σK v, algebraMap_mem_maximalIdeal_iff σK v⟩

end MetaMathlibExt.NumberFieldLocalRing
