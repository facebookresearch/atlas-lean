/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Dirichlet characters as characters of the absolute Galois group of `ℚ`

* `MetaMathlibExt.DirichletGalois.dirichletCharacter_comp_kappa`: for `N ≥ 1`, composed with the
  homomorphism `κ_N : Gal(L/ℚ) → (ℤ/Nℤ)ˣ` giving the action on the `N`-th roots of unity, a
  Dirichlet character mod `N` is a character with finite image, continuous for the discrete
  topology, unramified at the primes `p ∤ N`, sending a Frobenius element at `p` to `χ(p)`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Remarque 4.4, p. 514, and §8.1, p. 525.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace MetaMathlibExt.DirichletGalois

-- In an integral domain, an `m`-th root of unity congruent to `1` modulo an ideal not containing
-- `m` is `1`.
theorem eq_one_of_pow_eq_one_of_sub_one_mem {S : Type*} [CommRing S] [IsDomain S]
    {Q : Ideal S} {η : S} {m : ℕ} (hη : η ^ m = 1) (h1 : η - 1 ∈ Q) (hm : (m : S) ∉ Q) :
    η = 1 := by
  have hg := geom_sum_mul η m
  rw [hη, sub_self, mul_eq_zero, sub_eq_zero] at hg
  rcases hg with hg | hg
  · exfalso
    apply hm
    have hsum : ∀ i ∈ Finset.range m, η ^ i - 1 ∈ Q := fun i _ ↦ by
      simpa [one_pow] using Q.mem_of_dvd (sub_dvd_pow_sub_pow η 1 i) h1
    have := Q.sum_mem hsum
    rw [Finset.sum_sub_distrib, hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, zero_sub, neg_mem_iff] at this
    exact this
  · exact hg

-- For an `N`-th root of unity `ζ`, `ζ ^ (k : ZMod N).val = ζ ^ k`.
theorem pow_val_natCast {M : Type*} [Monoid M] {N : ℕ} {ζ : M} (hζ : ζ ^ N = 1) (k : ℕ) :
    ζ ^ (k : ZMod N).val = ζ ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hζ, one_pow, one_mul]

-- A prime `p ∤ N` in a proper ideal keeps `N` out of it.
theorem natCast_notMem {S : Type*} [CommRing S] {P : Ideal S} (hP : P ≠ ⊤) {p N : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (hpP : (p : S) ∈ P) : (N : S) ∉ P := by
  intro hNP
  have hc : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom S)
  simp only [eq_intCast, Int.cast_natCast] at hab
  exact hP ((Ideal.eq_top_iff_one P).mpr
    (hab ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hNP)))

-- For `N ≥ 1`, an `N`-th root of unity of a field is integral over `ℤ`.
theorem isIntegral_of_pow_eq_one {L : Type*} [Field L] {N : ℕ} [NeZero N] {ζ : L}
    (hζ : ζ ^ N = 1) : IsIntegral ℤ ζ :=
  IsIntegral.of_pow (Nat.pos_of_ne_zero (NeZero.ne N)) (by rw [hζ]; exact isIntegral_one)

variable (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] (N : ℕ) [NeZero N]

-- For `N ≥ 1`, `κ_N : Gal(L/ℚ) → (ℤ/Nℤ)ˣ`, the action on the `N`-th roots of unity: Mathlib's
-- mod-`N` cyclotomic character, on the automorphisms of `L` over `ℚ`.
local notation "κ[" L ", " N "]" => MonoidHom.comp (modularCyclotomicCharacter L
  (HasEnoughRootsOfUnity.natCard_rootsOfUnity L N)) (MulSemiringAction.toRingAut (L ≃ₐ[ℚ] L) L)

variable {L N}

-- `κ_N(σ)` gives the action of `σ` on the `N`-th roots of unity.
theorem apply_eq_pow_kappa (σ : L ≃ₐ[ℚ] L) {ζ : L} (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ ((κ[L, N] σ : (ZMod N)ˣ) : ZMod N).val := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    simp [NeZero.ne N] at hζ
  have hmem : Units.mk0 ζ h0 ∈ rootsOfUnity N L := by
    rw [mem_rootsOfUnity]; ext; simpa using hζ
  exact modularCyclotomicCharacter.spec L _ (MulSemiringAction.toRingAut _ L σ) hmem

-- An element `c` describing the action of `σ` on the `N`-th roots of unity is `κ_N(σ)`.
theorem kappa_eq (σ : L ≃ₐ[ℚ] L) {c : ZMod N} (h : ∀ ζ : L, ζ ^ N = 1 → σ ζ = ζ ^ c.val) :
    c = ((κ[L, N] σ : (ZMod N)ˣ) : ZMod N) := by
  refine modularCyclotomicCharacter.unique L _ (MulSemiringAction.toRingAut _ L σ) fun t ht ↦ ?_
  rw [mem_rootsOfUnity] at ht
  exact h t (by rw [← Units.val_pow_eq_pow_val, ht, Units.val_one])

-- An element fixing the `N`-th roots of unity has `κ_N(σ) = 1`.
theorem kappa_eq_one (σ : L ≃ₐ[ℚ] L) (h : ∀ ζ : L, ζ ^ N = 1 → σ ζ = ζ) : κ[L, N] σ = 1 := by
  ext
  refine (kappa_eq σ (c := ((1 : ℕ) : ZMod N)) fun ζ hζ ↦ ?_).symm.trans (by simp)
  rw [pow_val_natCast hζ, pow_one]
  exact h ζ hζ

/-- **Dirichlet characters as characters of `Gal(Q̄/ℚ)`.** Let `N ≥ 1`, let `L` be an algebraically
closed field of characteristic zero, such as `Q̄`, and let `κ_N : Gal(L/ℚ) → (ℤ/Nℤ)ˣ` be the
homomorphism giving the action on the `N`-th roots of unity (`σ ζ = ζ ^ a` for `a` representing
`κ_N(σ)`). For a Dirichlet character `χ` mod `N`, the composite `χ ∘ κ_N : Gal(L/ℚ) → ℂˣ` has finite
image, is continuous for the Krull topology and the discrete topology of `ℂ`, and, for every prime
`p ∤ N` and every maximal ideal `P` over `p` of the integral closure `Z̄` of `ℤ` in `L` (a place
above `p`), is trivial on the inertia group of `P` and sends every arithmetic Frobenius element at
`P` (acting as `x ↦ x ^ p` on `Z̄ / P`) to `χ(p)`.

Deligne and Serre, *Formes modulaires de poids 1*, Remarque 4.4, p. 514, and §8.1, p. 525. -/
theorem dirichletCharacter_comp_kappa (χ : DirichletCharacter ℂ N) :
    (∀ (σ : L ≃ₐ[ℚ] L) (ζ : L), ζ ^ N = 1 →
      σ ζ = ζ ^ ((κ[L, N] σ : (ZMod N)ˣ) : ZMod N).val) ∧
    (Set.range (χ.toUnitHom.comp κ[L, N])).Finite ∧
    @Continuous (L ≃ₐ[ℚ] L) ℂ _ ⊥ (fun σ ↦ ((χ.toUnitHom.comp κ[L, N] σ : ℂˣ) : ℂ)) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ P : Ideal (integralClosure ℤ L), P.IsMaximal →
      (p : integralClosure ℤ L) ∈ P →
      Ideal.inertia (L ≃ₐ[ℚ] L) P ≤ (χ.toUnitHom.comp κ[L, N]).ker ∧
      ∀ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ P →
        ((χ.toUnitHom.comp κ[L, N] σ : ℂˣ) : ℂ) = χ p := by
  set ρ := χ.toUnitHom.comp κ[L, N]
  refine ⟨fun σ ζ hζ ↦ apply_eq_pow_kappa σ hζ, ?_, ?_, ?_⟩
  · exact (Set.finite_range χ.toUnitHom).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)
  · -- the kernel contains the open fixing subgroup of `ℚ(μ_N)`
    set S : Set L := (nthRootsFinset N (1 : L) : Set L)
    have hS : ∀ x ∈ S, x ^ N = 1 := fun x hx ↦
      (mem_nthRootsFinset (Nat.pos_of_ne_zero (NeZero.ne N)) _).mp hx
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
      IntermediateField.finiteDimensional_adjoin fun x hx ↦
        IsIntegral.of_pow (Nat.pos_of_ne_zero (NeZero.ne N)) (by rw [hS x hx]; exact isIntegral_one)
    have hle : (IntermediateField.adjoin ℚ S).fixingSubgroup ≤ ρ.ker := fun σ hσ ↦ by
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      rw [MonoidHom.mem_ker]
      have hk : κ[L, N] σ = 1 := kappa_eq_one σ fun ζ hζ ↦ hσ ζ
        (IntermediateField.subset_adjoin ℚ S
          ((mem_nthRootsFinset (Nat.pos_of_ne_zero (NeZero.ne N)) _).mpr hζ))
      change χ.toUnitHom (κ[L, N] σ) = 1
      rw [hk, map_one]
    have hopen : IsOpen (ρ.ker : Set (L ≃ₐ[ℚ] L)) :=
      Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
    let : TopologicalSpace ℂ := ⊥
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).mpr fun σ ↦ ?_)
    refine ⟨(fun τ ↦ σ⁻¹ * τ) ⁻¹' (ρ.ker : Set (L ≃ₐ[ℚ] L)),
      hopen.preimage (continuous_const_mul _), by simp, fun τ hτ ↦ ?_⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv,
      inv_mul_eq_one] at hτ
    rw [← hτ]
  · intro p hp hpN P hP hpP
    have hNP : ((N : ℕ) : integralClosure ℤ L) ∉ P := natCast_notMem hP.ne_top hp hpN hpP
    -- the root of unity `ζ` as an element of `Z̄`
    have hz : ∀ ζ : L, ζ ^ N = 1 → ∃ z : integralClosure ℤ L, (z : L) = ζ ∧ z ^ N = 1 :=
      fun ζ hζ ↦ ⟨⟨ζ, isIntegral_of_pow_eq_one hζ⟩, rfl, Subtype.ext (by simpa using hζ)⟩
    refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [Ideal.mem_inertia] at hσ
      rw [MonoidHom.mem_ker]
      have hk : κ[L, N] σ = 1 := kappa_eq_one σ fun ζ hζ ↦ by
        obtain ⟨z, rfl, hzN⟩ := hz ζ hζ
        have hσz : (σ • z) ^ N = 1 := by rw [← smul_pow', hzN, smul_one]
        have hη := eq_one_of_pow_eq_one_of_sub_one_mem (Q := P) (η := σ • z * z ^ (N - 1))
          (by rw [mul_pow, hσz, one_mul, ← pow_mul, mul_comm, pow_mul, hzN, one_pow])
          (by
            have : σ • z * z ^ (N - 1) - 1 = (σ • z - z) * z ^ (N - 1) := by
              rw [sub_mul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)),
                hzN]
            rw [this]; exact P.mul_mem_right _ (hσ z)) hNP
        have : σ • z = z := by
          have := congrArg (· * z) hη
          simp only [one_mul, mul_assoc, ← pow_succ,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)), hzN, mul_one] at this
          exact this
        exact congrArg Subtype.val this
      change χ.toUnitHom (κ[L, N] σ) = 1
      rw [hk, map_one]
    · have hq : Nat.card (ℤ ⧸ P.under ℤ) = p := by
        have hle : Ideal.span {(p : ℤ)} ≤ P.under ℤ := by
          rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
          simpa using hpP
        have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
        rw [← hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle,
          Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
      have hk : ((κ[L, N] σ : (ZMod N)ˣ) : ZMod N) = p := by
        refine (kappa_eq σ fun ζ hζ ↦ ?_).symm
        obtain ⟨z, rfl, hzN⟩ := hz ζ hζ
        rw [pow_val_natCast hζ]
        have := hσ.apply_of_pow_eq_one hzN hNP
        rw [hq] at this
        exact congrArg Subtype.val this
      change ((χ.toUnitHom (κ[L, N] σ) : ℂˣ) : ℂ) = χ p
      rw [MulChar.coe_toUnitHom, hk]

end MetaMathlibExt.DirichletGalois
