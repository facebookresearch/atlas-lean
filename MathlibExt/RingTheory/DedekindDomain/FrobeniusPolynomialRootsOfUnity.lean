/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DedekindDomain.PolynomialCongruenceRigidity
public import MathlibExt.RepresentationTheory.FiniteGroupCharpolyRootsOfUnity
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius polynomials with bounded images modulo infinitely many primes

Deligne–Serre's §8.5: if a polynomial `P` over a Dedekind domain `R` over which `X ^ A! - 1` splits
reduces, modulo infinitely many primes `ℓ`, to `det (1 - g T)` for elements `g` of subgroups of
`GL₂(𝔽_ℓ)` of order at most `A`, then `P = (1 - α T)(1 - β T)` for `A!`-th roots of unity
`α, β ∈ R` (`Polynomial.exists_roots_of_unity_of_forall_charpolyRev_mem`).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

-- Equal images under a ring map give a congruence modulo its kernel.
theorem map_mk_ker_eq_of_map_eq {S : Type*} [CommRing S] (f : R →+* S) {P Q : R[X]}
    (h : P.map f = Q.map f) :
    P.map (Ideal.Quotient.mk (RingHom.ker f)) = Q.map (Ideal.Quotient.mk (RingHom.ker f)) := by
  ext n
  simp only [coeff_map]
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  have := congrArg (fun F => F.coeff n) h
  simpa only [coeff_map] using this

-- The kernels of ring maps to `ZMod ℓ`, for distinct primes `ℓ`, are distinct.
theorem ker_ne_ker_of_prime {ℓ ℓ' : ℕ} (hℓ' : ℓ'.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ ℓ')
    (f : R →+* ZMod ℓ) (f' : R →+* ZMod ℓ') : RingHom.ker f ≠ RingHom.ker f' := by
  intro h
  have h1 : (ℓ : R) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  rw [h, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at h1
  exact hne ((Nat.prime_dvd_prime_iff_eq hℓ' hℓ).mp h1).symm

end Polynomial

namespace Matrix

-- The reversed characteristic polynomial of a `2 × 2` matrix whose characteristic polynomial is
-- `(X - α)(X - β)`.
theorem charpolyRev_eq_of_charpoly_eq {F : Type*} [CommRing F] [Nontrivial F]
    {M : Matrix (Fin 2) (Fin 2) F} {α β : F}
    (h : M.charpoly = (X - C α) * (X - C β)) :
    M.charpolyRev = (1 - C α * X) * (1 - C β * X) := by
  have htr : M.trace = α + β := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, h]
    simp [coeff_mul_X_sub_C]
    ring
  have hdet : M.det = α * β := by
    rw [Matrix.det_eq_sign_charpoly_coeff, h]
    simp
  rw [Matrix.charpolyRev_fin_two, htr, hdet]
  simp only [map_add, map_mul]
  ring

end Matrix

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- **A polynomial congruent modulo infinitely many primes to reversed characteristic polynomials of
matrices of finite order factors over roots of unity.** Let `R` be a Dedekind domain, `m > 0`, and
`s` the roots of `X ^ m - 1` in `R`, counted with multiplicity, so that
`X ^ m - 1 = ∏_{ζ ∈ s} (X - ζ)`. Let `P ∈ R[X]` and let `L` be an infinite set of primes with ring
maps `r ℓ : R → 𝔽_ℓ`. Suppose that for every `ℓ ∈ L`, `P` reduces modulo `r ℓ` to `det (1 - M T)`
for some `M ∈ M₂(𝔽_ℓ)` with `M ^ m = 1`. Then `P = (1 - α T)(1 - β T)` with `α, β ∈ s`.

In §8.5 Deligne and Serre apply this finite-set argument to the Hecke polynomial
`1 - a_p T + ε(p) T²` at a prime `p ∤ N`. Let `A` bound the orders of the images `G_ℓ` of the
representations modulo `ℓ` (Lemme 8.4), and enlarge `K` to contain the `n`-th roots of unity
for `n ≤ A`. For every `ℓ ∈ L` other than `p`, the polynomial is congruent modulo `λ_ℓ` to an
element of the finite set `Y` of the `(1 - αT)(1 - βT)`, where `α, β` are roots of unity of
order at most `A`; by 8.2 its reduction is `det (1 - F_{ρ_ℓ,p} T)` for `p ∤ Nℓ`. Since `Y` is
finite, the polynomial lies in `Y`. The theorem here allows any `m > 0` and any `P`.

`Polynomial.exists_roots_of_unity_of_forall_charpolyRev_mem` is the case `m = A!`, with `M` an
element of a subgroup of `GL₂(𝔽_ℓ)` of order at most `A`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.5, pp. 525–526. -/
theorem exists_mem_eq_mul_of_forall_charpolyRev {m : ℕ} (hm : 0 < m) {s : Multiset R}
    (hs : (X ^ m - 1 : R[X]) = (s.map fun ζ => X - C ζ).prod) {P : R[X]} {L : Set ℕ}
    (hL : L.Infinite) (hLp : ∀ ℓ ∈ L, ℓ.Prime) (r : ∀ ℓ ∈ L, R →+* ZMod ℓ)
    (hP : ∀ ℓ (hℓ : ℓ ∈ L), ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      M ^ m = 1 ∧ M.charpolyRev = P.map (r ℓ hℓ)) :
    ∃ α ∈ s, ∃ β ∈ s, P = (1 - C α * X) * (1 - C β * X) := by
  classical
  let Y : Finset R[X] :=
    ((s ×ˢ s).map fun x => (1 - C x.1 * X) * (1 - C x.2 * X)).toFinset
  let S : Set (Ideal R) := Set.range fun x : L => RingHom.ker (r x.1 x.2)
  have : Infinite L := hL.to_subtype
  have hS : S.Infinite := by
    refine Set.infinite_range_of_injective fun x y h => ?_
    by_contra hne
    exact ker_ne_ker_of_prime (hLp y.1 y.2) (hLp x.1 x.2) (fun h' => hne (Subtype.ext h'))
      (r x.1 x.2) (r y.1 y.2) h
  have hprime : ∀ 𝔭 ∈ S, 𝔭.IsPrime := by
    rintro _ ⟨⟨ℓ, hℓ⟩, rfl⟩
    have : Fact ℓ.Prime := ⟨hLp ℓ hℓ⟩
    exact RingHom.ker_isPrime _
  have hmem : P ∈ Y := by
    refine mem_of_forall_mem_primes_exists_congr hS hprime ?_
    rintro _ ⟨⟨ℓ, hℓ⟩, rfl⟩
    have : Fact ℓ.Prime := ⟨hLp ℓ hℓ⟩
    obtain ⟨M, hM, hchar⟩ := hP ℓ hℓ
    have hsℓ : (X ^ m - 1 : (ZMod ℓ)[X]) = ((s.map (r ℓ hℓ)).map fun ζ => X - C ζ).prod := by
      have := congrArg (Polynomial.map (r ℓ hℓ)) hs
      simpa [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def] using this
    have hroots : (X ^ m - 1 : (ZMod ℓ)[X]).roots = s.map (r ℓ hℓ) := by
      rw [hsℓ, roots_multiset_prod_X_sub_C]
    have hcard : (s.map (r ℓ hℓ)).card = m := by
      have := congrArg natDegree hsℓ
      rw [natDegree_multiset_prod_X_sub_C_eq_card, ← C_1, natDegree_X_pow_sub_C] at this
      exact this.symm
    obtain ⟨t, ht, hcharM⟩ :=
      Matrix.exists_charpoly_eq_prod_of_pow_eq_one hm hM (by rw [hroots, hcard])
    have htcard : Multiset.card t = 2 := by
      have := congrArg natDegree hcharM
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
        natDegree_multiset_prod_X_sub_C_eq_card] at this
      exact this.symm
    obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.mp htcard
    have hlift : ∀ γ : ZMod ℓ, γ ^ m = 1 → ∃ ζ ∈ s, r ℓ hℓ ζ = γ := by
      intro γ hγ
      have hne : (X ^ m - 1 : (ZMod ℓ)[X]) ≠ 0 := by
        rw [← C_1]
        exact X_pow_sub_C_ne_zero hm 1
      have : γ ∈ (X ^ m - 1 : (ZMod ℓ)[X]).roots := by
        rw [mem_roots hne]
        simp [hγ]
      rw [hroots] at this
      obtain ⟨ζ, hζ, h⟩ := Multiset.mem_map.mp this
      exact ⟨ζ, hζ, h⟩
    obtain ⟨ζ, hζ, rfl⟩ := hlift α (ht α (by simp))
    obtain ⟨ζ', hζ', rfl⟩ := hlift β (ht β (by simp))
    refine ⟨(1 - C ζ * X) * (1 - C ζ' * X), ?_, map_mk_ker_eq_of_map_eq (r ℓ hℓ) ?_⟩
    · exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨(ζ, ζ'),
        Multiset.mem_product.mpr ⟨hζ, hζ'⟩, rfl⟩)
    · rw [← hchar, Matrix.charpolyRev_eq_of_charpoly_eq (α := r ℓ hℓ ζ) (β := r ℓ hℓ ζ')]
      · simp [Polynomial.map_mul, Polynomial.map_sub]
      · rw [hcharM]
        simp
  obtain ⟨⟨α, β⟩, hab, h⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)
  obtain ⟨hα, hβ⟩ := Multiset.mem_product.mp hab
  exact ⟨α, hα, β, hβ, h.symm⟩

/-- **Frobenius polynomials with bounded images modulo infinitely many primes have roots of unity
as roots.** Let `R` be a Dedekind domain (in Deligne–Serre's §8.5, the ring of integers of a number
field `K`), `A ≥ 1`, and suppose that `X ^ A! - 1` splits over `R` with roots `s`. Let `P ∈ R[X]`
and let `L` be an infinite set of primes with ring maps `r ℓ : R → 𝔽_ℓ`. Suppose that for every
`ℓ ∈ L`, `P` reduces modulo `ℓ` to `det (1 - g T)` for an element `g` of a subgroup
`H ℓ ⊆ GL₂(𝔽_ℓ)` of order at most `A` (the image of the representation modulo `ℓ`, `g` a
Frobenius element). Then `P = (1 - α T)(1 - β T)` for roots of unity `α, β ∈ s`.

In §8.5, `P = 1 - a_p T + ε(p) T²` for a prime `p ∤ N`, and the set `Y` of the
`(1 - α T)(1 - β T)` is finite: a polynomial congruent to an element of `Y` modulo infinitely many
primes lies in `Y`. A step of the proof of the page *Galois representation of a weight-one cuspidal
eigenform*.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.5, pp. 525–526. -/
theorem exists_roots_of_unity_of_forall_charpolyRev_mem {A : ℕ} {s : Multiset R}
    (hs : (X ^ A.factorial - 1 : R[X]) = (s.map fun ζ => X - C ζ).prod) {P : R[X]} {L : Set ℕ}
    (hL : L.Infinite) (hLp : ∀ ℓ ∈ L, ℓ.Prime) (r : ∀ ℓ ∈ L, R →+* ZMod ℓ)
    (H : ∀ ℓ : ℕ, Subgroup (GL (Fin 2) (ZMod ℓ))) (hA : ∀ ℓ ∈ L, Nat.card (H ℓ) ≤ A)
    (hP : ∀ ℓ (hℓ : ℓ ∈ L), ∃ g ∈ H ℓ,
      (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev = P.map (r ℓ hℓ)) :
    ∃ α ∈ s, ∃ β ∈ s, P = (1 - C α * X) * (1 - C β * X) := by
  refine exists_mem_eq_mul_of_forall_charpolyRev A.factorial_pos hs hL hLp r fun ℓ hℓ => ?_
  have : Fact ℓ.Prime := ⟨hLp ℓ hℓ⟩
  obtain ⟨g, hg, hchar⟩ := hP ℓ hℓ
  refine ⟨g, ?_, hchar⟩
  have hdvd : Nat.card (H ℓ) ∣ A.factorial :=
    Nat.dvd_factorial Nat.card_pos (hA ℓ hℓ)
  obtain ⟨c, hc⟩ := hdvd
  have hpow : (⟨g, hg⟩ : H ℓ) ^ Nat.card (H ℓ) = 1 := pow_card_eq_one'
  have hg1 : g ^ A.factorial = 1 := by
    rw [hc, pow_mul]
    have := congrArg Subtype.val hpow
    simp only [Subgroup.coe_pow, OneMemClass.coe_one] at this
    rw [this, one_pow]
  rw [← Units.val_pow_eq_pow_val, hg1, Units.val_one]

end Polynomial
