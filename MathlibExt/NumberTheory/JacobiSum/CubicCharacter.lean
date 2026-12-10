/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Analysis.Complex.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Jacobi sums of the quadratic and a cubic character

Let $J(\alpha, \beta) = \sum_t \alpha(t)\,\beta(1 - t)$ be the Jacobi sum of two multiplicative
characters of a finite field. This file evaluates the Jacobi sums of the quadratic character and a
character of order $3$ in two cases.

## Main results

* `MetaMathlibExt.jacobiSum_quadraticChar_eq_mul_jacobiSum_self`: in odd characteristic,
  $J(\rho, \chi) = \chi(4)\,J(\chi, \chi)$ for the quadratic character $\rho$ and every
  nontrivial $\chi$.
* `MetaMathlibExt.jacobiSum_quadraticChar_cubicResidueChar`: for $\mu \in \mathbb{Z}[\zeta_3]$ with
  $\mu \equiv 1 \pmod 3$ and prime norm $p$, and the cubic residue character $\chi$ modulo $\mu$,
  $J(\phi, \chi) = \chi(4)\,J(\chi, \chi)$ and $J(\chi, \chi) = -\mu$.
* `MetaMathlibExt.jacobiSum_quadraticChar_cubicChar_card_sq`: over a field with $q^2$ elements,
  $q \equiv 2 \pmod 3$ an odd prime, $J(\phi, \chi) = q$ for every character $\chi$ of order $3$.

The proof of the second result shows that $\mu$ divides $J(\chi, \chi)$, that
$J(\chi, \chi)\,\overline{J(\chi, \chi)} = p = \mu \bar{\mu}$, and that $J(\chi, \chi) \equiv -1$
modulo $(\zeta_3 - 1)^2$. The third uses the invariance of $J(\chi, \chi)$ under the Frobenius
automorphism, which shows $J(\chi, \chi)^2 = q^2$, and a congruence modulo $3$ for its real part.

## References

* A. Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with Bernoulli-Hurwitz
  Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26 (2026), Article
  A112, Lemma 13, parts (a) and (b), pp. 22–23.
-/

@[expose] public section

open Finset NumberField

namespace MetaMathlibExt

/-- **Jacobi sums with the quadratic character.** Let $F$ be a finite field of odd
characteristic, $\rho$ its quadratic character with values in an integral domain $R$, and
$\chi : F \to R$ a nontrivial multiplicative character. Then
$J(\rho, \chi) = \chi(4)\,J(\chi, \chi)$,
where $J(\alpha, \beta) = \sum_{t \in F} \alpha(t)\,\beta(1 - t)$.

Goto, Lemma 13(a), states this identity for the cubic residue character $\chi$ modulo a prime
of $\mathbb{Z}[\zeta_3]$; the version for an arbitrary nontrivial $\chi$ is derived here. -/
theorem jacobiSum_quadraticChar_eq_mul_jacobiSum_self {F R : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CommRing R] [IsDomain R] (hF : ringChar F ≠ 2) {χ : MulChar F R}
    (hχ : χ ≠ 1) :
    jacobiSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) χ = χ 4 * jacobiSum χ χ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have step2 : χ 4 * jacobiSum χ χ = ∑ y : F, χ (1 - y ^ 2) := by
    rw [jacobiSum, mul_sum]
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.subRight 1)) _ _
      fun x ↦ ?_
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply]
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  have hsum : ∑ b : F, χ (1 - b) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    exact Fintype.sum_equiv (Equiv.subLeft 1) _ _ fun _ ↦ rfl
  have step1 : ∑ y : F, χ (1 - y ^ 2) =
      jacobiSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) χ := by
    rw [← Finset.sum_fiberwise univ (fun y : F ↦ y ^ 2) (fun y ↦ χ (1 - y ^ 2))]
    have hfib : ∀ b : F, ∑ y ∈ univ with y ^ 2 = b, χ (1 - y ^ 2) =
        ((quadraticChar F b + 1 : ℤ) : R) * χ (1 - b) := by
      intro b
      rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], sum_const, nsmul_eq_mul,
        ← quadraticChar_card_sqrts hF b, Int.cast_natCast]
      congr 3
      ext; simp
    rw [sum_congr rfl fun b _ ↦ hfib b, jacobiSum]
    simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, sum_add_distrib, hsum, add_zero]
    rfl
  rw [step2, step1]

/-- A complex number $w$ with $w^3 = 1$ satisfies $2 \operatorname{Re} w + 1 = 3$ if $w = 1$ and
$2 \operatorname{Re} w + 1 = 0$ otherwise. -/
private lemma two_mul_re_add_one_of_pow_three_eq_one {w : ℂ} (hw : w ^ 3 = 1) :
    2 * w.re + 1 = 3 * (if w = 1 then 1 else 0) := by
  split_ifs with h
  · simp [h]; norm_num
  · have hq : w ^ 2 + w + 1 = 0 := by
      have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      Complex.add_im, Complex.mul_im, Complex.one_im, add_zero, Complex.zero_im] at hre him
    have hb : w.im * (2 * w.re + 1) = 0 := by linear_combination him
    rcases mul_eq_zero.mp hb with hb | hb
    · rw [hb] at hre; nlinarith [sq_nonneg (w.re + 1 / 2)]
    · linarith

/-- For a prime $p$ and $k$ with $2k < p - 1$,
$\sum_{x \in \mathbb{Z}/p\mathbb{Z}} x^k (1 - x)^k = 0$. -/
private lemma sum_zmod_pow_mul_one_sub_pow_eq_zero (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : 2 * k < p - 1) :
    ∑ x : ZMod p, x ^ k * (1 - x) ^ k = 0 := by
  have h : ∀ x : ZMod p, x ^ k * (1 - x) ^ k =
      ∑ m ∈ range (k + 1), ((-1) ^ m * k.choose m) * x ^ (k + m) := by
    intro x
    rw [show (1 - x) = -x + 1 by ring, add_pow, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, pow_add]
    ring
  rw [sum_congr rfl fun x _ ↦ h x, sum_comm]
  refine sum_eq_zero fun m hm ↦ ?_
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by
    rw [ZMod.card]; have := mem_range.mp hm; omega), mul_zero]

namespace CyclotomicThree

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- The automorphism of the cyclotomic field $K$ generated by a primitive cube root of unity that
corresponds to $-1 \in (\mathbb{Z}/3\mathbb{Z})^\times$; it sends every cube root of unity to its
square. -/
private noncomputable def conj (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))).symm (-1)

/-- The automorphism `conj K` sends each $x \in K$ with $x^3 = 1$ to $x^2$. -/
private lemma conj_apply_of_pow_eq_one {x : K} (hx : x ^ 3 = 1) : conj K x = x ^ 2 := by
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)) _ hx, conj,
    MulEquiv.apply_symm_apply]
  rfl

/-- The automorphism `conj K` is not the identity. -/
private lemma conj_ne_one : conj K ≠ 1 := by
  intro h
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have h1 := conj_apply_of_pow_eq_one (K := K) hζ.pow_eq_one
  rw [h, AlgEquiv.one_apply] at h1
  have : IsCyclotomicExtension.zeta 3 ℚ K = 1 := by
    have h0 : IsCyclotomicExtension.zeta 3 ℚ K ≠ 0 := hζ.ne_zero (by norm_num)
    refine (mul_left_cancel₀ h0 ?_).symm
    rw [mul_one, ← pow_two]
    exact h1
  exact (by norm_num : (3 : ℕ) ≠ 1) (hζ.eq_orderOf.trans (by rw [this, orderOf_one]))

open scoped Classical in
/-- The automorphisms of $K$ over $\mathbb{Q}$ are the identity and `conj K`. -/
private lemma univ_eq_pair_conj : (univ : Finset (K ≃ₐ[ℚ] K)) = {1, conj K} := by
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    have := IsCyclotomicExtension.isGalois {3} ℚ K
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.finrank (n := 3) K
        (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
    decide
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, hcard]
  exact (card_pair (Ne.symm (conj_ne_one (K := K)))).ge

/-- For $x \in \mathcal{O}_K$, the norm of $x$ from $\mathcal{O}_K$ to $\mathbb{Z}$, viewed in $K$,
is $x \cdot \bar{x}$, where $\bar{x}$ is the image of $x$ under `conj K`. -/
private lemma algebraMap_norm_eq_mul_conj (x : 𝓞 K) :
    ((Algebra.norm ℤ x : ℤ) : K) = (x : K) * conj K (x : K) := by
  classical
  have := IsCyclotomicExtension.isGalois {3} ℚ K
  have h := Algebra.norm_eq_prod_automorphisms ℚ (x : K)
  rw [univ_eq_pair_conj, prod_pair (Ne.symm conj_ne_one), AlgEquiv.one_apply,
    ← Algebra.coe_norm_int] at h
  rw [← h]
  simp


/-- For a primitive cube root of unity $\zeta \in K$ and a unit $u \ne 1$ of $\mathcal{O}_K$,
$u - 1$ divides $6$ in $\mathcal{O}_K$. -/
private lemma units_sub_one_dvd_six {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (u : (𝓞 K)ˣ)
    (hu : (u : 𝓞 K) ≠ 1) : (u : 𝓞 K) - 1 ∣ 6 := by
  have hη3 : hζ.toInteger ^ 3 = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hsum : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 := by
    have : (hζ.toInteger - 1) * (hζ.toInteger ^ 2 + hζ.toInteger + 1) = 0 := by
      linear_combination hη3
    exact (mul_eq_zero.mp this).resolve_left
      (sub_ne_zero.mpr (hζ.toInteger_isPrimitiveRoot.ne_one (by norm_num)))
  have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu ⊢
  · exact absurd rfl hu
  · exact ⟨-3, by ring⟩
  · exact ⟨2 * (hζ.toInteger ^ 2 - 1), by linear_combination (-2) * hη3 + 2 * hsum⟩
  · exact ⟨6 * hζ.toInteger, by linear_combination 6 * hsum⟩
  · exact ⟨2 * (hζ.toInteger - 1), by linear_combination (-2) * hη3 + 2 * hsum⟩
  · exact ⟨6 * hζ.toInteger ^ 2, by linear_combination (6 * hζ.toInteger) * hη3 + 6 * hsum⟩

end CyclotomicThree

/-- **Jacobi sums of the quadratic and the cubic residue character.** Let $K$ be a number field
generated over $\mathbb{Q}$ by a primitive cube root of unity, with ring of integers
$\mathcal{O}_K$. Let $\mu \in \mathcal{O}_K$ with $\mu \equiv 1 \pmod 3$, and let $p$ be a prime
such that the norm of $\mu$ from $\mathcal{O}_K$ to $\mathbb{Z}$ is $p$. Let
$\chi : \mathbb{Z}/p\mathbb{Z} \to \mathcal{O}_K$ be a multiplicative character with
$\chi(t) \equiv t^{(p-1)/3} \pmod{\mu}$ for every integer $t$ (the cubic residue character modulo
$\mu$), and let $\phi$ be the quadratic character of $\mathbb{Z}/p\mathbb{Z}$, with values in
$\{0, \pm 1\} \subset \mathcal{O}_K$. Writing
$J(\alpha, \beta) = \sum_{t \in \mathbb{Z}/p\mathbb{Z}} \alpha(t)\,\beta(1 - t)$, one has
$J(\phi, \chi) = \chi(4)\,J(\chi, \chi)$ and $J(\chi, \chi) = -\mu$.

The source states this for arbitrary characters $\phi$ and $\chi$ of $\mathbb{F}_p^\times$; the
identity holds for the quadratic $\phi$ and the cubic residue character $\chi$ modulo $\mu$, the
characters of the lemma it cites (Ireland-Rosen, Chap. 18, §3 and Chap. 9, §4).

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 13 (`integers-2026-A112-lem-13`), part (a). -/
theorem jacobiSum_quadraticChar_cubicResidueChar (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {3} ℚ K] (μ : 𝓞 K) (hμ : (3 : 𝓞 K) ∣ μ - 1)
    (p : ℕ) [Fact p.Prime] (hN : Algebra.norm ℤ μ = p) (χ : MulChar (ZMod p) (𝓞 K))
    (hχ : ∀ t : ℤ, μ ∣ (t : 𝓞 K) ^ ((p - 1) / 3) - χ t) :
    let ϕ : MulChar (ZMod p) (𝓞 K) := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom _)
    jacobiSum ϕ χ = χ 4 * jacobiSum χ χ ∧ jacobiSum χ χ = -μ := by
  intro ϕ
  have hp : p.Prime := Fact.out
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- the primitive cube root of unity `η` and `λ = η - 1`
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  set η : 𝓞 K := hζ.toInteger with hηdef
  have hη : IsPrimitiveRoot η 3 := hζ.toInteger_isPrimitiveRoot
  have hη3 : η ^ 3 = 1 := hη.pow_eq_one
  have hsum : η ^ 2 + η + 1 = 0 := by
    have : (η - 1) * (η ^ 2 + η + 1) = 0 := by linear_combination hη3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hη.ne_one (by norm_num)))
  have hlamint : ∀ n : ℤ, η - 1 ∣ (n : 𝓞 K) ↔ (3 : ℤ) ∣ n := fun n ↦
    IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 hζ
  have hlam3 : η - 1 ∣ (3 : 𝓞 K) := by
    have := (hlamint 3).mpr dvd_rfl
    simpa using this
  have hlamsq3 : (η - 1) ^ 2 ∣ (3 : 𝓞 K) :=
    ⟨-η ^ 2, by linear_combination (-3) * hη3 + η ^ 2 * hsum⟩
  -- the conjugation `σ` of `𝓞 K`
  set σ : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (CyclotomicThree.conj K).toRingEquiv
    with hσdef
  have hσ : ∀ x : 𝓞 K, ((σ x : 𝓞 K) : K) = CyclotomicThree.conj K (x : K) := fun x ↦
    RingOfIntegers.mapRingEquiv_apply _ x
  have hpμ : (p : 𝓞 K) = μ * σ μ := by
    apply RingOfIntegers.coe_injective
    rw [map_natCast, map_mul]
    change (p : K) = (μ : K) * ((σ μ : 𝓞 K) : K)
    rw [hσ, ← CyclotomicThree.algebraMap_norm_eq_mul_conj, hN]
    simp
  have hμp : μ ∣ (p : 𝓞 K) := ⟨σ μ, hpμ⟩
  have hμunit : ¬ IsUnit μ := by
    intro h
    have := h.map (Algebra.norm ℤ)
    rw [hN] at this
    rcases Int.isUnit_iff.mp this with h1 | h1 <;> have := hp.two_le <;> omega
  have hL : ∀ m : ℤ, μ ∣ (m : 𝓞 K) → (p : ℤ) ∣ m := by
    intro m hm
    by_contra hpm
    obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpm
    apply hμunit
    apply isUnit_of_dvd_one
    have : ((u * p + v * m : ℤ) : 𝓞 K) = 1 := by rw [huv, Int.cast_one]
    rw [← this]
    push_cast
    exact dvd_add (dvd_mul_of_dvd_right hμp _) (dvd_mul_of_dvd_right hm _)
  -- `p ≡ 1 mod 3`
  have hp3 : p % 3 = 1 := by
    have h1 : (3 : 𝓞 K) ∣ σ μ - 1 := by
      have := map_dvd σ hμ
      rwa [map_sub, map_one, map_ofNat] at this
    have h2 : (3 : 𝓞 K) ∣ (((p : ℤ) - 1 : ℤ) : 𝓞 K) := by
      push_cast
      rw [hpμ, show μ * σ μ - 1 = (μ - 1) * σ μ + (σ μ - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hμ _) h1
    have := (hlamint _).mp (hlam3.trans h2)
    have := hp.two_le
    omega
  set k := (p - 1) / 3 with hkdef
  have hk3 : 3 * k = p - 1 := by omega
  have hkpos : 0 < k := by have := hp.two_le; omega
  have hpne2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  -- Fermat's little theorem in `𝓞 K`
  have hferm : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → μ ∣ (t : 𝓞 K) ^ (p - 1) - 1 := by
    intro t ht
    have hcop : IsCoprime t p :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ht).symm
    have h1 := (Int.ModEq.pow_card_sub_one_eq_one hp hcop).symm.dvd
    have h2 : ((p : ℤ) : 𝓞 K) ∣ ((t ^ (p - 1) - 1 : ℤ) : 𝓞 K) := Int.cast_dvd_cast _ _ h1
    push_cast at h2
    exact hμp.trans h2
  have hval : ∀ a : (ZMod p)ˣ, ∃ t : ℤ, (t : ZMod p) = a ∧ ¬ (p : ℤ) ∣ t := fun a ↦
    ⟨((a : ZMod p).val : ℤ), by simp, by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp⟩
  -- `χ` is a cubic character
  have hχ3 : χ ^ 3 = 1 := by
    refine MulChar.ext fun a ↦ ?_
    rw [MulChar.pow_apply' χ (by norm_num), MulChar.one_apply_coe]
    obtain ⟨t, ht, htp⟩ := hval a
    rw [← ht]
    have hdiv : μ ∣ χ t ^ 3 - 1 := by
      have h1 : μ ∣ ((t : 𝓞 K) ^ k) ^ 3 - χ t ^ 3 := (hχ t).trans (sub_dvd_pow_sub_pow _ _ 3)
      rw [← pow_mul, mul_comm, hk3] at h1
      have : χ t ^ 3 - 1 = ((t : 𝓞 K) ^ (p - 1) - 1) - ((t : 𝓞 K) ^ (p - 1) - χ t ^ 3) := by
        ring
      rw [this]
      exact dvd_sub (hferm t htp) h1
    have hunit : IsUnit (χ t ^ 3) := by
      have : IsUnit (χ (t : ZMod p)) := (ht ▸ a.isUnit).map χ
      exact this.pow 3
    by_contra hne
    have h6 : μ ∣ ((6 : ℤ) : 𝓞 K) := by
      have := CyclotomicThree.units_sub_one_dvd_six hζ hunit.unit (by rwa [IsUnit.unit_spec])
      rw [IsUnit.unit_spec] at this
      push_cast
      exact hdiv.trans this
    have h6' : p ∣ 6 := by exact_mod_cast hL 6 h6
    have := Nat.le_of_dvd (by norm_num) h6'
    interval_cases p <;> simp_all
  -- `χ` is nontrivial
  have hχ1 : χ ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    obtain ⟨t, ht, htp⟩ := hval g
    have h := hχ t
    rw [ht, h1, MulChar.one_apply_coe] at h
    have hpd := hL ((t : ℤ) ^ k - 1) (by push_cast; exact h)
    have hgk : g ^ k = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, ← ht, Units.val_one]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      push_cast at this
      exact sub_eq_zero.mp this
    have := orderOf_dvd_of_pow_eq_one hgk
    rw [hg] at this
    have := Nat.le_of_dvd hkpos this
    omega
  refine ⟨jacobiSum_quadraticChar_eq_mul_jacobiSum_self hpne2 hχ1, ?_⟩
  -- conjugation sends `χ` to `χ⁻¹`
  have hχinv : χ⁻¹ = χ ^ 2 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hχ3])).symm
  have hσχ : χ.ringHomComp (σ : 𝓞 K →+* 𝓞 K) = χ⁻¹ := by
    refine MulChar.ext fun a ↦ ?_
    rw [MulChar.ringHomComp_apply, hχinv, MulChar.pow_apply' χ (by norm_num)]
    have ha3 : χ a ^ 3 = 1 := by
      rw [← MulChar.pow_apply' χ (by norm_num), hχ3, MulChar.one_apply_coe]
    apply RingOfIntegers.coe_injective
    change ((σ (χ a) : 𝓞 K) : K) = algebraMap (𝓞 K) K (χ a ^ 2)
    rw [hσ, map_pow]
    apply CyclotomicThree.conj_apply_of_pow_eq_one
    change algebraMap (𝓞 K) K (χ a) ^ 3 = 1
    rw [← map_pow, ha3, map_one]
  have hχχ : χ * χ ≠ 1 := fun h ↦ hχ1 (by rw [← hχ3, pow_succ, pow_two, h, one_mul])
  set J := jacobiSum χ χ with hJ
  have hJσ : J * σ J = p := by
    have hinj := RingOfIntegers.coe_injective (K := K)
    have hK1 : χ.ringHomComp (algebraMap (𝓞 K) K) ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ1
    have hK2 : χ.ringHomComp (algebraMap (𝓞 K) K) * χ.ringHomComp (algebraMap (𝓞 K) K) ≠ 1 := by
      rw [← MulChar.ringHomComp_mul]
      exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hχχ
    have h := jacobiSum_mul_jacobiSum_inv
      (by rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.ne_zero.symm) hK1 hK1 hK2
    rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card,
      ← map_mul, ← hσχ, jacobiSum_ringHomComp] at h
    apply hinj
    rw [map_natCast]
    exact h
  -- `μ` divides `J(χ, χ)`
  have hμJ : μ ∣ J := by
    set N : ℤ := ∑ x : ZMod p, ((x.val : ℤ)) ^ k * (1 - (x.val : ℤ)) ^ k with hNdef
    have hpN : (p : ℤ) ∣ N := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hNdef]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      exact sum_zmod_pow_mul_one_sub_pow_eq_zero p (by omega)
    have hμN : μ ∣ (N : 𝓞 K) := by
      have := Int.cast_dvd_cast (α := 𝓞 K) _ _ hpN
      push_cast at this
      exact hμp.trans this
    have hJN : μ ∣ J - N := by
      rw [hJ, jacobiSum, hNdef, Int.cast_sum, ← sum_sub_distrib]
      refine dvd_sum fun x _ ↦ ?_
      have h1 := hχ (x.val : ℤ)
      have h2 := hχ (1 - (x.val : ℤ))
      have e1 : (((x.val : ℤ)) : ZMod p) = x := by simp
      have e2 : (((1 - (x.val : ℤ)) : ℤ) : ZMod p) = 1 - x := by simp
      rw [e1] at h1
      rw [e2] at h2
      push_cast at h1 h2 ⊢
      have : χ x * χ (1 - x) - (x.val : 𝓞 K) ^ k * (1 - (x.val : 𝓞 K)) ^ k =
          -(χ x * ((1 - (x.val : 𝓞 K)) ^ k - χ (1 - x)) +
            (1 - (x.val : 𝓞 K)) ^ k * ((x.val : 𝓞 K) ^ k - χ x)) := by ring
      rw [this]
      exact (dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)).neg_right
    have := dvd_add hJN hμN
    rwa [sub_add_cancel] at this
  -- `J(χ, χ) = μ * a` with `a` a unit
  obtain ⟨a, ha⟩ := hμJ
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have haσ : a * σ a = 1 := by
    have : (p : 𝓞 K) * (a * σ a) = (p : 𝓞 K) * 1 := by
      rw [mul_one]
      nth_rewrite 1 [hpμ]
      rw [← hJσ, ha, map_mul]
      ring
    exact mul_left_cancel₀ hp0 this
  have hau : IsUnit a := IsUnit.of_mul_eq_one (σ a) haσ
  -- `J(χ, χ) ≡ -1 mod λ²` and `μ ≡ 1 mod λ²` force `a = -1`
  have hJ1 : (η - 1) ^ 2 ∣ J + 1 := by
    obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by norm_num) hχ3 hχ3
      (by rw [ZMod.card]; omega) hη
    exact ⟨z, by rw [hJ, hz]; ring⟩
  have hcong : (η - 1) ^ 2 ∣ (hau.unit : 𝓞 K) - ((-1 : ℤ) : 𝓞 K) := by
    rw [IsUnit.unit_spec]
    push_cast
    have : a - -1 = (J + 1) - a * (μ - 1) := by rw [ha]; ring
    rw [this]
    exact dvd_sub hJ1 (dvd_mul_of_dvd_right (hlamsq3.trans hμ) _)
  rcases IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ hau.unit
    ⟨-1, hcong⟩ with h | h
  · exfalso
    have h' : a = 1 := by rw [← IsUnit.unit_spec hau, h, Units.val_one]
    rw [IsUnit.unit_spec, h'] at hcong
    have h2 : η - 1 ∣ ((2 : ℤ) : 𝓞 K) := by
      refine (dvd_pow_self _ two_ne_zero).trans ?_
      convert hcong using 1
      push_cast
      ring
    have := (hlamint 2).mp h2
    omega
  · have h' : a = -1 := by rw [← IsUnit.unit_spec hau, h, Units.val_neg, Units.val_one]
    rw [ha, h', mul_neg_one]

/-- **The Jacobi sum of the quadratic and a cubic character of a field with $q^2$ elements.** Let
$q$ be an odd prime with $q \equiv 2 \pmod 3$, let $F$ be a finite field with $q^2$ elements, let
$\phi$ be the quadratic character of $F$, and let $\chi : F \to \mathbb{C}$ be a multiplicative
character of order $3$, that is, $\chi^3 = 1$ and $\chi \ne 1$ (characters take the value $0$ at
$0$). Then the Jacobi sum $J(\phi, \chi) = \sum_{t \in F} \phi(t)\,\chi(1 - t)$ equals $q$.

The source states this for arbitrary characters $\phi$ and $\chi$ of $F^\times$; the identity
holds for the quadratic $\phi$ and a $\chi$ of order $3$, the characters of the sources it cites.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 13 (`integers-2026-A112-lem-13`), part (b). -/
theorem jacobiSum_quadraticChar_cubicChar_card_sq (q : ℕ) (hqp : q.Prime)
    (hq : q % 3 = 2) (hq2 : q ≠ 2) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = q ^ 2) (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) :
    jacobiSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) χ = q := by
  have : Fact q.Prime := ⟨hqp⟩
  -- the characteristic of `F` is `q`
  have hchar : ringChar F = q := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
    rw [hF] at hn
    have hdvd : ringChar F ∣ q := hp.dvd_of_dvd_pow (hn ▸ dvd_pow_self _ n.ne_zero)
    exact (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd
  have : CharP F q := hchar ▸ ringChar.charP F
  have hF2 : ringChar F ≠ 2 := hchar ▸ hq2
  -- values of `χ` at nonzero elements are cube roots of unity
  have hcube : ∀ {a : F}, a ≠ 0 → χ a ^ 3 = 1 := fun {a} ha ↦ by
    rw [← MulChar.pow_apply' χ (by norm_num), hχ3, MulChar.one_apply (Ne.isUnit ha)]
  -- `χ` is trivial on the prime field, so `χ 4 = 1`
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h2q : (2 : F) ^ q = 2 := by
    have := congrArg (ZMod.castHom (dvd_refl q) F) (ZMod.pow_card (2 : ZMod q))
    rwa [map_pow, map_ofNat] at this
  have hχ2 : χ 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, q = 3 * m + 2 := ⟨q / 3, by omega⟩
    have h1 : χ 2 ^ (3 * m + 1) = 1 := by
      have : (2 : F) ^ (3 * m + 1) = 1 := by
        have h' : (2 : F) ^ (3 * m + 1) * 2 = 1 * 2 := by
          rw [← pow_succ, ← hm, h2q, one_mul]
        exact mul_right_cancel₀ h2 h'
      rw [← map_pow, this, map_one]
    rw [pow_succ, pow_mul, hcube h2, one_pow, one_mul] at h1
    exact h1
  have hχ4 : χ 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, hχ2, one_mul]
  rw [jacobiSum_quadraticChar_eq_mul_jacobiSum_self hF2 hχ1, hχ4, one_mul]
  set J := jacobiSum χ χ with hJ
  -- Frobenius invariance: `J(χ, χ) = J(χ⁻¹, χ⁻¹)`
  have hχinv : χ ^ q = χ⁻¹ := by
    obtain ⟨m, hm⟩ : ∃ m, q = 3 * m + 2 := ⟨q / 3, by omega⟩
    rw [hm, pow_add, pow_mul, hχ3, one_pow, one_mul]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hχ3])
  have hfrob : jacobiSum χ⁻¹ χ⁻¹ = J := by
    rw [← hχinv, hJ, jacobiSum, jacobiSum]
    refine Fintype.sum_equiv (frobeniusEquiv F q).toEquiv _ _ fun x ↦ ?_
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, frobeniusEquiv_apply, frobenius_def]
    rw [← one_pow q, ← sub_pow_char, one_pow, MulChar.pow_apply' χ hqp.ne_zero,
      MulChar.pow_apply' χ hqp.ne_zero, ← map_pow, ← map_pow]
  have hχχ : χ * χ ≠ 1 := by
    intro h
    apply hχ1
    rw [← hχ3, pow_succ, pow_two, h, one_mul]
  have hJsq : J * J = (q : ℂ) ^ 2 := by
    have := jacobiSum_mul_jacobiSum_inv (by rw [ringChar.eq ℂ 0, hchar]; exact hqp.ne_zero.symm)
      hχ1 hχ1 hχχ
    rw [hfrob, hF] at this
    rw [this]; push_cast; ring
  have hpm : J = q ∨ J = -q := by
    have : (J - q) * (J + q) = 0 := by linear_combination hJsq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- `2 Re J + (q² - 2)` is divisible by `3`
  have hterm : ∀ x ∈ univ \ {(0 : F), 1}, 2 * (χ x * χ (1 - x)).re + 1 =
      3 * (if χ x * χ (1 - x) = 1 then 1 else 0) := by
    intro x hx
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hx
    apply two_mul_re_add_one_of_pow_three_eq_one
    rw [← map_mul]
    exact hcube (mul_ne_zero hx.1 (sub_ne_zero.mpr (Ne.symm hx.2)))
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Complex.re_sum, ← jacobiSum_eq_sum_sdiff,
    sum_const, card_sdiff_of_subset (subset_univ _), card_univ, card_pair zero_ne_one, hF,
    nsmul_eq_mul, mul_one] at hsum
  rcases hpm with h | h
  · exact h
  · exfalso
    rw [← hJ, h] at hsum
    simp only [Complex.neg_re, Complex.natCast_re] at hsum
    have hq1 : 2 ≤ q ^ 2 := by nlinarith [hqp.two_le]
    rw [Nat.cast_sub hq1] at hsum
    set S : ℤ := ∑ x ∈ univ \ {(0 : F), 1}, (if χ x * χ (1 - x) = 1 then (1 : ℤ) else 0) with hS
    have key : 2 * -(q : ℤ) + ((q : ℤ) ^ 2 - 2) = 3 * S := by
      have : ((2 * -(q : ℤ) + ((q : ℤ) ^ 2 - 2) : ℤ) : ℝ) = ((3 * S : ℤ) : ℝ) := by
        rw [hS]
        push_cast
        rw [← hsum]
        push_cast
        ring
      exact_mod_cast this
    have := congrArg (Int.cast : ℤ → ZMod 3) key
    push_cast at this
    have hq3 : ((q : ℕ) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, hq]; rfl
    rw [hq3] at this
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at this
    exact absurd this (by decide)

end MetaMathlibExt
