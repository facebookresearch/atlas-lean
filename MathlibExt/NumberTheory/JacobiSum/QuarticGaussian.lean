/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import MathlibExt.NumberTheory.GaussianIntPrimeBasics
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The quartic Jacobi sum at a primary Gaussian prime

The quartic Euler criterion implies that the prime divides the Jacobi sum. Their equal norms
leave a Gaussian unit to determine. The involution $t \mapsto 1-t$ in the sum gives the
congruence modulo $2+2i$ that singles out this unit, including its sign.

## References

* M. Budden, N. Calkins, W. N. Hack, J. Lambert and K. Thompson,
  [*Enumeration of triangles in quartic residue graphs*](https://math.colgate.edu/~integers/l48/l48.pdf),
  INTEGERS 11 (2011), A48, §4, Theorem 3, pp. 11–13.
-/

open Finset
open scoped ComplexConjugate

namespace GaussianInt

local notation "G" => GaussianInt
local notation "λ₁" => (⟨1, 1⟩ : G)
local notation "m₀" => (⟨2, 2⟩ : G)

private lemma fourth_pow_unit {x : G} (h : IsUnit x) : x ^ 4 = 1 := by
  rcases (gaussianInt_isUnit_iff x).mp h with rfl | rfl | rfl | rfl <;> decide

private lemma unit_mod_ram {x : G} (h : IsUnit x) : λ₁ ∣ x - 1 := by
  rcases (gaussianInt_isUnit_iff x).mp h with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨⟨-1, 1⟩, by decide⟩
  · exact ⟨⟨0, 1⟩, by decide⟩
  · exact ⟨-1, by decide⟩

private lemma unit_sign {x k : G} (hu : IsUnit x) (hk : k ^ 2 = 1)
    (h : m₀ ∣ x - (k - 2)) : x = -k := by
  have hn := map_dvd (Zsqrtd.normMonoidHom (d := -1)) h
  rcases (gaussianInt_isUnit_iff x).mp hu with rfl | rfl | rfl | rfl <;>
    rcases sq_eq_one_iff.mp hk with rfl | rfl <;> revert hn <;> decide

variable {p : ℕ} [Fact p.Prime]

private lemma two_ne_zero_mod_four (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  have hn : ¬p ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := (Fact.out : p.Prime).two_le
    omega
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hn

private lemma value_at_half (χ : MulChar (ZMod p) G) (hp : p % 4 = 1) :
    χ ((2 : ZMod p)⁻¹) ^ 2 = χ (-1) := by
  have h2 := two_ne_zero_mod_four hp
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hpow : (1 + s) ^ 4 = -(4 : ZMod p) := by linear_combination (s ^ 2 + 4 * s + 5) * -hs
  have hs0 : 1 + s ≠ 0 := by
    intro h; have : s = -1 := eq_neg_of_add_eq_zero_right h
    rw [this] at hs; apply h2; linear_combination -hs
  have h4 : χ (4 : ZMod p) = χ (-1) := by
    rw [show (4 : ZMod p) = (-1) * (1 + s) ^ 4 by rw [hpow]; ring, map_mul, map_pow,
      fourth_pow_unit ((isUnit_iff_ne_zero.mpr hs0).map χ), mul_one]
  have hsign : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  apply mul_right_cancel₀ (c := χ (-1)) ((isUnit_neg_one.map χ).ne_zero)
  rw [← pow_two, hsign, ← h4, ← map_pow, ← map_mul]
  convert χ.map_one using 2
  field_simp
  norm_num

-- The involution x ↦ 1-x fixes precisely 1/2. Off 0, 1, and 1/2, both terms in a pair are
-- the same Gaussian unit and therefore have sum 2 modulo 2+2i.
private lemma jacobi_congruence (χ : MulChar (ZMod p) G) (hp : p % 4 = 1) :
    m₀ ∣ jacobiSum χ χ - (χ (-1) - 2) := by
  classical
  have h2 := two_ne_zero_mod_four hp
  let t : ZMod p := 2⁻¹
  have ht : 2 * t = 1 := by exact mul_inv_cancel₀ h2
  have htf : 1 - t = t := by linear_combination -ht
  have ht0 : t ≠ 0 := inv_ne_zero h2
  have ht1 : t ≠ 1 := by intro he; rw [he] at htf; simp at htf
  let w (x : ZMod p) := χ x * χ (1 - x)
  let f (x : ZMod p) : G := 1 - (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) +
    (if x = t then χ (-1) - 1 else 0)
  have hw (x) : w (1 - x) = w x := by simp [w, mul_comm]
  have hf (x : ZMod p) : f (1 - x) = f x := by
    have h₀ : 1 - x = 0 ↔ x = 1 := by constructor <;> intro h <;> linear_combination -h
    have h₁ : 1 - x = 1 ↔ x = 0 := by constructor <;> intro h <;> linear_combination -h
    have hfix : 1 - x = t ↔ x = t := by constructor <;> intro h <;> linear_combination htf - h
    simp only [f, h₀, h₁, hfix]; ring
  have hwt : w t = f t := by simp [w, f, ht0, ht1, htf, ← pow_two, value_at_half χ hp, t]
  let I := Ideal.span ({m₀} : Set G)
  let r := Ideal.Quotient.mk I
  have hd (x : ZMod p) : m₀ ∣ 2 * (w x - f x) := by
    by_cases h : x = t
    · simp [h, hwt]
    by_cases h0 : x = 0
    · simp [h0, w, f, ht0.symm, MulChar.map_zero]
    by_cases h1 : x = 1
    · simp [h1, w, f, ht1.symm, MulChar.map_zero]
    have hu : IsUnit (w x) := ((isUnit_iff_ne_zero.mpr h0).map χ).mul
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h1))).map χ)
    have hf1 : f x = 1 := by simp [f, h, h0, h1]
    rw [hf1, show m₀ = 2 * λ₁ by decide]
    exact mul_dvd_mul_left 2 (unit_mod_ram hu)
  have hs : ∑ x : ZMod p, r (w x - f x) = 0 := by
    apply sum_involution (fun x _ ↦ 1 - x)
    · intro x _
      rw [hw, hf, ← map_add, ← two_mul]
      exact (Ideal.Quotient.eq_zero_iff_dvd m₀ _).2 (hd x)
    · intro x _ hn he
      have hx : x = t := by apply mul_left_cancel₀ h2; linear_combination -he - ht
      exact hn (by simp [hx, hwt])
    · simp
    · simp
  have hsum : ∑ x : ZMod p, f x = p + χ (-1) - 3 := by
    simp [f, sum_add_distrib, sum_sub_distrib, ZMod.card]; ring
  have hj : m₀ ∣ jacobiSum χ χ - (p + χ (-1) - 3) := by
    apply (Ideal.Quotient.eq_zero_iff_dvd m₀ _).mp
    rwa [← hsum, jacobiSum, ← sum_sub_distrib, map_sum]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  have hm : m₀ ∣ (p : G) - 1 := by
    rw [hk]; push_cast
    have hm4 : m₀ ∣ (4 : G) := ⟨⟨1, -1⟩, by decide⟩
    simpa using dvd_mul_of_dvd_left hm4 (k : G)
  convert dvd_add hj hm using 1
  ring

-- Reducing the Jacobi sum modulo π turns it into a sum of polynomial values of degree < p-1.
private lemma binomial_sum_zero (k : ℕ) (hk : 2 * k < p - 1) :
    ∑ x : ZMod p, x ^ k * (1 - x) ^ k = 0 := by
  have h (x : ZMod p) : x ^ k * (1 - x) ^ k =
      ∑ j ∈ range (k + 1), ((-1) ^ j * k.choose j) * x ^ (k + j) := by
    rw [show 1 - x = -x + 1 by ring, add_pow, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [neg_pow, pow_add]; ring
  simp_rw [h]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by
    rw [ZMod.card]; have := mem_range.mp hj; omega), mul_zero]

private lemma divisible_and_nonquadratic (π : G) (hN : π.norm = (p : ℤ)) (hp : p % 4 = 1)
    (χ : MulChar (ZMod p) G) (hχ : ∀ t : ℤ, π ∣ (t : G) ^ ((p - 1) / 4) - χ t) :
    π ∣ jacobiSum χ χ ∧ χ * χ ≠ 1 := by
  let I := Ideal.span ({π} : Set G)
  have hp' := (Fact.out : p.Prime)
  have hπ : Prime π := gaussianInt_prime_of_natAbs_norm_prime (by simpa [hN] using hp')
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ.irreducible
  let Q := G ⧸ I
  let _ : Field Q := Ideal.Quotient.field I
  let r : G →+* Q := Ideal.Quotient.mk I
  have hdiv : π ∣ (p : G) :=
    ⟨star π, by simpa only [hN, Int.cast_natCast] using Zsqrtd.norm_eq_mul_conj π⟩
  have hpz : (p : Q) = 0 := by
    rw [← map_natCast r p]; exact (Ideal.Quotient.eq_zero_iff_dvd π _).2 hdiv
  have : CharP Q p := (CharP.ringChar_of_prime_eq_zero hp' hpz) ▸ ringChar.charP Q
  let v : ZMod p →+* Q := ZMod.castHom (dvd_refl p) Q
  let k := (p - 1) / 4
  have hk : 2 * k < p - 1 := by dsimp [k]; have := hp'.two_le; omega
  have hk0 : 0 < k := by dsimp [k]; have := hp'.two_le; omega
  have hred (x : ZMod p) : r (χ x) = v (x ^ k) := by
    have h := (Ideal.Quotient.eq_zero_iff_dvd π _).2 (hχ (x.val : ℤ))
    change r _ = 0 at h
    rw [map_sub, sub_eq_zero, map_pow, map_intCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val] at h
    have hvx : v x = (x.val : Q) := by
      nth_rw 1 [← ZMod.natCast_zmod_val x]
      exact map_natCast v x.val
    rw [map_pow v, hvx]; exact h.symm
  constructor
  · apply (Ideal.Quotient.eq_zero_iff_dvd π _).1
    change r (∑ x : ZMod p, χ x * χ (1-x)) = 0
    calc
      _ = v (∑ x : ZMod p, x ^ k * (1 - x) ^ k) := by
        rw [map_sum, map_sum]
        exact sum_congr rfl fun x _ ↦ by rw [map_mul r, map_mul v, hred, hred]
      _ = 0 := by rw [binomial_sum_zero k hk, map_zero]
  · intro hχ₂
    obtain ⟨u, hu⟩ : ∃ u : (ZMod p)ˣ, u ^ (2 * k) ≠ 1 := exists_pow_ne_one_of_isCyclic
      (by omega : 2 * k ≠ 0) (by
        simpa [Nat.card_eq_fintype_card, ZMod.card_units, Nat.totient_prime hp'] using hk)
    apply hu
    apply Units.ext
    apply v.injective
    have h := congrArg r (DFunLike.congr_fun hχ₂ (u : ZMod p))
    rw [MulChar.mul_apply, MulChar.one_apply u.isUnit, map_mul, hred, map_one] at h
    simpa [Units.val_pow_eq_pow_val, two_mul, pow_add, map_mul] using h

/-- **Quartic Jacobi sum at a primary Gaussian prime.** Let $p\equiv1\pmod4$ be prime, and let
$\pi$ be a Gaussian integer of norm $p$ with $\pi\equiv1\pmod{2+2i}$. Let $\chi$ be the quartic
residue character modulo $\pi$: its Gaussian-integer value at an integer $t$ reduced modulo $p$
is congruent to $t^{(p-1)/4}$ modulo $\pi$, and it is zero at zero. Writing
$J(\chi,\chi)=\sum_{t\in\mathbb{Z}/p\mathbb{Z}}\chi(t)\,\chi(1-t)$, one has
$J(\chi,\chi)=-\chi(-1)\pi$.

Source: M. Budden, N. Calkins, W. N. Hack, J. Lambert and K. Thompson,
[*Enumeration of triangles in quartic residue graphs*](https://math.colgate.edu/~integers/l48/l48.pdf),
INTEGERS 11 (2011), A48, §4, Theorem 3 (statement p. 11, proof pp. 12–13). -/
public theorem jacobiSum_quartic_eq_neg_mul (hp : p % 4 = 1) (π : G) (hN : π.norm = (p : ℤ))
    (hπ : m₀ ∣ π - 1) (χ : MulChar (ZMod p) G)
    (hχ : ∀ t : ℤ, π ∣ (t : G) ^ ((p - 1) / 4) - χ t) : jacobiSum χ χ = -χ (-1) * π := by
  obtain ⟨⟨u, hu⟩, hχ₂⟩ := divisible_and_nonquadratic π hN hp χ hχ
  let φ := χ.ringHomComp toComplex
  have hφ₂ : φ * φ ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, MulChar.ringHomComp_ne_one_iff toComplex_injective]
    exact hχ₂
  have hφ : φ ≠ 1 := fun h ↦ hφ₂ (by rw [h, one_mul])
  have hJ := jacobiSum_mul_jacobiSum_inv
    (by rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact (Fact.out : p.Prime).ne_zero.symm)
    hφ hφ hφ₂
  have hstar : φ.ringHomComp (starRingEnd ℂ) = φ⁻¹ := MulChar.star_eq_inv φ
  rw [← hstar, jacobiSum_ringHomComp φ φ (starRingEnd ℂ), ZMod.card,
    show jacobiSum φ φ = toComplex (jacobiSum χ χ) from jacobiSum_ringHomComp ..] at hJ
  have hnorm : (jacobiSum χ χ).norm = p := by
    apply Int.cast_injective (α := ℂ)
    rw [GaussianInt.intCast_complex_norm, ← Complex.mul_conj]
    exact hJ
  rw [hu, Zsqrtd.norm_mul, hN] at hnorm
  have hun : u.norm = 1 := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    simpa using hnorm
  have h1 : IsUnit u := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).1 hun
  have hcong := jacobi_congruence χ hp
  rw [hu] at hcong
  have h' : m₀ ∣ u - (χ (-1) - 2) := by
    convert dvd_sub hcong (dvd_mul_of_dvd_left hπ u) using 1
    ring
  have hsign : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  rw [hu, unit_sign h1 hsign h', mul_comm]

end GaussianInt
