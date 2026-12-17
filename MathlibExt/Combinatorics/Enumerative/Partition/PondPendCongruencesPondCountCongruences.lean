/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence

/-!
# Congruences modulo 2, 3 and 4 for POND partitions

This file proves `pondCount_congruences`: for every natural number $n$,
$\mathrm{pond}(3n + 2) \equiv 0 \pmod{2}$, $\mathrm{pond}(27n + 26) \equiv 0 \pmod{3}$ and
$\mathrm{pond}(3n + 1) \equiv 0 \pmod{4}$.

Write $f_k = (q^k; q^k)_\infty$ (`qEulerProduct k`). Comparing infinite products gives the
generating function identity $f_2^2 f_3 f_{12} \sum_{n \ge 0} \mathrm{pond}(n) q^n = f_4 f_6^2$.
The coefficients are then read off from 3-sections of power series after reducing modulo
2, 3 and 4, using $f_{3k}(q) = f_k(q^3)$:

* modulo 2, $f_4 \equiv f_2^2$ and $f_{12} \equiv f_6^2$, so the generating function times $f_3$
  is $1$;
* modulo 4, $f_2^4 \equiv f_4^2$ (`qEulerProduct_pow_prime_pow_congruence`) and the
  3-dissection of $f_1^2 / f_2$ (`qEulerProduct_sq_div_three_dissection`) with $q^2$ for $q$
  leave no terms $q^{3n+1}$;
* modulo 3, $f_{3k} \equiv f_k^3$, and the same 3-dissection together with its version with
  $q^2$ for $q$ determines the successive 3-sections along
  $27n + 26 = 3(3(3n + 2) + 2) + 2$; the last of them vanishes.

## References

* James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
  Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999), Theorem 1.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

local notation "𝔢" => expand 3 (by norm_num : (3 : ℕ) ≠ 0)

namespace pondCount_congruences

/-! ### The generating function -/

private theorem isUnit_qEulerProduct {k : ℕ} (hk : 1 ≤ k) : IsUnit (𝔣 k) :=
  isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_qEulerProduct hk])

private def weight (i c : ℕ) : ℤ := if Odd i → c ≠ 1 then 1 else 0

private theorem genFun_eq :
    Nat.Partition.genFun weight = PowerSeries.mk fun n => (pondCount n : ℤ) := by
  ext n
  simp_rw [Nat.Partition.coeff_genFun, Finsupp.prod, weight, Finset.prod_boole]
  simp [pondCount, IsPondParts]

private theorem hasProd_euler (k : ℕ) (hk : 0 < k) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - (X ^ (i + 1)) ^ k) (𝔣 k) := by
  suffices Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) by
    simpa [qEulerProduct, ← pow_mul, mul_comm] using this.hasProd
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simp only [order_neg, order_X_pow]
  exact ENat.tendsto_natCast_nhds_top.comp <| Filter.tendsto_atTop_mono
    (fun i => Nat.le_mul_of_pos_left (i + 1) hk) (Filter.tendsto_add_atTop_nat 1)

-- The factor for a part of size i + 1 is geometric, with its linear term
-- removed exactly when the part is odd.
private theorem hasProd_correction :
    HasProd (fun i : ℕ => if Odd (i + 1) then
      1 - (X : ℤ⟦X⟧) ^ (i + 1) + (X ^ (i + 1)) ^ 2 else 1)
      (𝔣 1 * (PowerSeries.mk fun n => (pondCount n : ℤ))) := by
  rw [← genFun_eq]
  have heuler := hasProd_euler 1 (by decide)
  simp only [pow_one] at heuler
  apply (heuler.mul (Nat.Partition.hasProd_genFun weight)).congr_fun
  intro i
  let y : ℤ⟦X⟧ := X ^ (i + 1)
  let omitted := if Odd (i + 1) then y else 0
  have hy : y.constantCoeff = 0 := by simp [y]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  have h := hs.hasSum.sub (hasSum_ite_eq (1 : ℕ) omitted)
  have hfactor : 1 + ∑' j : ℕ, weight (i + 1) (j + 1) • y ^ (j + 1) =
      (∑' j : ℕ, y ^ j) - omitted := by
    rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
    simp only [pow_zero, Nat.zero_ne_one, ite_false, sub_zero]
    congr 1
    apply tsum_congr
    intro j
    by_cases he : Odd (i + 1) <;> cases j <;> simp [weight, omitted, he]
  simp only [pow_mul]
  change (if Odd (i + 1) then 1 - y + y ^ 2 else 1) =
    (1 - y) * (1 + ∑' j : ℕ, weight (i + 1) (j + 1) • y ^ (j + 1))
  rw [hfactor, mul_sub, mul_comm (1 - y) (∑' j : ℕ, y ^ j),
    WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy]
  by_cases he : Odd (i + 1) <;> simp [omitted, he]
  ring

-- Index the product for f_(2k) by all positive part sizes, with factor 1 at odd sizes.
private theorem hasProd_evenEuler (k : ℕ) (hk : 0 < k) :
    HasProd (fun i : ℕ => if Even (i + 1) then 1 - ((X : ℤ⟦X⟧) ^ (i + 1)) ^ k else 1)
      (𝔣 (2 * k)) := by
  rw [← one_mul (𝔣 (2 * k))]
  apply HasProd.even_mul_odd
  · apply hasProd_one.congr_fun
    intro i
    simp [parity_simps]
  · apply ((hasProd_euler (2 * k) (by omega))).congr_fun
    intro i
    rw [ite_eq_left (show Even (2 * i + 1 + 1) from ⟨i + 1, by omega⟩), ← pow_mul, ← pow_mul]
    ring_nf

/-- The generating function of POND partitions with denominators cleared. -/
private theorem genFun_identity :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ)) = 𝔣 4 * 𝔣 6 ^ 2 := by
  have lhs := (((hasProd_euler 3 (by decide)).mul hasProd_correction).mul
    ((hasProd_evenEuler 1 (by decide)).mul (hasProd_euler 2 (by decide)))).mul
    (hasProd_evenEuler 6 (by decide))
  have rhs := (((hasProd_euler 1 (by decide)).mul (hasProd_evenEuler 2 (by decide))).mul
    (hasProd_evenEuler 3 (by decide))).mul (hasProd_euler 6 (by decide))
  have key : 𝔣 1 * (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ))) =
      𝔣 1 * (𝔣 4 * 𝔣 6 ^ 2) := by
    have := HasProd.unique lhs (rhs.congr_fun fun i => by
      by_cases he : Odd (i + 1)
      · have hne : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr he
        simp only [he, hne, ite_true, ite_false]
        ring
      · have hev : Even (i + 1) := Nat.not_odd_iff_even.mp he
        simp only [he, hev, ite_true, ite_false]
        ring)
    linear_combination this
  exact (isUnit_qEulerProduct le_rfl).mul_left_cancel key

/-! ### Expansions of the Euler products -/

private theorem expand_qEulerProduct (j k : ℕ) (hj : j ≠ 0) (hk : k ≠ 0) :
    expand j hj (𝔣 k) = 𝔣 (j * k) := by
  rw [qEulerProduct_eq_expand k hk, qEulerProduct_eq_expand (j * k) (Nat.mul_ne_zero hj hk),
    expand_mul]

private theorem map_qEulerProduct_mul {R : Type*} [CommRing R] (f : ℤ →+* R) (j k : ℕ)
    (hj : j ≠ 0) (hk : k ≠ 0) : map f (𝔣 (j * k)) = expand j hj (map f (𝔣 k)) := by
  rw [← expand_qEulerProduct j k hj hk, map_expand]

private theorem isUnit_map_qEulerProduct {R : Type*} [CommRing R] (f : ℤ →+* R) {k : ℕ}
    (hk : 1 ≤ k) : IsUnit (map f (𝔣 k)) :=
  (isUnit_qEulerProduct hk).map (map f)

/-! ### Three-sections of power series -/

section sections

variable {R : Type*} [CommRing R]

/-- The series `∑ aₙ qⁿ` mapped to `∑ a₍₃ₙ₊ᵣ₎ qⁿ`. -/
private noncomputable def sec (r : ℕ) (F : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (3 * n + r) F

private theorem coeff_sec (r n : ℕ) (F : R⟦X⟧) : coeff n (sec r F) = coeff (3 * n + r) F :=
  coeff_mk _ _

private theorem coeff_X_mul' (F : R⟦X⟧) (m : ℕ) :
    coeff m (X * F) = if 1 ≤ m then coeff (m - 1) F else 0 := by
  simpa using coeff_X_pow_mul' F 1 m

private theorem coeff_combo (A B C : R⟦X⟧) (m : ℕ) :
    coeff m (𝔢 A + X * 𝔢 B + X ^ 2 * 𝔢 C) =
      if m % 3 = 0 then coeff (m / 3) A else if m % 3 = 1 then coeff (m / 3) B
        else coeff (m / 3) C := by
  simp only [map_add, coeff_X_mul', coeff_X_pow_mul', coeff_expand]
  split_ifs <;> (try simp only [add_zero, zero_add]) <;>
    first | omega | exact congrArg (coeff · _) (by omega)

private theorem sec_decomp (F : R⟦X⟧) :
    F = 𝔢 (sec 0 F) + X * 𝔢 (sec 1 F) + X ^ 2 * 𝔢 (sec 2 F) := by
  ext m
  rw [coeff_combo]
  split_ifs <;> rw [coeff_sec] <;> exact congrArg (coeff · _) (by omega)

private theorem sec_combo (A B C : R⟦X⟧) :
    sec 0 (𝔢 A + X * 𝔢 B + X ^ 2 * 𝔢 C) = A ∧ sec 1 (𝔢 A + X * 𝔢 B + X ^ 2 * 𝔢 C) = B ∧
      sec 2 (𝔢 A + X * 𝔢 B + X ^ 2 * 𝔢 C) = C := by
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;> rw [coeff_sec, coeff_combo] <;>
    split_ifs <;> first | omega | exact congrArg (coeff · _) (by omega)

private theorem sec_of_eq {F T A B C : R⟦X⟧} (h : F * 𝔢 T = 𝔢 A + X * 𝔢 B + X ^ 2 * 𝔢 C) :
    sec 0 F * T = A ∧ sec 1 F * T = B ∧ sec 2 F * T = C := by
  have h' : F * 𝔢 T = 𝔢 (sec 0 F * T) + X * 𝔢 (sec 1 F * T) + X ^ 2 * 𝔢 (sec 2 F * T) := by
    conv_lhs => rw [sec_decomp F]
    simp only [map_mul]
    ring
  obtain ⟨h0, h1, h2⟩ := sec_combo (sec 0 F * T) (sec 1 F * T) (sec 2 F * T)
  obtain ⟨k0, k1, k2⟩ := sec_combo A B C
  rw [← h', h] at h0 h1 h2
  exact ⟨h0.symm.trans k0, h1.symm.trans k1, h2.symm.trans k2⟩

end sections

/-! ### The three congruences in reduced coefficient rings -/

private theorem expand_card_zmod (p : ℕ) [Fact p.Prime] (F : (ZMod p)⟦X⟧) :
    expand p (Fact.out : p.Prime).ne_zero F = F ^ p := by
  simpa [ZMod.card] using FiniteField.PowerSeries.expand_card F

private theorem mod_two_algebra {R : Type*} [CommRing R] {G h1 h2 h6 : R⟦X⟧} (u1 : IsUnit h1)
    (u2 : IsUnit h2) (u6 : IsUnit h6) (HG : h2 ^ 2 * 𝔢 h1 * h6 ^ 2 * G = h2 ^ 2 * h6 ^ 2)
    (n : ℕ) : coeff (3 * n + 2) G = 0 := by
  have E : G * 𝔢 h1 = 𝔢 1 + X * 𝔢 0 + X ^ 2 * 𝔢 0 :=
    ((u2.pow 2).mul (u6.pow 2)).mul_left_cancel (by
      simp only [map_one, map_zero]
      linear_combination HG)
  have H := (u1.mul_left_eq_zero).mp (sec_of_eq E).2.2
  simpa [coeff_sec] using congrArg (coeff n) H

private theorem mod_four_algebra {R : Type*} [CommRing R] {G m1 m2 m4 : R⟦X⟧} (u1 : IsUnit m1)
    (u2 : IsUnit m2) (u4 : IsUnit m4) (HG : m2 ^ 2 * 𝔢 m1 * 𝔢 m4 * G = m4 * 𝔢 m2 ^ 2)
    (L : m2 ^ 4 = m4 ^ 2)
    (Φ : m2 ^ 2 * 𝔢 m4 * 𝔢 (𝔢 m2) * 𝔢 (𝔢 m4) =
      m4 * 𝔢 m4 * 𝔢 (𝔢 m2) ^ 3 - 2 * X ^ 2 * m4 * 𝔢 m2 * 𝔢 (𝔢 m4) ^ 3)
    (n : ℕ) : coeff (3 * n + 1) G = 0 := by
  have E : G * 𝔢 (m1 * m4 ^ 2 * 𝔢 m2 * 𝔢 m4) =
      𝔢 (m2 ^ 2 * m4 * 𝔢 m2 ^ 3) + X * 𝔢 0 + X ^ 2 * 𝔢 (-2 * m2 ^ 3 * 𝔢 m4 ^ 3) := by
    refine (u4.pow 2).mul_left_cancel ?_
    simp only [map_mul, map_pow, map_neg, map_zero, map_ofNat]
    linear_combination (m2 ^ 2 * 𝔢 m4 * 𝔢 (𝔢 m2) * 𝔢 (𝔢 m4)) * HG + (m4 * 𝔢 m2 ^ 2) * Φ -
      (G * 𝔢 m1 * 𝔢 m4 ^ 2 * 𝔢 (𝔢 m2) * 𝔢 (𝔢 m4)) * L
  have uT : IsUnit (m1 * m4 ^ 2 * 𝔢 m2 * 𝔢 m4) :=
    ((u1.mul (u4.pow 2)).mul (u2.map _)).mul (u4.map _)
  have H := (uT.mul_left_eq_zero).mp (sec_of_eq E).2.1
  simpa [coeff_sec] using congrArg (coeff n) H

private theorem mod_three_algebra {G g1 g2 g4 : (ZMod 3)⟦X⟧} (u1 : IsUnit g1) (u2 : IsUnit g2)
    (u4 : IsUnit g4) (x1 : expand 2 two_ne_zero g1 = g2) (x2 : expand 2 two_ne_zero g2 = g4)
    (HG : g2 ^ 2 * g1 ^ 3 * g4 ^ 3 * G = g4 * (g2 ^ 3) ^ 2)
    (HΦ : g1 ^ 2 * g2 ^ 3 * (g1 ^ 3) ^ 3 * (g2 ^ 3) ^ 3 =
      g2 * g2 ^ 3 * ((g1 ^ 3) ^ 3) ^ 3 - 2 * X * g2 * g1 ^ 3 * ((g2 ^ 3) ^ 3) ^ 3)
    (n : ℕ) : coeff (27 * n + 26) G = 0 := by
  have fr (F : (ZMod 3)⟦X⟧) : 𝔢 F = F ^ 3 := expand_card_zmod 3 F
  have HG' : G * g1 ^ 3 * g4 ^ 2 = g2 ^ 4 :=
    ((u2.pow 2).mul u4).mul_left_cancel (by linear_combination HG)
  have S : (g1 * g2) ^ 8 = g1 ^ 24 - 2 * X * g2 ^ 24 :=
    ((u1.pow 3).mul (u2.pow 4)).mul_left_cancel (by linear_combination HΦ)
  have S2 : (g2 * g4) ^ 8 = g2 ^ 24 - 2 * X ^ 2 * g4 ^ 24 := by
    simpa [x1, x2, expand_X, map_ofNat] using congrArg (expand 2 two_ne_zero) S
  have Ea : G * 𝔢 (g1 * (g2 * g4) ^ 6) = 𝔢 (g2 ^ 18) + X * 𝔢 (4 * X * g2 ^ 2 * g4 ^ 16) +
      X ^ 2 * 𝔢 (-4 * g2 ^ 10 * g4 ^ 8) := by
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_X, fr g1, fr g2, fr g4]
    linear_combination (g2 ^ 18 * g4 ^ 16) * HG' +
      (g2 ^ 6 * ((g2 * g4) ^ 8 + g2 ^ 24 - 2 * X ^ 2 * g4 ^ 24)) * S2
  have Ha := (sec_of_eq Ea).2.2
  have Eb : sec 2 G * 𝔢 (g1 ^ 3 * g2 ^ 4 * g4 ^ 2) =
      𝔢 (-4 * (g1 ^ 8 * g2 ^ 8 + 4 * X * g2 ^ 8 * g4 ^ 8)) + X * 𝔢 (8 * g2 ^ 16) +
        X ^ 2 * 𝔢 (8 * g1 ^ 8 * g4 ^ 8) := by
    simp only [map_mul, map_pow, map_neg, map_add, map_ofNat, expand_X, fr g1, fr g2, fr g4]
    linear_combination (g1 ^ 8 * g2 ^ 6) * Ha + (-4 * (g2 * g4) ^ 8) * S +
      (-4 * (g1 ^ 24 - 2 * X * g2 ^ 24)) * S2
  have Hb := (sec_of_eq Eb).2.2
  have Ec : sec 2 (sec 2 G) * 𝔢 (g1 * g2 ^ 4 * g4 ^ 2) =
      𝔢 (8 * g4 ^ 4 * g1 ^ 8) + X * 𝔢 (-16 * g4 ^ 4 * g2 ^ 8) + X ^ 2 * 𝔢 0 := by
    simp only [map_mul, map_pow, map_neg, map_zero, map_ofNat, fr g1, fr g2, fr g4]
    linear_combination (g2 ^ 8 * g4 ^ 4) * Hb + (8 * g4 ^ 12) * S
  have H := ((u1.mul (u2.pow 4)).mul (u4.pow 2)).mul_left_eq_zero.mp (sec_of_eq Ec).2.2
  have := congrArg (coeff n) H
  simp only [coeff_sec, map_zero] at this
  rwa [show 3 * (3 * (3 * n + 2) + 2) + 2 = 27 * n + 26 by ring] at this

end pondCount_congruences

/-- **Generating function for POND partitions.** Let $\mathrm{pond}(n)$ be the number of POND
partitions of $n$, and let $f_k = \prod_{m \ge 1} (1 - q^{km})$. Then, as integer power series
in $q$, $f_2^2 f_3 f_{12} \sum_{n \ge 0} \mathrm{pond}(n) q^n = f_4 f_6^2$. This is the identity
$\sum_{n \ge 0} \mathrm{pond}(n) q^n = f_4 f_6^2 / (f_2^2 f_3 f_{12})$ with the denominator
cleared.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 17
(`jis-2024-24.4.7-thm-17`). -/
public theorem pondCount_generatingFunction :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ)) =
      𝔣 4 * 𝔣 6 ^ 2 :=
  pondCount_congruences.genFun_identity

open pondCount_congruences in
/-- **Congruences modulo 2, 3 and 4 for POND partitions.** Let $\mathrm{pond}(m)$ be the number
of POND partitions of $m$. For every natural number $n$, $\mathrm{pond}(3n + 2) \equiv 0 \pmod{2}$,
$\mathrm{pond}(27n + 26) \equiv 0 \pmod{3}$ and $\mathrm{pond}(3n + 1) \equiv 0 \pmod{4}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 1 (`jis-2024-24.4.7-thm-1`). -/
public theorem pondCount_congruences (n : ℕ) :
    pondCount (3 * n + 2) ≡ 0 [MOD 2] ∧ pondCount (27 * n + 26) ≡ 0 [MOD 3] ∧
      pondCount (3 * n + 1) ≡ 0 [MOD 4] := by
  have toModEq (p m : ℕ)
      (h : coeff m (map (Int.castRingHom (ZMod p)) (mk fun k => (pondCount k : ℤ))) = 0) :
      pondCount m ≡ 0 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
  refine ⟨toModEq 2 _ ?_, toModEq 3 _ ?_, toModEq 4 _ ?_⟩
  · set f := Int.castRingHom (ZMod 2)
    have HG := congrArg (map f) genFun_identity
    have e3 : map f (𝔣 3) = 𝔢 (map f (𝔣 1)) :=
      map_qEulerProduct_mul f 3 1 (by norm_num) one_ne_zero
    have e4 : map f (𝔣 4) = map f (𝔣 2) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, map_qEulerProduct_mul f 2 2 two_ne_zero two_ne_zero,
        expand_card_zmod 2]
    have e12 : map f (𝔣 12) = map f (𝔣 6) ^ 2 := by
      rw [show 12 = 2 * 6 from rfl, map_qEulerProduct_mul f 2 6 two_ne_zero (by norm_num),
        expand_card_zmod 2]
    simp only [map_mul, map_pow, e3, e4, e12] at HG
    exact mod_two_algebra (isUnit_map_qEulerProduct f le_rfl)
      (isUnit_map_qEulerProduct f (k := 2) (by norm_num))
      (isUnit_map_qEulerProduct f (k := 6) (by norm_num)) HG n
  · set f := Int.castRingHom (ZMod 3)
    have c (k : ℕ) (hk : k ≠ 0) : map f (𝔣 (3 * k)) = map f (𝔣 k) ^ 3 := by
      rw [map_qEulerProduct_mul f 3 k (by norm_num) hk, expand_card_zmod 3]
    have x (k : ℕ) (hk : k ≠ 0) : expand 2 two_ne_zero (map f (𝔣 k)) = map f (𝔣 (2 * k)) :=
      (map_qEulerProduct_mul f 2 k two_ne_zero hk).symm
    have HG := congrArg (map f) genFun_identity
    have HΦ := congrArg (map f) qEulerProduct_sq_div_three_dissection
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_X] at HG HΦ
    rw [c 4 (by norm_num), c 2 (by norm_num), c 1 one_ne_zero] at HG
    rw [c 3 (by norm_num), c 6 (by norm_num), c 1 one_ne_zero, c 2 (by norm_num)] at HΦ
    exact mod_three_algebra (isUnit_map_qEulerProduct f le_rfl)
      (isUnit_map_qEulerProduct f (k := 2) (by norm_num))
      (isUnit_map_qEulerProduct f (k := 4) (by norm_num))
      (x 1 one_ne_zero) (x 2 two_ne_zero) HG HΦ n
  · set f := Int.castRingHom (ZMod 4)
    have c (k : ℕ) (hk : k ≠ 0) : map f (𝔣 (3 * k)) = 𝔢 (map f (𝔣 k)) :=
      map_qEulerProduct_mul f 3 k (by norm_num) hk
    have x (k : ℕ) (hk : k ≠ 0) : expand 2 two_ne_zero (map f (𝔣 k)) = map f (𝔣 (2 * k)) :=
      (map_qEulerProduct_mul f 2 k two_ne_zero hk).symm
    have L : map f (𝔣 2) ^ 4 = map f (𝔣 4) ^ 2 := by
      ext k
      have h := qEulerProduct_pow_prime_pow_congruence 2 2 1 2 Nat.prime_two (by norm_num)
        le_rfl (by norm_num) k
      simp only [← map_pow, coeff_map]
      exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (by simpa using h)
    have HG := congrArg (map f) genFun_identity
    have HΦ := congrArg (fun F => expand 2 two_ne_zero (map f F))
      qEulerProduct_sq_div_three_dissection
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_X, expand_X, x 1 one_ne_zero,
      x 2 two_ne_zero, x 3 (by norm_num), x 6 (by norm_num), x 9 (by norm_num),
      x 18 (by norm_num)] at HG HΦ
    rw [c 1 one_ne_zero, c 4 (by norm_num), c 2 (by norm_num)] at HG
    rw [c 12 (by norm_num), c 6 (by norm_num), c 4 (by norm_num), c 2 (by norm_num)] at HΦ
    exact mod_four_algebra (isUnit_map_qEulerProduct f le_rfl)
      (isUnit_map_qEulerProduct f (k := 2) (by norm_num))
      (isUnit_map_qEulerProduct f (k := 4) (by norm_num))
      HG L (by linear_combination HΦ) n

end MetaMathlibExt
