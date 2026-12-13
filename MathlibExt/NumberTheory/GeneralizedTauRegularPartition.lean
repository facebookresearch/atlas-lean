/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedTau
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedTauCoprime

/-!
# Ramanujan's tau function modulo divisors of 24

`MetaMathlibExt.ramanujanTau_modEq_divisors_twentyfour` gives five families of
congruences for `MetaMathlibExt.generalizedTau 24`. Coprime cancellation proves
all cases except residue six; Gauss's square theta identity proves that case modulo eight.

## Main results

* `MetaMathlibExt.ramanujanTau_modEq_divisors_twentyfour`

## References

S. Sriram and A. David Christopher, *Congruences Relating Regular Partition
Functions, a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559).
-/

namespace MetaMathlibExt

open PowerSeries

private theorem four_mul_map_sq (f : ℤ⟦X⟧) :
    4 * map (Int.castRingHom (ZMod 8)) (f ^ 2) =
      4 * map (Int.castRingHom (ZMod 8)) (expand 2 two_ne_zero f) := by
  ext n
  have h : coeff n (f ^ 2) ≡ coeff n (expand 2 two_ne_zero f) [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    change (Int.castRingHom (ZMod 2)) _ = (Int.castRingHom (ZMod 2)) _
    rw [← coeff_map, ← coeff_map, map_pow, map_expand,
      ← map_frobenius_expand 2 two_ne_zero, ZMod.frobenius_zmod, map_id, id_eq]
  have h8 : 4 * coeff n (f ^ 2) ≡ 4 * coeff n (expand 2 two_ne_zero f) [ZMOD 8] :=
    h.mul_left'
  simpa only [coeff_ofNat_mul, coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat] using
    (ZMod.intCast_eq_intCast_iff _ _ 8).mpr h8

private theorem theta_coeff_three_mod_four (n : ℕ) (hn : n % 4 = 3) :
    coeff n (positiveUnilateralSeries (fun k => k ^ 2) (fun k => (-1 : ℤ) ^ k)) = 0 := by
  rw [coeff_positiveUnilateralSeries]
  apply Finset.sum_eq_zero
  intro k _
  apply ite_eq_right
  intro hk
  rw [← hk, Nat.pow_mod] at hn
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> simp [h] at hn

private theorem tau_six_mod_eight (m : ℕ) :
    generalizedTau 24 (24 * m + 6 + 1) ≡ 0 [ZMOD 8] := by
  let f := pentagonalSeries ℤ
  let t := positiveUnilateralSeries (fun k => k ^ 2) (fun k => (-1 : ℤ) ^ k)
  let red := map (Int.castRingHom (ZMod 8))
  let F := red f
  let T := red t
  have h8 : (8 : (ZMod 8)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 8))
      (by decide : (8 : ZMod 8) = 0)
  have hfour (A : (ZMod 8)⟦X⟧) : (1 + 2 * A) ^ 4 = 1 := by
    calc
      _ = 1 + 8 * (A + 3 * A ^ 2 + 4 * A ^ 3 + 2 * A ^ 4) := by ring
      _ = _ := by rw [h8]; simp
  have hsix : (1 + 2 * T) ^ 6 = 1 + 4 * T + 4 * T ^ 2 := by
    rw [show 6 = 4 + 2 by rfl, pow_add, hfour, one_mul]
    ring
  have htwelve : (1 + 2 * T) ^ 12 = 1 := by
    rw [show 12 = 4 * 3 by rfl, pow_mul, hfour, one_pow]
  have hf : f ^ 2 = expand 2 two_ne_zero f * (1 + 2 * t) := by
    have h := qEulerProduct_square_theta_identity
    rw [h.2] at h
    simpa only [f, t, qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero] using h.1
  have hF : F ^ 2 = expand 2 two_ne_zero F * (1 + 2 * T) := by
    simpa only [red, F, T, map_pow, map_mul, map_add, map_one, map_ofNat, map_expand]
      using congrArg red hf
  have h24 : F ^ 24 = expand 2 two_ne_zero (F ^ 12) := by
    rw [show 24 = 2 * 12 by rfl, pow_mul, hF, mul_pow, htwelve, mul_one, map_pow]
  have h12 : F ^ 12 = expand 2 two_ne_zero (F ^ 6) * (1 + 4 * T + 4 * T ^ 2) := by
    rw [show 12 = 2 * 6 by rfl, pow_mul, hF, mul_pow, hsix, map_pow]
  have hF6 : 4 * expand 4 (by decide) (F ^ 6) =
      4 * expand 8 (by decide) (F ^ 3) := by
    have h := four_mul_map_sq (expand 4 (by decide) (f ^ 3))
    simpa only [red, F, map_pow, map_expand, ← pow_mul, ← expand_mul] using h
  have hT2 : 4 * T ^ 2 = 4 * expand 2 two_ne_zero T := by
    simpa only [map_pow, map_expand, red, T] using four_mul_map_sq t
  have hseries : F ^ 24 = expand 4 (by decide) (F ^ 6) +
      4 * (expand 8 (by decide) (F ^ 3) * expand 2 two_ne_zero T) +
      4 * expand 4 (by decide) (F ^ 6 * T) := by
    rw [h24, h12]
    conv_lhs => simp only [map_mul, map_add, map_one, map_ofNat, ← expand_mul]
    calc
      _ = expand 4 (by decide) (F ^ 6) +
          (4 * expand 4 (by decide) (F ^ 6)) * expand 2 two_ne_zero T +
          expand 4 (by decide) (F ^ 6) * expand 2 two_ne_zero (4 * T ^ 2) := by
        simp only [map_mul, map_ofNat]
        ring
      _ = _ := by
        rw [hF6, hT2]
        simp only [map_mul, map_ofNat, ← expand_mul]
        ring
  have hterm : coeff (24 * m + 6) (expand 8 (by decide) (F ^ 3) *
      expand 2 two_ne_zero T) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have hij := Finset.mem_antidiagonal.mp hij
    by_cases hi : 8 ∣ i
    · by_cases hj : 2 ∣ j
      · obtain ⟨a, rfl⟩ := hi
        obtain ⟨b, rfl⟩ := hj
        simp only [coeff_expand_mul]
        have hb : b % 4 = 3 := by omega
        have ht : coeff b T = 0 := by
          simp only [T, red, coeff_map, t, theta_coeff_three_mod_four b hb, map_zero]
        rw [ht, mul_zero]
      · rw [coeff_expand_of_not_dvd _ _ _ hj, mul_zero]
    · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast, coeff_succ_X_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  change (Int.castRingHom (ZMod 8)) _ = 0
  rw [← coeff_map, map_pow]
  change coeff (24 * m + 6) (F ^ 24) = 0
  rw [hseries, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, hterm,
    coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 4 ∣ 24 * m + 6),
    coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 4 ∣ 24 * m + 6)]
  simp

@[expose] public section

/-- **Ramanujan's tau function modulo divisors of $24$.** Let $\tau(n) = \tau_{24}(n)$ be
Ramanujan's tau function, the generalized tau function with $k = 24$. For every integer
$m \ge 0$: $\tau(24m + r + 1) \equiv 0 \pmod{24}$ for $r \in \{1, 5, 7, 11, 13, 17, 19, 23\}$;
$\tau(24m + r + 1) \equiv 0 \pmod 6$ for $r \in \{4, 20\}$;
$\tau(24m + r + 1) \equiv 0 \pmod 8$ for $r \in \{3, 6, 9, 15\}$;
$\tau(24m + r + 1) \equiv 0 \pmod 3$ for $r \in \{8, 16\}$; and
$\tau(24m + 13) \equiv 0 \pmod 2$.

The paper prints the moduli of the second, fourth and fifth congruences as $12$, $6$ and $4$,
which is false (for instance $\tau(5) = 4830$ is not divisible by $12$); the moduli used for
these three are $24/\gcd(r, 24)$, which the paper's Proposition 2.4 at $k = 24$ gives. The first
and third congruences are as printed.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Proposition 4 (`integers-2024-A39-prop-4`). -/
public theorem ramanujanTau_modEq_divisors_twentyfour (m : ℕ) :
    (∀ r ∈ ({1, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
        generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 24]) ∧
      (∀ r ∈ ({4, 20} : Finset ℕ), generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 6]) ∧
      (∀ r ∈ ({3, 9, 6, 15} : Finset ℕ), generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 8]) ∧
      (∀ r ∈ ({8, 16} : Finset ℕ), generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 3]) ∧
      generalizedTau 24 (24 * m + 13) ≡ 0 [ZMOD 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    have h (s : ℕ) (hs : Nat.gcd s 24 = 1) :
        generalizedTau 24 (24 * m + s + 1) ≡ 0 [ZMOD 24] := by
      simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 1
        (by decide) (by decide) s hs
    apply h
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 4
        (by decide) (by decide) 1 (by decide)
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 4
        (by decide) (by decide) 5 (by decide)
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 3
        (by decide) (by decide) 1 (by decide)
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 3
        (by decide) (by decide) 3 (by decide)
    · exact tau_six_mod_eight m
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 3
        (by decide) (by decide) 5 (by decide)
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 8
        (by decide) (by decide) 1 (by decide)
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 8
        (by decide) (by decide) 2 (by decide)
  · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 12
      (by decide) (by decide) 1 (by decide)

end

end MetaMathlibExt
