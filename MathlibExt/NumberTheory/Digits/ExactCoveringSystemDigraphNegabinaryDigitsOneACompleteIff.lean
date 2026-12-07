/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Negabinary representations with digits one and an integer

Every integer has a nonempty finite representation in base `-2` with digits `1` and `a`
exactly when `a = 1 + 3 ^ m` or `a = 1 - 3 ^ m` for some natural number `m`.
The proof uses prime-divisor obstructions, the order of `4` modulo powers of `3`, and
finite binary digit intervals.

Statements from Dana Neidmann, [*Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of
Integers*](https://math.colgate.edu/~integers/aa107/aa107.pdf),
INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

private theorem representation_mod (p : ℕ) (a z : ℤ) (k : ℕ) (b : ℕ → ℤ)
    (hd : (p : ℤ) ∣ a - 1) (hb : ∀ j ≤ k, b j = 1 ∨ b j = a)
    (hz : z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) :
    3 * (z : ZMod p) - 1 = -(-2 : ZMod p) ^ (k + 1) := by
  have ha : (a : ZMod p) = 1 := by
    apply sub_eq_zero.mp
    rw [← Int.cast_one, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hs : (z : ZMod p) = ∑ j ∈ Finset.range (k + 1), (-2 : ZMod p) ^ j := by
    rw [hz]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rcases hb j (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with h | h
    · simp [h]
    · simp [h, ha]
  rw [hs]
  have hg := mul_neg_geom_sum (-2 : ZMod p) (k + 1)
  have hthree : (1 - (-2) : ZMod p) = 3 := by ring
  rw [hthree] at hg
  rw [hg]
  ring

private theorem complete_prime_divisors (a : ℤ)
    (h : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = a) ∧
      z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ (a - 1).natAbs) : p = 3 := by
  have hd' : (p : ℤ) ∣ a - 1 := Int.natCast_dvd.mpr hd
  let : Fact p.Prime := ⟨hp⟩
  by_contra hp3
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨k, b, hb, hz⟩ := h 0
    have he := representation_mod 2 a 0 k b hd' hb hz
    have hzero : (-2 : ZMod 2) = 0 :=
      neg_eq_zero.mpr ((ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl)
    rw [hzero, zero_pow (by omega : k + 1 ≠ 0)] at he
    norm_num at he
  · have hthree : (3 : ZMod p) ≠ 0 := by
      intro he
      have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp he
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3)
    obtain ⟨k, b, hb, hz⟩ := h ((3 : ZMod p)⁻¹).val
    have he := representation_mod p a ((3 : ZMod p)⁻¹).val k b hd' hb hz
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_inv_cancel₀ hthree, sub_self] at he
    have htwo : (-2 : ZMod p) ≠ 0 := by
      intro he
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (neg_eq_zero.mp he)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
    exact (pow_ne_zero _ htwo) (neg_eq_zero.mp he.symm)

private theorem complete_necessary (a : ℤ)
    (h : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = a) ∧
      z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) :
    ∃ m : ℕ, a = 1 + 3 ^ m ∨ a = 1 - 3 ^ m := by
  have ha : a ≠ 1 := by
    intro ha
    subst a
    have hp := complete_prime_divisors 1 h 2 Nat.prime_two (by simp)
    norm_num at hp
  have hn : (a - 1).natAbs ≠ 0 := by
    simpa using sub_ne_zero.mpr ha
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hn
    (fun hp hd ↦ complete_prime_divisors a h _ hp hd)
  refine ⟨(a - 1).natAbs.primeFactorsList.length, ?_⟩
  have he' : |a - 1| = (3 : ℤ) ^ (a - 1).natAbs.primeFactorsList.length := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ ↦ (n : ℤ)) he
  rcases le_total 0 (a - 1) with hs | hs
  · rw [abs_of_nonneg hs] at he'
    exact Or.inl (by omega)
  · rw [abs_of_nonpos hs] at he'
    exact Or.inr (by omega)

private theorem four_pow_residue (m : ℕ) (z : ℤ) :
    ∃ k : ℕ, (4 : ZMod (3 ^ (m + 1))) ^ k = 1 - 3 * z := by
  let q : ℕ := 3 ^ m
  let M : ℕ := 3 ^ (m + 1)
  have hq : 0 < q := pow_pos (by decide) _
  have hM : M = 3 * q := by simp [M, q, pow_succ, mul_comm]
  let : NeZero M := ⟨by omega⟩
  have hd : 3 ∣ M := by rw [hM]; exact dvd_mul_right _ _
  let π : ZMod M →+* ZMod 3 := ZMod.castHom hd (ZMod 3)
  have hv (x : ZMod M) (hx : π x = 1) : x.val % 3 = 1 := by
    have hx' : (x.val : ZMod 3) = 1 := by
      simpa only [π, ZMod.castHom_apply, ZMod.cast_eq_val] using hx
    have hh := congrArg ZMod.val hx'
    simpa only [ZMod.val_natCast, ZMod.val_one] using hh
  have hbound (x : ZMod M) : x.val / 3 < q := by
    have hh : x.val < 3 * q := lt_of_lt_of_eq (ZMod.val_lt x) hM
    omega
  let f : Fin q → Fin q := fun i ↦
    ⟨((4 : ZMod M) ^ (i : ℕ)).val / 3, hbound _⟩
  have hpower (k : ℕ) : π ((4 : ZMod M) ^ k) = 1 := by
    simp only [map_pow, map_ofNat]
    have hfour : (4 : ZMod 3) = 1 := by decide
    rw [hfour, one_pow]
  have horder : orderOf (4 : ZMod M) = q := by
    have ho := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1
      (by norm_num) m
    norm_num at ho
    exact ho
  have hinj : Function.Injective f := by
    intro i j hij
    have hvij : ((4 : ZMod M) ^ (i : ℕ)).val = ((4 : ZMod M) ^ (j : ℕ)).val := by
      have hi := hv _ (hpower i)
      have hj := hv _ (hpower j)
      have he := congrArg Fin.val hij
      dsimp [f] at he
      omega
    have hpij := ZMod.val_injective M hvij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := (4 : ZMod M))
      (by simp [horder]) (by simp [horder]) hpij
  let x : ZMod M := 1 - 3 * z
  have hx : π x = 1 := by
    dsimp [x]
    simp only [map_sub, map_one, map_mul, map_ofNat]
    have hzero : (3 : ZMod 3) = 0 := by decide
    rw [hzero, zero_mul, sub_zero]
  obtain ⟨i, hi⟩ := (Finite.surjective_of_injective hinj) ⟨x.val / 3, hbound x⟩
  refine ⟨i, ?_⟩
  have hvix : ((4 : ZMod M) ^ (i : ℕ)).val = x.val := by
    have hi' := hv _ (hpower i)
    have hx' := hv x hx
    have he := congrArg Fin.val hi
    dsimp [f] at he
    omega
  exact ZMod.val_injective M hvix

private theorem bounded_bits (L : ℕ) (z : ℤ)
    (hz : -2 * (∑ j ∈ Finset.range L, (4 : ℤ) ^ j) ≤ z ∧
      z ≤ ∑ j ∈ Finset.range L, (4 : ℤ) ^ j) :
    ∃ b : ℕ → ℤ, (∀ j < 2 * L, b j = 0 ∨ b j = 1) ∧
      z = ∑ j ∈ Finset.range (2 * L), b j * (-2) ^ j := by
  induction L generalizing z with
  | zero =>
    have hz' : z = 0 := by simpa using le_antisymm hz.2 hz.1
    subst z
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | succ L ih =>
    let G : ℤ := ∑ j ∈ Finset.range L, (4 : ℤ) ^ j
    have hG : ∑ j ∈ Finset.range (L + 1), (4 : ℤ) ^ j = 4 * G + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ', pow_zero]
    rw [hG] at hz
    let r : ℤ := z % 4
    let c : ℤ := if r ≤ 1 then r else r - 2
    let d : ℤ := if r ≤ 1 then 0 else 1
    let w : ℤ := if r ≤ 1 then z / 4 else z / 4 + 1
    have hr : 0 ≤ r ∧ r < 4 := by
      exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hc : c = 0 ∨ c = 1 := by dsimp [c]; split <;> omega
    have hd : d = 0 ∨ d = 1 := by dsimp [d]; split <;> simp
    have he : z = 4 * w + (c - 2 * d) := by
      have hdiv := Int.emod_add_mul_ediv z 4
      dsimp [w, c, d, r]
      split <;> omega
    have hw : -2 * G ≤ w ∧ w ≤ G := by omega
    obtain ⟨b, hb, hwb⟩ := ih w hw
    let b' : ℕ → ℤ := fun n ↦ Nat.casesOn n c (fun n ↦ Nat.casesOn n d b)
    refine ⟨b', ?_, ?_⟩
    · rintro (_ | _ | j) hj
      · exact hc
      · exact hd
      · exact hb j (by omega)
    · have hs : ∑ j ∈ Finset.range (2 * (L + 1)), b' j * (-2) ^ j =
          4 * (∑ j ∈ Finset.range (2 * L), b j * (-2) ^ j) + c - 2 * d := by
        rw [show 2 * (L + 1) = (2 * L + 1) + 1 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ']
        dsimp [b']
        simp only [mul_one]
        rw [Finset.mul_sum]
        have hi : (∑ j ∈ Finset.range (2 * L),
            b j * (-2) ^ (j + 1 + 1)) =
            ∑ j ∈ Finset.range (2 * L), 4 * (b j * (-2) ^ j) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [pow_succ]
          ring
        rw [hi]
        ring
      rw [hs, ← hwb]
      omega

private theorem bounded_bits_scaled (L : ℕ) (z : ℤ)
    (hz : -2 * ((4 : ℤ) ^ L - 1) ≤ 3 * z ∧ 3 * z ≤ (4 : ℤ) ^ L - 1) :
    ∃ b : ℕ → ℤ, (∀ j < 2 * L, b j = 0 ∨ b j = 1) ∧
      z = ∑ j ∈ Finset.range (2 * L), b j * (-2) ^ j := by
  have hg := mul_geom_sum (4 : ℤ) L
  norm_num at hg
  apply bounded_bits L z
  constructor <;> nlinarith [hz.1, hz.2]

private theorem bounded_bits_odd (L : ℕ) (z : ℤ)
    (hz : -2 * (∑ j ∈ Finset.range L, (4 : ℤ) ^ j) ≤ z ∧
      z ≤ 4 * (∑ j ∈ Finset.range L, (4 : ℤ) ^ j) + 1) :
    ∃ b : ℕ → ℤ, (∀ j < 2 * L + 1, b j = 0 ∨ b j = 1) ∧
      z = ∑ j ∈ Finset.range (2 * L + 1), b j * (-2) ^ j := by
  let c : ℤ := z % 2
  let w : ℤ := -(z / 2)
  have hc : c = 0 ∨ c = 1 := by
    have h₀ := Int.emod_nonneg z (by decide : (2 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 2)
    dsimp [c]
    omega
  have he : z = -2 * w + c := by
    have hh := Int.emod_add_mul_ediv z 2
    dsimp [w, c]
    omega
  have hw : -2 * (∑ j ∈ Finset.range L, (4 : ℤ) ^ j) ≤ w ∧
      w ≤ ∑ j ∈ Finset.range L, (4 : ℤ) ^ j := by omega
  obtain ⟨b, hb, hwb⟩ := bounded_bits L w hw
  let b' : ℕ → ℤ := fun n ↦ Nat.casesOn n c b
  refine ⟨b', ?_, ?_⟩
  · rintro (_ | j) hj
    · exact hc
    · exact hb j (by omega)
  · rw [Finset.sum_range_succ']
    dsimp [b']
    simp only [mul_one]
    have hs : (∑ j ∈ Finset.range (2 * L), b j * (-2) ^ (j + 1)) =
        -2 * (∑ j ∈ Finset.range (2 * L), b j * (-2) ^ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [hs, ← hwb]
    exact he

private theorem digits_of_bits (d z : ℤ) (N : ℕ) (hN : 0 < N) (b : ℕ → ℤ)
    (hb : ∀ j < N, b j = 0 ∨ b j = 1)
    (hz : 3 * z = 1 - (-2 : ℤ) ^ N +
      3 * d * (∑ j ∈ Finset.range N, b j * (-2) ^ j)) :
    ∃ (k : ℕ) (c : ℕ → ℤ), (∀ j ≤ k, c j = 1 ∨ c j = 1 + d) ∧
      z = ∑ j ∈ Finset.range (k + 1), c j * (-2) ^ j := by
  refine ⟨N - 1, fun j ↦ 1 + d * b j, ?_, ?_⟩
  · intro j hj
    rcases hb j (by omega) with h | h <;> simp [h]
  · rw [Nat.sub_add_cancel hN]
    have hg := mul_neg_geom_sum (-2 : ℤ) N
    norm_num at hg
    have hs : (∑ j ∈ Finset.range N, (1 + d * b j) * (-2 : ℤ) ^ j) =
        (∑ j ∈ Finset.range N, (-2 : ℤ) ^ j) +
          d * (∑ j ∈ Finset.range N, b j * (-2) ^ j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    nlinarith

private theorem four_pow_large_residue (m : ℕ) (z : ℤ) (B : ℕ) :
    ∃ L : ℕ, 0 < L ∧ B < (4 : ℕ) ^ L ∧
      (4 : ZMod (3 ^ (m + 1))) ^ L = 1 - 3 * z := by
  obtain ⟨k, hk⟩ := four_pow_residue m z
  let q : ℕ := 3 ^ m
  have hq : 0 < q := pow_pos (by decide) _
  let L : ℕ := k + q * (B + 1)
  have hL : B < L := by
    have hh : B + 1 ≤ q * (B + 1) := le_mul_of_one_le_left (by omega) (by omega)
    dsimp [L]
    omega
  have horder : orderOf (4 : ZMod (3 ^ (m + 1))) = q := by
    have ho := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1
      (by norm_num) m
    norm_num at ho
    exact ho
  have hp : (4 : ZMod (3 ^ (m + 1))) ^ q = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one _
  refine ⟨L, by omega, hL.trans (Nat.lt_pow_self (by decide)), ?_⟩
  dsimp [L]
  rw [pow_add (4 : ZMod (3 ^ (m + 1))),
    pow_mul (4 : ZMod (3 ^ (m + 1))), hp, one_pow, mul_one]
  exact hk

private theorem positive_unit_digits (z : ℤ) (hz : 0 < z) :
    ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 2) ∧
      z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j := by
  let L : ℕ := z.natAbs + 1
  let G : ℤ := ∑ j ∈ Finset.range L, (4 : ℤ) ^ j
  have hg : 3 * G = (4 : ℤ) ^ L - 1 := by
    simpa only [G, show (4 : ℤ) - 1 = 3 by norm_num] using mul_geom_sum (4 : ℤ) L
  have ht : z < (4 : ℤ) ^ L := by
    have hh := Nat.lt_pow_self (n := L) (by decide : 1 < 4)
    have ha : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
    have hh' : (L : ℤ) < (4 : ℤ) ^ L := by exact_mod_cast hh
    have hL : (L : ℤ) = z + 1 := by simp [L, ha]
    omega
  obtain ⟨b, hb, he⟩ := bounded_bits_odd L (z - 2 * G - 1) (by constructor <;> omega)
  apply digits_of_bits 1 z (2 * L + 1) (by omega) b hb
  have hp : (-2 : ℤ) ^ (2 * L + 1) = -2 * (4 : ℤ) ^ L := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [hp, ← he]
  nlinarith

private theorem complete_for_offset (m : ℕ) (d : ℤ)
    (hd : d = (3 : ℤ) ^ m ∨ d = -(3 : ℤ) ^ m) (z : ℤ) :
    ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 1 + d) ∧
      z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j := by
  by_cases hunit : d = 1 ∧ 0 < z
  · obtain ⟨rfl, hz⟩ := hunit
    simpa using positive_unit_digits z hz
  · let q : ℕ := 3 ^ m
    have hq : 0 < q := pow_pos (by decide) _
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    obtain ⟨L, hL, hlarge, hres⟩ := four_pow_large_residue m z
      ((3 * z).natAbs + q + 3)
    let t : ℤ := 4 ^ L
    have ht : |3 * z| + q + 3 < t := by
      have hh : (((3 * z).natAbs + q + 3 : ℕ) : ℤ) < (4 : ℤ) ^ L := by
        exact_mod_cast hlarge
      simpa only [Nat.cast_add, Nat.cast_ofNat, Int.natCast_natAbs, t] using hh
    have ht1 : 1 < t := by have := abs_nonneg (3 * z); omega
    have hE : 0 < 3 * z - 1 + t := by
      have hh := neg_abs_le (3 * z)
      omega
    have hdiv : 3 * (q : ℤ) ∣ 3 * z - 1 + t := by
      have he : ((3 * z - 1 + t : ℤ) : ZMod (3 ^ (m + 1))) = 0 := by
        dsimp [t]
        push_cast
        rw [hres]
        ring
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
      simpa only [pow_succ', Nat.cast_mul, Nat.cast_ofNat, q] using hh
    have hdiv' : 3 * d ∣ 3 * z - 1 + t := by
      rcases hd with rfl | rfl
      · exact hdiv
      · have he : 3 * -(3 : ℤ) ^ m = -(3 * (q : ℤ)) := by
          simp [q]
        rw [he, Int.neg_dvd]
        exact hdiv
    obtain ⟨S, hS⟩ := hdiv'
    have hbound : -2 * (t - 1) ≤ 3 * S ∧ 3 * S ≤ t - 1 := by
      rcases hd with hd | hd
      · have hdpos : 0 < d := by rw [hd]; positivity
        have hSpos : 0 ≤ S := by nlinarith
        refine ⟨by nlinarith, ?_⟩
        by_cases hd1 : d = 1
        · have hz : z ≤ 0 := by omega
          rw [hd1] at hS
          nlinarith
        · have hd2 : 2 ≤ d := by omega
          have hmul := mul_nonneg (by omega : 0 ≤ d - 2) (by omega : 0 ≤ t - 1)
          have hupper : 3 * z - 1 + t ≤ d * (t - 1) := by
            have hh := le_abs_self (3 * z)
            nlinarith
          have hh : d * (3 * S) ≤ d * (t - 1) := by nlinarith [hS]
          exact (mul_le_mul_iff_right₀ hdpos).mp hh
      · have hdneg : d < 0 := by rw [hd]; have := pow_pos (by decide : (0 : ℤ) < 3) m; omega
        have hSneg : S ≤ 0 := by nlinarith
        refine ⟨?_, by nlinarith⟩
        have hdq : d = -(q : ℤ) := by simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hd
        have hmul := mul_nonneg (by omega : 0 ≤ (q : ℤ) - 1) (by omega : 0 ≤ t - 1)
        have hlower : 3 * z - 1 + t ≤ 2 * (q : ℤ) * (t - 1) := by
          have hh := le_abs_self (3 * z)
          nlinarith
        have hh : (q : ℤ) * (-2 * (t - 1)) ≤ (q : ℤ) * (3 * S) := by
          rw [hdq] at hS
          nlinarith
        exact (mul_le_mul_iff_right₀ hq').mp hh
    obtain ⟨b, hb, he⟩ := bounded_bits_scaled L S hbound
    apply digits_of_bits d z (2 * L) (by omega) b hb
    have hp : (-2 : ℤ) ^ (2 * L) = (4 : ℤ) ^ L := by rw [pow_mul]; norm_num
    rw [hp, ← he]
    dsimp [t] at hS
    nlinarith

/-- **Negabinary representations with digits $1$ and $a$.** Let $a \in \mathbb{Z}$. Every integer
$z$ can be written as $z = \sum_{j=0}^{k} b_j (-2)^j$ for some $k \in \mathbb{N}$ and digits
$b_0, \dots, b_k \in \{1, a\}$ if and only if $a = 1 + 3^m$ or $a = 1 - 3^m$ for some integer
$m \ge 0$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Corollary 1
(`integers-2026-A107-cor-1`). -/
public theorem negabinary_digits_one_a_complete_iff (a : ℤ) :
    (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = a) ∧
        z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) ↔
      ∃ m : ℕ, a = 1 + 3 ^ m ∨ a = 1 - 3 ^ m := by
  constructor
  · exact complete_necessary a
  · rintro ⟨m, ha | ha⟩ z
    · rw [ha]
      exact complete_for_offset m ((3 : ℤ) ^ m) (Or.inl rfl) z
    · rw [ha]
      simpa only [sub_eq_add_neg] using
        complete_for_offset m (-(3 : ℤ) ^ m) (Or.inr rfl) z

end MetaMathlibExt
