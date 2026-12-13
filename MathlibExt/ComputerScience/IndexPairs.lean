/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Notation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# An injection of index pairs with cost `O(i j ^ 2)`

This module provides an injection of positive index pairs into positive indices whose
growth is `O(i j ^ 2)`, together with its probe-serialization corollary.

## Main results

* `PNat.exists_injective_pairing_le_mul_sq`: there are `φ : ℕ+ × ℕ+ → ℕ+` and `C : ℕ`
  with `0 < C`, `φ` injective, `(φ (i, j) : ℕ) ≤ C * (i : ℕ) * (j : ℕ) ^ 2` for all `i j`,
  and every family `h : ℕ+ → ℕ+ → X → Y` factoring through `φ` via some `s : ℕ+ → X → Y`.

The proof takes `C = 8` and sends `(i, j)` to
`i * 2 ^ (2 * k + 2) + j * 2 ^ (k + 1) + 2 ^ k` with `k = Nat.log 2 j`. This equals
`2 ^ k` times an odd number, so equal values have equal `k`, hence equal remainders and
equal `j`, and cancellation gives equal `i`. The estimate `≤ 8 * i * j ^ 2` combines
`2 ^ k ≤ j` with the remainder bound, and serialization uses `Function.invFun`.

## References

* Martín Farach-Colton, Andrew Krapivin and William Kuszmaul,
  *Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024,
  arXiv:2501.02305, Lemma 1.
-/

namespace PNat

/-- Auxiliary pairing value with an explicit length parameter `k`. -/
private def pairVal (i j k : ℕ) : ℕ := i * 2 ^ (2 * k + 2) + j * 2 ^ (k + 1) + 2 ^ k

/-- The pairing value is `2 ^ k` times its odd core. -/
private theorem pairVal_eq_pow_mul (i j k : ℕ) :
    pairVal i j k = 2 ^ k * (i * 2 ^ (k + 2) + j * 2 + 1) := by
  have e1 : (2 : ℕ) ^ (2 * k + 2) = 2 ^ k * 2 ^ (k + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := by rw [pow_add, pow_one]
  unfold pairVal
  rw [e1, e2]
  ring

/-- The core `i * 2 ^ (k + 2) + j * 2 + 1` is odd. -/
private theorem odd_core (i j k : ℕ) : Odd (i * 2 ^ (k + 2) + j * 2 + 1) := by
  have h2 : (2 : ℕ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by
    have h : (2 : ℕ) ^ (k + 2) = 2 ^ (1 + (k + 1)) := by
      congr 1
      omega
    rw [h, pow_add, pow_one]
  refine ⟨i * 2 ^ (k + 1) + j, ?_⟩
  rw [h2]
  ring

/-- The low part is below the modulus when `j < 2 ^ (k + 1)`. -/
private theorem rem_lt (j k : ℕ) (hj : j < 2 ^ (k + 1)) :
    j * 2 ^ (k + 1) + 2 ^ k < 2 ^ (2 * k + 2) := by
  have hpow : (2 : ℕ) ^ k < 2 ^ (k + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hM : (2 : ℕ) ^ (2 * k + 2) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hj1 : j + 1 ≤ 2 ^ (k + 1) := by omega
  calc j * 2 ^ (k + 1) + 2 ^ k
      < j * 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_lt_add_left hpow _
    _ = (j + 1) * 2 ^ (k + 1) := by ring
    _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hj1
    _ = 2 ^ (2 * k + 2) := hM.symm

/-- When `j < 2 ^ (k + 1)`, the pairing value modulo `2 ^ (2 * k + 2)` is its low part. -/
private theorem pairVal_mod (i j k : ℕ) (hj : j < 2 ^ (k + 1)) :
    (pairVal i j k) % (2 ^ (2 * k + 2)) = j * 2 ^ (k + 1) + 2 ^ k := by
  have hR : j * 2 ^ (k + 1) + 2 ^ k < 2 ^ (2 * k + 2) := rem_lt j k hj
  have hEq : pairVal i j k = (j * 2 ^ (k + 1) + 2 ^ k) + 2 ^ (2 * k + 2) * i := by
    unfold pairVal
    ring
  rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]

/-- `2 ^ a * u = 2 ^ (a + d) * v` with `u` odd forces `d = 0`. -/
private theorem pow_two_mul_odd_aux (a d u v : ℕ) (hu : Odd u)
    (h : 2 ^ a * u = 2 ^ (a + d) * v) : d = 0 := by
  by_contra hd
  have hpow : (2 : ℕ) ^ (a + d) = 2 ^ a * 2 ^ d := pow_add _ _ _
  rw [hpow] at h
  have h2 : (2 : ℕ) ^ a * u = (2 : ℕ) ^ a * (2 ^ d * v) := by rw [h]; ring
  have hne : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcan : u = 2 ^ d * v := mul_left_cancel₀ hne h2
  have h1d : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have h2d : (2 : ℕ) ∣ 2 ^ d := by
    have hdiv : (2 : ℕ) ^ 1 ∣ 2 ^ d := pow_dvd_pow 2 h1d
    simpa using hdiv
  have hdvd : (2 : ℕ) ∣ u := by rw [hcan]; exact dvd_mul_of_dvd_left h2d v
  obtain ⟨m, hm⟩ := hu
  omega

/-- Odd multiples of powers of two determine the exponent. -/
private theorem pow_two_mul_odd_inj (a b u v : ℕ) (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b := by
  rcases Nat.le_total a b with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd0 := pow_two_mul_odd_aux a d u v hu h
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd0 := pow_two_mul_odd_aux b d v u hv h.symm
    omega

/-- Equal pairing values with small second components have equal components. -/
private theorem pairVal_inj (i1 j1 k1 i2 j2 k2 : ℕ)
    (hl1 : j1 < 2 ^ (k1 + 1)) (hl2 : j2 < 2 ^ (k2 + 1))
    (h : pairVal i1 j1 k1 = pairVal i2 j2 k2) : i1 = i2 ∧ j1 = j2 := by
  have hF1 := pairVal_eq_pow_mul i1 j1 k1
  have hF2 := pairVal_eq_pow_mul i2 j2 k2
  have hO1 := odd_core i1 j1 k1
  have hO2 := odd_core i2 j2 k2
  have hEq := h
  rw [hF1, hF2] at hEq
  have hk : k1 = k2 := pow_two_mul_odd_inj k1 k2 _ _ hO1 hO2 hEq
  subst hk
  have hmod1 := pairVal_mod i1 j1 k1 hl1
  have hmod2 := pairVal_mod i2 j2 k1 hl2
  have hR : j1 * 2 ^ (k1 + 1) + 2 ^ k1 = j2 * 2 ^ (k1 + 1) + 2 ^ k1 := by
    rw [← hmod1, ← hmod2, h]
  have hiM : i1 * 2 ^ (2 * k1 + 2) = i2 * 2 ^ (2 * k1 + 2) := by
    have hpair := h
    unfold pairVal at hpair
    simp only [add_assoc] at hpair
    rw [hR] at hpair
    exact Nat.add_right_cancel_iff.mp hpair
  have hM0 : (2 : ℕ) ^ (2 * k1 + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hi : i1 = i2 := mul_right_cancel₀ hM0 hiM
  have hj12 : j1 * 2 ^ (k1 + 1) = j2 * 2 ^ (k1 + 1) :=
    Nat.add_right_cancel_iff.mp hR
  have hN0 : (2 : ℕ) ^ (k1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hj : j1 = j2 := mul_right_cancel₀ hN0 hj12
  exact ⟨hi, hj⟩

/-- The encoding on naturals, using `Nat.log 2 j` as the length parameter. -/
private def encNat (i j : ℕ) : ℕ := pairVal i j (Nat.log 2 j)

/-- `encNat` is injective in both components. -/
private theorem encNat_inj (i1 j1 i2 j2 : ℕ)
    (h : encNat i1 j1 = encNat i2 j2) : i1 = i2 ∧ j1 = j2 :=
  pairVal_inj i1 j1 (Nat.log 2 j1) i2 j2 (Nat.log 2 j2)
    (Nat.lt_pow_succ_log_self (by norm_num) j1)
    (Nat.lt_pow_succ_log_self (by norm_num) j2) h

/-- `encNat i j` is positive. -/
private theorem encNat_pos (i j : ℕ) : 0 < encNat i j := by
  have hpos : 0 < (2 : ℕ) ^ Nat.log 2 j := pow_pos (by norm_num) _
  unfold encNat pairVal
  omega

/-- `encNat i j ≤ 8 * i * j ^ 2` for nonzero `i` and `j`. -/
private theorem encNat_le (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) :
    encNat i j ≤ 8 * i * j ^ 2 := by
  have hb : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 hj
  have hl : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  have hipos : 0 < i := Nat.pos_of_ne_zero hi
  have hi1 : 1 ≤ i := by omega
  have hM_eq : (2 : ℕ) ^ (2 * Nat.log 2 j + 2)
      = 2 ^ 2 * ((2 : ℕ) ^ Nat.log 2 j) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have ht2 : ((2 : ℕ) ^ Nat.log 2 j) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hb 2
  have hM_le : (2 : ℕ) ^ (2 * Nat.log 2 j + 2) ≤ 4 * j ^ 2 := by
    rw [hM_eq]
    calc (2 : ℕ) ^ 2 * ((2 : ℕ) ^ Nat.log 2 j) ^ 2
        = 4 * ((2 : ℕ) ^ Nat.log 2 j) ^ 2 := by ring
      _ ≤ 4 * j ^ 2 := Nat.mul_le_mul_left 4 ht2
  have hR_lt : j * 2 ^ (Nat.log 2 j + 1) + 2 ^ Nat.log 2 j
      < 2 ^ (2 * Nat.log 2 j + 2) :=
    rem_lt j _ hl
  have hR_le : j * 2 ^ (Nat.log 2 j + 1) + 2 ^ Nat.log 2 j ≤ 4 * j ^ 2 :=
    le_of_lt (lt_of_lt_of_le hR_lt hM_le)
  have h1 : i * 2 ^ (2 * Nat.log 2 j + 2) ≤ i * (4 * j ^ 2) :=
    Nat.mul_le_mul_left i hM_le
  have h2 : i * 2 ^ (2 * Nat.log 2 j + 2)
      + (j * 2 ^ (Nat.log 2 j + 1) + 2 ^ Nat.log 2 j)
      ≤ i * (4 * j ^ 2) + 4 * j ^ 2 :=
    Nat.add_le_add h1 hR_le
  have hii : i + 1 ≤ i + i := by omega
  have hfin : i * (4 * j ^ 2) + 4 * j ^ 2 ≤ 8 * i * j ^ 2 := by
    calc i * (4 * j ^ 2) + 4 * j ^ 2
        = 4 * j ^ 2 * (i + 1) := by ring
      _ ≤ 4 * j ^ 2 * (i + i) := Nat.mul_le_mul_left _ hii
      _ = 8 * i * j ^ 2 := by ring
  have henc : encNat i j = i * 2 ^ (2 * Nat.log 2 j + 2)
      + (j * 2 ^ (Nat.log 2 j + 1) + 2 ^ Nat.log 2 j) := by
    unfold encNat pairVal
    ring
  rw [henc]
  exact le_trans h2 hfin

/-- The pairing injection on positive naturals. -/
private def phi : ℕ+ × ℕ+ → ℕ+ := fun p => ⟨encNat p.1 p.2, encNat_pos p.1 p.2⟩

/-- `phi` is injective. -/
private theorem phi_injective : Function.Injective phi := by
  intro a b hab
  have h1 : ((phi a : ℕ+) : ℕ) = encNat a.1 a.2 := rfl
  have h2 : ((phi b : ℕ+) : ℕ) = encNat b.1 b.2 := rfl
  have hcoe : encNat (a.1 : ℕ) (a.2 : ℕ) = encNat (b.1 : ℕ) (b.2 : ℕ) := by
    rw [← h1, ← h2, hab]
  obtain ⟨hi, hj⟩ := encNat_inj _ _ _ _ hcoe
  have e1 : a.1 = b.1 := Subtype.ext hi
  have e2 : a.2 = b.2 := Subtype.ext hj
  exact Prod.ext e1 e2

/-- `phi` satisfies the `8 * i * j ^ 2` bound. -/
private theorem phi_bound (i j : ℕ+) :
    ((phi (i, j) : ℕ+) : ℕ) ≤ 8 * (i : ℕ) * (j : ℕ) ^ 2 :=
  encNat_le (i : ℕ) (j : ℕ) (i.2.ne') (j.2.ne')

/-- Every probe family factors through `phi`. -/
private theorem phi_serialize (X Y : Type*) (h : ℕ+ → ℕ+ → X → Y) :
    ∃ s : ℕ+ → X → Y, ∀ (i j : ℕ+) (x : X), s (phi (i, j)) x = h i j x := by
  refine ⟨fun k x => h (Function.invFun phi k).1 (Function.invFun phi k).2 x, ?_⟩
  intro i j x
  have hfix : phi (Function.invFun phi (phi (i, j))) = phi (i, j) :=
    Function.invFun_eq ⟨(i, j), rfl⟩
  have hinv : Function.invFun phi (phi (i, j)) = (i, j) := phi_injective hfix
  have e1 : (Function.invFun phi (phi (i, j))).1 = i := congrArg Prod.fst hinv
  have e2 : (Function.invFun phi (phi (i, j))).2 = j := congrArg Prod.snd hinv
  simp only [e1, e2]

/-- There is an injection of positive index pairs into positive indices with a uniform
bound `φ (i, j) ≤ C * i * j ^ 2`. The same injection serializes every family of probe
positions `h i j x` into a sequence whose entry at `φ (i, j)` is exactly `h i j x`.

Source: Martín Farach-Colton, Andrew Krapivin and William Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024,
arXiv:2501.02305, Lemma 1. -/
public theorem exists_injective_pairing_le_mul_sq :
    ∃ (φ : ℕ+ × ℕ+ → ℕ+) (C : ℕ),
      0 < C ∧ Function.Injective φ ∧
        (∀ i j : ℕ+, (φ (i, j) : ℕ) ≤ C * (i : ℕ) * (j : ℕ) ^ 2) ∧
        ∀ (X Y : Type*) (h : ℕ+ → ℕ+ → X → Y),
          ∃ s : ℕ+ → X → Y,
            ∀ (i j : ℕ+) (x : X), s (φ (i, j)) x = h i j x := by
  refine ⟨phi, 8, by norm_num, phi_injective, phi_bound, ?_⟩
  intro X Y h
  exact phi_serialize X Y h

end PNat
