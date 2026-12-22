/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ConsecutiveQuadraticPairs
import Mathlib.Tactic

/-!
# Signed outputs of modular square-root extraction by quadratic extension
-/

namespace CipollaTrace
open Finset
private abbrev F (p : ℕ) :=
  ZMod p

private noncomputable def chi {p : ℕ} [Fact p.Prime] (x : F p) : ℤ :=
  quadraticChar (F p) x

private lemma two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : F p) ≠ 0 := by
  have h : 2 < p := lt_of_le_of_ne (Fact.out : Nat.Prime p).two_le hp.symm
  exact_mod_cast
    (show ((2 : ℕ) : ZMod p) ≠ 0 from fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide) h) ((ZMod.natCast_eq_zero_iff ..).mp e))

private lemma euler {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : F p) :
    (chi a : F p) = a ^ (p / 2) := by
  simpa [chi] using
    quadraticChar_eq_pow_of_char_ne_two' ((ZMod.ringChar_zmod_n p).substr hp) a

private lemma nonsing {p : ℕ} [Fact p.Prime] {a s : F p}
    (hd : chi (a ^ 2 - 4 * s ^ 2) = -1) : a + 2 * s ≠ 0 := by
  intro e; have h : a = -2 * s := by linear_combination e
  rw [h, show (-2 * s) ^ 2 - 4 * s ^ 2 = 0 by ring] at hd; norm_num [chi] at hd

private lemma power {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {s a : F p}
    (hd : chi (a ^ 2 - 4 * s ^ 2) = -1) {K : Type*} [Field K] [CharP K p] (f : F p →+* K)
    (z : K) (hz : z ^ 2 - f a * z + (f s) ^ 2 = 0) :
    z ^ ((p + 1) / 2) = f (s * (chi (a + 2 * s) : F p)) := by
  have od : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp; obtain ⟨k, hk⟩ := od
  have e : p = 2 * (p / 2) + 1 := by omega
  have fr (x : F p) : (f x) ^ p = f x := by rw [← map_pow, ZMod.pow_card]
  have ht : (2 : K) ≠ 0 := by simpa only [map_ofNat] using ((map_ne_zero f).mpr (two hp))
  have δ : (2 * z - f a) ^ 2 = f (a ^ 2 - 4 * s ^ 2) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]; linear_combination 4 * hz
  have flip : (2 * z - f a) ^ p = -(2 * z - f a) := by
    calc
      _ = ((2 * z - f a) ^ 2) ^ (p / 2) * (2 * z - f a) := by
        rw [← pow_mul, ← pow_succ, e.symm]
      _ = _ := by rw [δ, ← map_pow, ← euler hp, hd]; simp
  have frob : z ^ p = f a - z := by
    have t2 : (2 : K) ^ p = 2 := by simpa only [map_ofNat] using fr 2
    rw [sub_pow_char, mul_pow, t2, fr] at flip
    apply mul_left_cancel₀ ht; linear_combination flip
  let t := a + 2 * s; have tn : f t ≠ 0 := (map_ne_zero f).mpr (nonsing hd)
  have sq : (z + f s) ^ 2 = f t * z := by
    dsimp [t]
    simp only [map_add, map_mul, map_ofNat]; linear_combination hz
  have norm : (z + f s) ^ (p + 1) = f t * f s := by
    rw [pow_succ, add_pow_char, frob, fr]
    dsimp [t]; simp only [map_add, map_mul, map_ofNat]; linear_combination -hz
  have mid : z ^ ((p + 1) / 2) * (f t) ^ ((p + 1) / 2) = f t * f s := by
    rw [← mul_pow, mul_comm z, ← sq, ← pow_mul, show 2 * ((p + 1) / 2) = p + 1 by omega,
      norm]
  have inv : (f t) ^ (p / 2) * (f t) ^ (p / 2) = 1 := by
    apply mul_right_cancel₀ tn
    rw [one_mul, ← pow_add, ← pow_succ, show p / 2 + p / 2 + 1 = p by omega, fr]
  have half : (p + 1) / 2 = p / 2 + 1 := by omega
  change z ^ ((p + 1) / 2) = f (s * (chi t : F p)); rw [map_mul, euler hp, map_pow]
  apply mul_right_cancel₀ (pow_ne_zero ((p + 1) / 2) tn); rw [mid, half, pow_succ]
  linear_combination -f t * f s * inv

private def shift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (s : F p) (hs : s ≠ 0) : F p ≃ F p
    where
  toFun x := 4 * s * x + 2 * s
  invFun a := (a - 2 * s) / (4 * s)
  left_inv
    x := by
    have four : (4 : F p) ≠ 0 := by
      simpa only [show (4 : F p) = 2 * 2 by norm_num] using mul_ne_zero (two hp) (two hp)
    field_simp [four, hs]; ring
  right_inv
    x := by
    have four : (4 : F p) ≠ 0 := by
      simpa only [show (4 : F p) = 2 * 2 by norm_num] using mul_ne_zero (two hp) (two hp)
    field_simp [four, hs]; ring

private lemma character {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (s : F p) (hs : s ≠ 0)
    (x : F p) :
    let a := shift hp s hs x
    chi (a ^ 2 - 4 * s ^ 2) = chi x * chi (x + 1) ∧
      chi (a + 2 * s) = chi s * chi (x + 1) := by
  intro a; have h : (2 : F p) ≠ 0 := two hp
  have f : (4 : F p) ≠ 0 := by
    simpa only [show (4 : F p) = 2 * 2 by norm_num] using mul_ne_zero h h
  have d : a ^ 2 - 4 * s ^ 2 = (4 * s) ^ 2 * (x * (x + 1)) := by
    change (4 * s * x + 2 * s) ^ 2 - 4 * s ^ 2 = _; ring
  have t : a + 2 * s = 2 ^ 2 * (s * (x + 1)) := by
    change (4 * s * x + 2 * s) + 2 * s = _
    ring
  simp only [d, t, chi, map_mul, quadraticChar_sq_one' (mul_ne_zero f hs),
    quadraticChar_sq_one' h, one_mul, and_self]

private lemma signs {p : ℕ} [Fact p.Prime] (x : F p) :
    chi x = 0 ∨ chi x = 1 ∨ chi x = -1 := by
  by_cases h : x = 0
  · simp [chi, h]
  · exact Or.inr (quadraticChar_dichotomy h)

private lemma count {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (s : F p) (hs : s ≠ 0) (u : ℤ)
    (hu : u = 1 ∨ u = -1) :
    let N :=
      Nat.card { a : F p // chi (a ^ 2 - 4 * s ^ 2) = -1 ∧ chi (a + 2 * s) = u * chi s }
    4 * (N : ℤ) = p - 1 + u * (chi (-1 : F p) - 1) := by
  intro N; let φ := shift hp s hs
  have eq (x : F p) :
    chi x = -u ∧ chi (x + 1) = u ↔
      chi ((φ x) ^ 2 - 4 * s ^ 2) = -1 ∧ chi (φ x + 2 * s) = u * chi s := by
    rw [(character hp s hs x).1, (character hp s hs x).2]
    rcases quadraticChar_dichotomy hs with g | g <;> change chi s = _ at g <;> rw [g] <;>
            rcases hu with rfl | rfl <;>
          rcases signs x with h | h | h <;>
        rcases signs (x + 1) with j | j | j <;>
      norm_num [h, j]
  let E :=
    φ.subtypeEquiv (p := fun x => chi x = -u ∧ chi (x + 1) = u) (q := fun a =>
      chi (a ^ 2 - 4 * s ^ 2) = -1 ∧ chi (a + 2 * s) = u * chi s) eq
  have n : ((univ.filter fun x : F p => chi x = -u ∧ chi (x + 1) = u).card) = N := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact Nat.card_congr E
  have h :=
    ZMod.card_consecutive_quadratic_signs p hp (-u) u
      (by rcases hu with rfl | rfl <;> norm_num) hu
  change
    4 * ((univ.filter fun x : F p => chi x = -u ∧ chi (x + 1) = u).card : ℤ) = _ at h
  rw [n] at h; rcases hu with rfl | rfl <;> dsimp [chi] at * <;> linarith

private lemma byMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (s : F p) (hs : s ≠ 0) (u : ℤ)
    (hu : u = 1 ∨ u = -1) :
    Nat.card { a : F p // chi (a ^ 2 - 4 * s ^ 2) = -1 ∧ chi (a + 2 * s) = u * chi s } =
      (if p % 4 = 1 then (p - 1) / 4 else if u = 1 then (p - 3) / 4 else (p + 1) / 4) := by
  have h := count hp s hs u hu; have h0 : (-1 : F p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have q : chi (-1 : F p) = 1 ↔ p % 4 ≠ 3 := by
    rw [chi, quadraticChar_one_iff_isSquare h0, FiniteField.isSquare_neg_one_iff,
      ZMod.card]
  have po : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp; obtain ⟨k, hk⟩ := po
  let N :=
    Nat.card { a : F p // chi (a ^ 2 - 4 * s ^ 2) = -1 ∧ chi (a + 2 * s) = u * chi s }
  change 4 * (N : ℤ) = p - 1 + u * (chi (-1 : F p) - 1) at h; change N = _
  have bound : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  generalize hv : chi (-1 : F p) = v at q h
  have vv : v = 1 ∨ v = -1 := by rw [← hv]; exact quadraticChar_dichotomy h0
  clear_value N
  rcases hu with rfl | rfl <;> rcases vv with rfl | rfl <;> norm_num at h q ⊢ <;>
      split_ifs <;>
    omega

private def first : Finset (ZMod 37) :=
  { 1, 8, 9, 12, 14, 15, 17, 26, 30 }

private def second : Finset (ZMod 37) :=
  { 7, 11, 20, 22, 23, 25, 28, 29, 36 }

private lemma exampleFibers :
    ∀ a : ZMod 37,
      (((a ^ 2 - 4 * 34) ^ 18 = -1 ∧ 16 * (a + 2 * 16) ^ 18 = 16) ↔ a ∈ first) ∧
        (((a ^ 2 - 4 * 34) ^ 18 = -1 ∧ 16 * (a + 2 * 16) ^ 18 = 21) ↔ a ∈ second) :=
  by decide +kernel

/-- **The two signed outputs of Cipolla’s algorithm.**
Fix a nonzero square root $s$ in an odd prime field, and use monic
quadratics with trace $a$ and constant term $s^2$. A trace is admissible
when its discriminant is a nonsquare. For either root in any extension
field the algorithm returns $s$ times the quadratic character of $a+2s$.
Write $e=s\chi(s)$. For primes congruent to one modulo four, each of
$e,-e$ occurs for $(p-1)/4$ traces. For primes congruent to three, the
counts are $(p-3)/4$ for $e$ and $(p+1)/4$ for $-e$. The two explicit
nine-element sets give all the traces returning 16 and 21 respectively
for the radicand 34 modulo 37.

Source: Joe Buhler and Stan Wagon, [Basic algorithms in number theory](https://library.slmath.org/books/Book44/files/02buhler.pdf#page=34),
§5.1, Example 2, pp. 58–59. The chapter computes one trace; the signed
fiber counts and the complete sets at 37 are derived here. -/
public theorem signed_output_fibers_of_cipolla_trace_parameters :
    (∀ (p : ℕ) [Fact p.Prime],
        p ≠ 2 →
          ∀ s : ZMod p,
            s ≠ 0 →
              let χ := quadraticChar (ZMod p)
              (∀ a : ZMod p,
                  χ (a ^ 2 - 4 * s ^ 2) = -1 →
                    ∀ {K : Type*} [Field K] [CharP K p] (f : ZMod p →+* K) (z : K),
                      z ^ 2 - f a * z + (f s) ^ 2 = 0 →
                        z ^ ((p + 1) / 2) = f (s * (χ (a + 2 * s) : ZMod p))) ∧
                ∀ u : ℤ,
                  u = 1 ∨ u = -1 →
                    Nat.card
                        { a : ZMod p //
                          χ (a ^ 2 - 4 * s ^ 2) = -1 ∧ χ (a + 2 * s) = u * χ s } =
                      (if p % 4 = 1 then (p - 1) / 4
                      else if u = 1 then (p - 3) / 4 else (p + 1) / 4)) ∧
      ∀ a : ZMod 37,
        (((a ^ 2 - 4 * 34) ^ 18 = -1 ∧ 16 * (a + 2 * 16) ^ 18 = 16) ↔
            a ∈ ({ 1, 8, 9, 12, 14, 15, 17, 26, 30 } : Finset (ZMod 37))) ∧
          (((a ^ 2 - 4 * 34) ^ 18 = -1 ∧ 16 * (a + 2 * 16) ^ 18 = 21) ↔
            a ∈ ({ 7, 11, 20, 22, 23, 25, 28, 29, 36 } : Finset (ZMod 37))) := by
  refine ⟨?_, exampleFibers⟩; intro p inst hp s hs χ
  exact ⟨fun _ hd _ _ _ f z hz => power hp hd f z hz, fun u hu => byMod hp s hs u hu⟩


end CipollaTrace
