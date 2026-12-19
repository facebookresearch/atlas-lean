/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib

/-! # Local orders in the quadratic Lucas test at exponent twenty-three -/

namespace MetaMathlibExt

private abbrev A (n : ℕ) :=
  QuadraticAlgebra (ZMod n) 3 0

private def t (n : ℕ) : A n :=
  ⟨2, 1⟩

private def s (n : ℕ) : A n :=
  ⟨2, -1⟩

private theorem bin {M : Type*} [Monoid M] (x : M) (n : ℕ) : x ^ n = npowBinRec n x := by
  induction n with
  | zero => rw [pow_zero, npowBinRec_zero]
  | succ k ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem invs (n : ℕ) : t n * s n = 1 := by
  apply QuadraticAlgebra.ext
  · change (2 * 2 + 3 * 1 * (-1) : ZMod n) = 1; ring
  · change (2 * (-1) + 1 * 2 + 0 * 1 * (-1) : ZMod n) = 0; ring

private def seq (n : ℕ) : ℕ → A n
  | 0 => 4
  | k + 1 => (seq n k) ^ 2 - 2

private theorem traces (n j : ℕ) : seq n j = t n ^ (2 ^ j) + s n ^ (2 ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero, pow_one, seq]; apply QuadraticAlgebra.ext
    · change (4 : ZMod n) = 2 + 2; ring
    · change (0 : ZMod n) = 1 + -1; ring
  | succ k
    ih =>
    have e : t n ^ (2 ^ k) * s n ^ (2 ^ k) = 1 := by rw [← mul_pow, invs, one_pow]
    rw [seq, ih, pow_succ 2 k, pow_mul, pow_mul]; linear_combination 2 * e

private def mapA {m n : ℕ} (f : ZMod m →+* ZMod n) : A m →* A n
    where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact f.map_one
    · exact f.map_zero
  map_mul' := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.mk_mul_mk, map_ofNat]

private def crt :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 47 178481)

private def localMap : A 8388607 →* A 47 × A 178481 :=
  (mapA ((RingHom.fst _ _).comp crt.toRingHom)).prod
    (mapA ((RingHom.snd _ _).comp crt.toRingHom))

private theorem inj : Function.Injective localMap := by
  intro x y eq; apply QuadraticAlgebra.ext
  · apply crt.injective; apply Prod.ext
    · exact congrArg (fun z : A 47 × A 178481 ↦ z.1.re) eq
    · exact congrArg (fun z : A 47 × A 178481 ↦ z.2.re) eq
  · apply crt.injective; apply Prod.ext
    · exact congrArg (fun z : A 47 × A 178481 ↦ z.1.im) eq
    · exact congrArg (fun z : A 47 × A 178481 ↦ z.2.im) eq

private theorem localT : localMap (t 8388607) = (t 47, t 178481) := by
  apply Prod.ext <;> apply QuadraticAlgebra.ext <;> simp [localMap, mapA, t, map_ofNat]

private theorem ord47 : orderOf (t 47) = 23 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [bin]; decide +kernel
  · intro q hq hd;
    have h := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp hd
    subst q; rw [bin]; decide +kernel

private theorem ord178 : orderOf (t 178481) = 178482 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [bin]; decide +kernel
  · intro q hq hd; change q ∣ 2 * 3 * 151 * 197 at hd
    simp only [hq.dvd_mul, (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)),
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 197))] at hd
    rcases hd with ((rfl | rfl) | rfl) | rfl <;> rw [bin] <;> decide +kernel

/-- **The two local orders in the Lucas–Lehmer test modulo the twenty-third Mersenne number**

Let $N=2^{23}-1=47\cdot178481$. For each modulus $m$ among $47$, $178481$ and $N$, in
$(\mathbb Z/m)[s]/(s^2-3)$ put $t=2+s$; its inverse is $2-s$. The orders of $t$ at the two prime
factors are $23$ and $178482=2\cdot3\cdot151\cdot197$. The Chinese remainder map gives order
$4105086$ modulo $N$. Three is a square at the first prime but not the second. For $k=2^{22}$ the
values of $t^k$ are $2+s$, $87800+142613s$ and $3121977+4604638s$, respectively. The trace sequence
$S_0=4$, $S_{j+1}=S_j^2-2$ equals $t^{2^j}+t^{-2^j}$. Thus $S_{21}$ has residues $10,39541,6107895$,
not zero modulo $N$.

Source: Carl Pomerance, [Primality testing: variations on a theme of Lucas](https://math.dartmouth.edu/~carlp/lucasprime3.pdf#page=6),
§7, manuscript pp. 6–7. The local orders and residues specialize the quadratic test. -/
public theorem two_local_lucas_orders_at_mersenne_twenty_three :
    let t (n : ℕ) : QuadraticAlgebra (ZMod n) 3 0 := ⟨2, 1⟩
    let u (n : ℕ) : QuadraticAlgebra (ZMod n) 3 0 := ⟨2, -1⟩
    let S (n : ℕ) (j : ℕ) := (fun z : QuadraticAlgebra (ZMod n) 3 0 ↦ z ^ 2 - 2)^[j] 4
    2 ^ 23 - 1 = 47 * 178481 ∧
      Nat.Prime 47 ∧
        Nat.Prime 178481 ∧
          IsSquare (3 : ZMod 47) ∧
            ¬IsSquare (3 : ZMod 178481) ∧
              (∀ n, t n * u n = 1 ∧ (t n) ^ 2 - 4 * t n + 1 = 0) ∧
                (∀ n j, S n j = (t n) ^ (2 ^ j) + (u n) ^ (2 ^ j)) ∧
                  orderOf (t 47) = 23 ∧
                    orderOf (t 178481) = 178482 ∧
                      orderOf (t 8388607) = 4105086 ∧
                        (t 47) ^ (2 ^ 22) = ⟨2, 1⟩ ∧
                          (t 178481) ^ (2 ^ 22) = ⟨87800, 142613⟩ ∧
                            (t 8388607) ^ (2 ^ 22) = ⟨3121977, 4604638⟩ ∧
                              S 47 21 = 10 ∧ S 178481 21 = 39541 ∧ S 8388607 21 = 6107895 := by
  intro t' u' S
  have link (n j : ℕ) : S n j = seq n j := by
    induction j with
    | zero => rfl
    | succ k ih =>
      change (fun z : A n ↦ z ^ 2 - 2)^[k + 1] 4 = _
      rw [Function.iterate_succ_apply']; exact congrArg (fun z : A n ↦ z ^ 2 - 2) ih
  have nonsq : ¬IsSquare (3 : ZMod 178481) := by
    let primeLocalLucas : Fact (Nat.Prime 178481) := ⟨by norm_num⟩
    intro ⟨a, h⟩;
    have na : a ≠ 0 := by
      intro e; rw [e, zero_mul] at h
      exact (by decide : (3 : ZMod 178481) ≠ 0) h
    have hp := ZMod.pow_card_sub_one_eq_one na
    have eq : (3 : ZMod 178481) ^ 89240 = 1 := by rw [h, ← pow_two, ← pow_mul]; exact hp
    rw [bin] at eq; exact (by decide +kernel : npowBinRec 89240 (3 : ZMod 178481) ≠ 1) eq
  refine
    ⟨by decide, by decide, by norm_num, by exact ⟨12, by decide⟩, nonsq, ?_, ?_, ord47,
      ord178, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; refine ⟨invs n, ?_⟩; change (t n) ^ 2 - 4 * t n + 1 = 0
    have e : s n = 4 - t n := by
      apply QuadraticAlgebra.ext
      · change (2 : ZMod n) = 4 - 2; ring
      · change (-1 : ZMod n) = 0 - 1; ring
    have h := invs n; rw [e] at h; linear_combination -h
  · intro n j; exact (link n j).trans (traces n j)
  · change orderOf (t 8388607) = _;
    rw [← orderOf_injective localMap inj, localT, Prod.orderOf_mk, ord47, ord178]; decide
  · rw [bin]; decide +kernel
  · rw [bin]; decide +kernel
  · rw [bin]; decide +kernel
  · rw [link]; decide +kernel
  · rw [link]; decide +kernel
  · rw [link]; decide +kernel

end MetaMathlibExt
