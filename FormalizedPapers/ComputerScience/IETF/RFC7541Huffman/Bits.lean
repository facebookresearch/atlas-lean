/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Octets as bit strings, most significant bit first (RFC 7541 §5.2 reads codes MSB first).
-/
import FormalizedPapers.ComputerScience.IETF.RFC7541Huffman.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith

namespace Rfc7541.Huffman

/-- The eight bits of an octet, most significant first. -/
def octetBits (b : UInt8) : List Bool := bitsOf b.toNat 8

/-- The bits of an octet string. -/
def toBits (bs : List UInt8) : List Bool := bs.flatMap octetBits

/-- The value of a bit string read most significant bit first. -/
def bitsValue : List Bool → Nat → Nat
  | [], acc => acc
  | b :: bs, acc => bitsValue bs (2 * acc + cond b 1 0)

/-- Groups bits into octets, eight at a time; a final group of fewer than eight bits is
dropped (callers pass a multiple of eight). -/
def toOctets : List Bool → List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      (bitsValue [b0, b1, b2, b3, b4, b5, b6, b7] 0).toUInt8 :: toOctets rest
  | _ => []

theorem toBits_nil : toBits [] = [] := rfl

theorem toBits_cons (b : UInt8) (bs : List UInt8) : toBits (b :: bs) = octetBits b ++ toBits bs :=
  List.flatMap_cons

theorem toBits_append (xs ys : List UInt8) : toBits (xs ++ ys) = toBits xs ++ toBits ys :=
  List.flatMap_append

theorem length_octetBits (b : UInt8) : (octetBits b).length = 8 := length_bitsOf _ _

theorem length_toBits (bs : List UInt8) : (toBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [toBits_cons, length_octetBits, ih]; omega

/-- Kernel-checked over all 256 bit patterns. -/
theorem octetBits_toOctet : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    octetBits (bitsValue [b0, b1, b2, b3, b4, b5, b6, b7] 0).toUInt8 =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by decide +kernel

theorem toBits_toOctets : ∀ (bits : List Bool), bits.length % 8 = 0 →
    toBits (toOctets bits) = bits
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h => by
      simp only [toOctets, toBits_cons, octetBits_toOctet]
      simp only [List.length_cons] at h
      rw [toBits_toOctets rest (by omega)]
      rfl
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => by simp at h

theorem length_toOctets : ∀ (bits : List Bool), (toOctets bits).length = bits.length / 8
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => by
      simp only [toOctets, List.length_cons, length_toOctets rest]; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => by simp [toOctets]

/-! ### Bit strings of natural numbers -/

theorem bitsOf_congr {a b : Nat} : ∀ {n : Nat}, (∀ i, i < n → a.testBit i = b.testBit i) →
    bitsOf a n = bitsOf b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [bitsOf]
    rw [h n (by omega), bitsOf_congr fun i hi => h i (by omega)]

theorem bitsOf_eq_replicate {x : Nat} : ∀ {n : Nat} {v : Bool}, (∀ i, i < n → x.testBit i = v) →
    bitsOf x n = List.replicate n v
  | 0, _, _ => rfl
  | n + 1, v, h => by
    simp only [bitsOf, List.replicate_succ]
    rw [h n (by omega), bitsOf_eq_replicate fun i hi => h i (by omega)]

/-- The low `n + k` bits of `x` are the `n` bits of `a` above the `k` bits of `b`, when `x`
agrees with `b` below bit `k` and with `a` from bit `k` on. -/
theorem bitsOf_add_of_testBit {x a b k : Nat} (hlo : ∀ i, i < k → x.testBit i = b.testBit i) :
    ∀ {n : Nat}, (∀ i, i < n → x.testBit (k + i) = a.testBit i) →
      bitsOf x (n + k) = bitsOf a n ++ bitsOf b k
  | 0, _ => by
    show bitsOf x (0 + k) = [] ++ bitsOf b k
    rw [Nat.zero_add, List.nil_append]
    exact bitsOf_congr hlo
  | n + 1, hhi => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [bitsOf, List.cons_append]
    have h1 : x.testBit (n + k) = a.testBit n := by rw [Nat.add_comm]; exact hhi n (by omega)
    rw [h1, bitsOf_add_of_testBit hlo fun i hi => hhi i (by omega)]

/-- `bitsOf x (n + k)` splits at bit `k`. -/
theorem bitsOf_split (x n k : Nat) :
    bitsOf x (n + k) = bitsOf (x >>> k) n ++ bitsOf (x % 2 ^ k) k :=
  bitsOf_add_of_testBit (fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [hi])
    fun i _ => by rw [Nat.testBit_shiftRight]

theorem bitsOf_mod_two_pow (x : Nat) {n m : Nat} (h : n ≤ m) : bitsOf (x % 2 ^ m) n = bitsOf x n :=
  bitsOf_congr fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [show i < m by omega]

theorem bitsOf_split' (x n k : Nat) : bitsOf x (n + k) = bitsOf (x >>> k) n ++ bitsOf x k := by
  rw [bitsOf_split, bitsOf_mod_two_pow x (Nat.le_refl k)]

/-- Appending `k` bits below: `2 ^ k * a + b` with `b < 2 ^ k`. -/
theorem bitsOf_two_pow_mul_add {a b k : Nat} (n : Nat) (hb : b < 2 ^ k) :
    bitsOf (2 ^ k * a + b) (n + k) = bitsOf a n ++ bitsOf b k :=
  bitsOf_add_of_testBit (fun i hi => by rw [Nat.testBit_two_pow_mul_add a hb]; simp [hi])
    fun i _ => by
      rw [Nat.testBit_two_pow_mul_add a hb]
      simp only [show ¬ k + i < k by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem bitsOf_two_pow_sub_one (k : Nat) : bitsOf (2 ^ k - 1) k = List.replicate k true :=
  bitsOf_eq_replicate fun i hi => by rw [Quic.Arith.testBit_two_pow_sub_one]; simp [hi]

theorem octetBits_eq_bitsOf (b : UInt8) : octetBits b = bitsOf b.toNat 8 := rfl

theorem octetBits_toUInt8 (x : Nat) : octetBits x.toUInt8 = bitsOf x 8 := by
  rw [octetBits_eq_bitsOf, show x.toUInt8.toNat = x % 2 ^ 8 by simp [Nat.toUInt8]]
  exact bitsOf_mod_two_pow x (Nat.le_refl 8)

theorem toBits_take : ∀ (l : List UInt8) (k : Nat), toBits (l.take k) = (toBits l).take (8 * k)
  | [], _ => by simp [toBits_nil]
  | _ :: _, 0 => by simp [toBits_nil]
  | b :: l, k + 1 => by
    rw [List.take_succ_cons, toBits_cons, toBits_cons, toBits_take l k,
      show 8 * (k + 1) = (octetBits b).length + 8 * k by rw [length_octetBits]; omega,
      List.take_length_add_append]

/-- Kernel-checked over all 256 values. -/
theorem bitsValue_bitsOf : ∀ n, n < 256 → bitsValue (bitsOf n 8) 0 = n := by decide +kernel

theorem toOctets_octetBits_append (b : UInt8) (r : List Bool) :
    toOctets (octetBits b ++ r) = b :: toOctets r := by
  have h := bitsValue_bitsOf b.toNat b.toNat_lt
  simp only [octetBits, bitsOf] at h ⊢
  simp only [List.cons_append, List.nil_append, toOctets, h]
  rw [show b.toNat.toUInt8 = b by simp [Nat.toUInt8]]

theorem toOctets_toBits : ∀ (l : List UInt8), toOctets (toBits l) = l
  | [] => rfl
  | b :: l => by rw [toBits_cons, toOctets_octetBits_append, toOctets_toBits l]

theorem toBits_injective {l l' : List UInt8} (h : toBits l = toBits l') : l = l' := by
  rw [← toOctets_toBits l, h, toOctets_toBits]

end Rfc7541.Huffman
