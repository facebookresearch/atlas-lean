/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octets and network byte order

Bytes are `UInt8` octets. Multi-octet fields are natural numbers read most significant
octet first (RFC 8489 §5).
-/

namespace Stun

/-- An octet string. -/
abbrev Bytes := List UInt8

/-- Big-endian value of an octet string. -/
def be (l : Bytes) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The two octets of a 16-bit field (the value modulo 2^16). -/
def enc16 (v : Nat) : Bytes := [UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- The four octets of a 32-bit field (the value modulo 2^32). -/
def enc32 (v : Nat) : Bytes :=
  [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536), UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- Octets that pad a value of `n` octets to a 32-bit boundary (§14). -/
def pad4 (n : Nat) : Nat := (4 - n % 4) % 4

/-- Octet-wise XOR. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

theorem toNat_lt (b : UInt8) : b.toNat < 256 := b.toNat_lt

theorem be_cons_acc (acc : Nat) (l : Bytes) :
    l.foldl (fun acc b => acc * 256 + b.toNat) acc =
      acc * 256 ^ l.length + l.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 256 + y.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
      Nat.mul_comm 256]

theorem be_cons (x : UInt8) (l : Bytes) : be (x :: l) = x.toNat * 256 ^ l.length + be l := by
  unfold be
  rw [List.foldl_cons, be_cons_acc]
  simp

theorem be_append (a b : Bytes) : be (a ++ b) = be a * 256 ^ b.length + be b := by
  unfold be
  rw [List.foldl_append, be_cons_acc]

theorem be_two (a b : UInt8) : be [a, b] = a.toNat * 256 + b.toNat := by
  simp [be]

theorem be_four (a b c d : UInt8) :
    be [a, b, c, d] = a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
  simp only [be, List.foldl_cons, List.foldl_nil]
  omega

theorem be_lt (l : Bytes) : be l < 256 ^ l.length := by
  induction l with
  | nil => simp [be]
  | cons x l ih =>
    rw [be_cons, List.length_cons, Nat.pow_succ]
    have hx := toNat_lt x
    have h1 : x.toNat * 256 ^ l.length + be l < (x.toNat + 1) * 256 ^ l.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (x.toNat + 1) * 256 ^ l.length ≤ 256 ^ l.length * 256 := by
      rw [Nat.mul_comm (256 ^ l.length)]; exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem be_enc16 (v : Nat) : be (enc16 v) = v % 65536 := by
  simp only [enc16, be_two, UInt8.toNat_ofNat']
  omega

theorem be_enc32 (v : Nat) : be (enc32 v) = v % 4294967296 := by
  simp only [enc32, be_four, UInt8.toNat_ofNat']
  omega

theorem uint8_eq_of_toNat {a : UInt8} {n : Nat} (h : n % 256 = a.toNat) : UInt8.ofNat n = a := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  exact h

theorem enc16_be (a b : UInt8) : enc16 (be [a, b]) = [a, b] := by
  have ha := toNat_lt a; have hb := toNat_lt b
  simp only [enc16, be_two, List.cons.injEq, and_true]
  exact ⟨uint8_eq_of_toNat (by omega), uint8_eq_of_toNat (by omega)⟩

theorem enc32_be (a b c d : UInt8) : enc32 (be [a, b, c, d]) = [a, b, c, d] := by
  have ha := toNat_lt a; have hb := toNat_lt b; have hc := toNat_lt c; have hd := toNat_lt d
  simp only [enc32, be_four, List.cons.injEq, and_true]
  exact ⟨uint8_eq_of_toNat (by omega), uint8_eq_of_toNat (by omega),
    uint8_eq_of_toNat (by omega), uint8_eq_of_toNat (by omega)⟩

theorem length_xorBytes (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

theorem xorBytes_xorBytes (a m : Bytes) (h : a.length = m.length) :
    xorBytes (xorBytes a m) m = a := by
  induction a generalizing m with
  | nil => simp [xorBytes]
  | cons x a ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      simp only [xorBytes, List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
      exact ⟨by rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero],
        ih m (by simpa using h)⟩

theorem xorBytes_append (a b c d : Bytes) (h : a.length = c.length) :
    xorBytes (a ++ b) (c ++ d) = xorBytes a c ++ xorBytes b d :=
  List.zipWith_append h

/-- XOR distributes over a radix-256 digit split. -/
theorem xor_digit (X Y x y : Nat) (hx : x < 256) (hy : y < 256) :
    (X * 256 + x) ^^^ (Y * 256 + y) = (X ^^^ Y) * 256 + (x ^^^ y) := by
  have h8 : (256 : Nat) = 2 ^ 8 := rfl
  have hxy : x ^^^ y < 2 ^ 8 := Nat.xor_lt_two_pow (by omega) (by omega)
  have hx' : x < 2 ^ 8 := by omega
  have hy' : y < 2 ^ 8 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, h8, Nat.mul_comm X, Nat.mul_comm Y, Nat.mul_comm (X ^^^ Y),
    Nat.testBit_two_pow_mul_add _ hx', Nat.testBit_two_pow_mul_add _ hy',
    Nat.testBit_two_pow_mul_add _ hxy]
  by_cases hi : i < 8 <;> simp only [hi, ite_true, ite_false, Nat.testBit_xor]

theorem be_xorBytes (a b : Bytes) (h : a.length = b.length) :
    be (xorBytes a b) = be a ^^^ be b := by
  suffices key : ∀ A B : Nat, (xorBytes a b).foldl (fun acc x => acc * 256 + x.toNat) (A ^^^ B) =
      a.foldl (fun acc x => acc * 256 + x.toNat) A ^^^
        b.foldl (fun acc x => acc * 256 + x.toNat) B by
    have := key 0 0
    simpa [be] using this
  induction a generalizing b with
  | nil => cases b with
    | nil => intro A B; simp [xorBytes]
    | cons _ _ => exact nomatch h
  | cons x a ih =>
    cases b with
    | nil => exact nomatch h
    | cons y b =>
      intro A B
      simp only [xorBytes, List.zipWith_cons_cons, List.foldl_cons] at ih ⊢
      rw [UInt8.toNat_xor, ← xor_digit _ _ _ _ (toNat_lt x) (toNat_lt y)]
      exact ih b (by simpa using h) _ _

end Stun
