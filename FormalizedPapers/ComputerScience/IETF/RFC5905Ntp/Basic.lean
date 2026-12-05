/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude

open scoped Quic

/-!
# Octet strings and arithmetic shared by every slice

Octets are `UInt8`, octet strings `List UInt8`, lengths and integer fields `Nat`.
`beNat`/`beBytes` are network byte order. The lemmas avoid `Classical.choice`.
-/

namespace Ntp

/-- Decidable equality of results, scoped to `Ntp`. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- Every octet is `UInt8.ofNat n` for some `n < 256`, so a property of all 256 values,
checked by `decide`, holds for every octet. -/
theorem forall_uint8 {P : UInt8 → Prop} (h : ∀ n : Fin 256, P (UInt8.ofNat n.val)) :
    ∀ s : UInt8, P s := by
  intro s
  have hs : UInt8.ofNat s.toNat = s := UInt8.ofNat_toNat
  have := h ⟨s.toNat, s.toNat_lt⟩
  rw [hs] at this
  exact this

/-- `n` zero octets. -/
def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- Octet-wise XOR of two strings, truncated to the shorter (Go `subtle.XORBytes`). -/
def xorB (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

/-- Unsigned big-endian value of an octet string. -/
def beNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + beNat bs

/-- The `n` low-order octets of `x`, most significant first. -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x / 256 ^ n) :: beBytes n x

/-- Smallest multiple of 4 that is at least `n`. -/
def pad4 (n : Nat) : Nat := (n + 3) / 4 * 4

theorem length_beBytes (n x : Nat) : (beBytes n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

theorem beNat_lt (l : List UInt8) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [beNat]
  | cons b bs ih =>
    simp only [beNat, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    have h1 : b.toNat * 256 ^ bs.length + beNat bs < (b.toNat + 1) * 256 ^ bs.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (b.toNat + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (256 ^ bs.length) 256]; omega

theorem beNat_beBytes (n x : Nat) : beNat (beBytes n x) = x % 256 ^ n := by
  induction n with
  | zero => simp [beBytes, beNat, Nat.mod_one]
  | succ n ih =>
    simp only [beBytes, beNat, length_beBytes, ih]
    rw [UInt8.toNat_ofNat']
    have h := Quic.Arith.mod_mul x (256 ^ n) 256
    rw [← Nat.pow_succ] at h
    rw [h]
    show x / 256 ^ n % 256 * 256 ^ n + x % 256 ^ n = x % 256 ^ n + 256 ^ n * (x / 256 ^ n % 256)
    rw [Nat.mul_comm (x / 256 ^ n % 256), Nat.add_comm]

theorem beBytes_add_mul (n x m : Nat) : beBytes n (x + m * 256 ^ n) = beBytes n x := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [beBytes]
    have hp : 0 < 256 ^ n := Nat.pow_pos (by decide)
    have e1 : x + m * 256 ^ (n + 1) = x + (m * 256) * 256 ^ n := by
      rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm 256]
    rw [e1, ih, Nat.add_mul_div_right _ _ hp]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    show (x / 256 ^ n + m * 256) % 256 = x / 256 ^ n % 256
    rw [Nat.add_mul_mod_self_right]

theorem beBytes_beNat (l : List UInt8) : beBytes l.length (beNat l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, beBytes, beNat]
    have hp : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    have hlt := beNat_lt bs
    congr 1
    · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, Nat.add_zero]
      exact UInt8.ofNat_toNat
    · rw [Nat.add_comm, beBytes_add_mul, ih]

/-- Equal-length strings with equal big-endian values are equal. -/
theorem beNat_inj {l₁ l₂ : List UInt8} (hl : l₁.length = l₂.length)
    (h : beNat l₁ = beNat l₂) : l₁ = l₂ := by
  rw [← beBytes_beNat l₁, ← beBytes_beNat l₂, hl, h]

theorem pad4_eq_self {n : Nat} (h : n % 4 = 0) : pad4 n = n := by
  unfold pad4; omega

theorem pad4_ge (n : Nat) : n ≤ pad4 n := by unfold pad4; omega

theorem pad4_mod (n : Nat) : pad4 n % 4 = 0 := by unfold pad4; omega

theorem pad4_lt (n : Nat) : pad4 n < n + 4 := by unfold pad4; omega

/-- `List.drop_take` without `Classical.choice`. -/
theorem drop_take' {α : Type} (l : List α) (i j : Nat) :
    (l.take j).drop i = (l.drop i).take (j - i) := by
  induction i generalizing l j with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons, ih,
          Nat.succ_sub_succ]

theorem length_xorB (a b : List UInt8) : (xorB a b).length = min a.length b.length := by
  simp [xorB]

/-- The `n = 2` case of `Quic.Arith.and_two_pow_sub_one`. -/
theorem and_three (x : Nat) : x &&& 3 = x % 4 := Quic.Arith.and_two_pow_sub_one x 2

end Ntp
