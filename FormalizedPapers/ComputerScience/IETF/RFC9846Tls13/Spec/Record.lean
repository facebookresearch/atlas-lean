/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Basic

/-! # RFC 9846 record-layer nonce construction and KeyUpdate bound

§5.3: a 64-bit sequence number per direction and key, starting at 0; it must not wrap (rekey or
terminate first); the per-record nonce is the sequence number in network byte order,
left-padded with zeros to `iv_length` (at least 8) and XORed with the write IV. §4.7.3: a
sender keeps at most 2^48-1 KeyUpdates.

This module models the nonce construction and names the KeyUpdate bound. The sequence-number
counter and the sender's KeyUpdate count are sender state, which is not modeled. -/

set_option autoImplicit false

namespace Tls13.Spec

/-- A 64-bit sequence number in network byte order (§5.3 step 1). -/
def be64 (n : UInt64) : List UInt8 :=
  [7, 6, 5, 4, 3, 2, 1, 0].map fun i => (n.toNat / 256 ^ i % 256).toUInt8

/-- The per-record nonce (§5.3 steps 1-2), for an IV of at least 8 bytes. -/
def nonce (iv : List UInt8) (seq : UInt64) : List UInt8 :=
  List.zipWith (· ^^^ ·) (List.replicate (iv.length - 8) 0 ++ be64 seq) iv

/-- §4.7.3: the largest number of KeyUpdates a sender may perform. Only the constant is modeled;
no sender state enforces it. -/
def maxKeyUpdates : Nat := 2 ^ 48 - 1

theorem length_be64 (n : UInt64) : (be64 n).length = 8 := rfl

theorem be64_injective {a b : UInt64} (h : be64 a = be64 b) : a = b := by
  simp only [be64, List.map_cons, List.map_nil, List.cons.injEq] at h
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0, -⟩ := h
  have e : ∀ x y : Nat, x.toUInt8 = y.toUInt8 → x % 256 = y % 256 := fun x y hxy => by
    simpa using congrArg UInt8.toNat hxy
  have := a.toNat_lt; have := b.toNat_lt
  have h7 := e _ _ h7; have h6 := e _ _ h6; have h5 := e _ _ h5; have h4 := e _ _ h4
  have h3 := e _ _ h3; have h2 := e _ _ h2; have h1 := e _ _ h1; have h0 := e _ _ h0
  simp only [Nat.reducePow, Nat.mod_mod, Nat.div_one] at *
  exact UInt64.toNat_inj.mp (by omega)

private theorem zipWith_xor_cancel {l₁ l₂ iv : List UInt8} (h₁ : l₁.length = iv.length)
    (h₂ : l₂.length = iv.length) (h : List.zipWith (· ^^^ ·) l₁ iv = List.zipWith (· ^^^ ·) l₂ iv) :
    l₁ = l₂ := by
  induction iv generalizing l₁ l₂ with
  | nil => simp_all
  | cons v iv ih =>
    rcases l₁ with _ | ⟨x, l₁⟩
    · exact absurd h₁.symm (Nat.succ_ne_zero _)
    rcases l₂ with _ | ⟨y, l₂⟩
    · exact absurd h₂.symm (Nat.succ_ne_zero _)
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    simp only [List.zipWith_cons_cons, List.cons.injEq] at h
    obtain ⟨hxy, hl⟩ := h
    have hx : x = y := by simpa [UInt8.xor_assoc] using congrArg (· ^^^ v) hxy
    rw [hx, ih h₁ h₂ hl]

/-- Under a fixed IV of at least 8 bytes, distinct sequence numbers give distinct nonces. -/
theorem nonce_injective {iv : List UInt8} (hiv : 8 ≤ iv.length) {a b : UInt64}
    (h : nonce iv a = nonce iv b) : a = b := by
  have hl : ∀ q, (List.replicate (iv.length - 8) (0 : UInt8) ++ be64 q).length = iv.length :=
    fun q => by simp [length_be64]; omega
  have := zipWith_xor_cancel (hl a) (hl b) h
  exact be64_injective (List.append_cancel_left this)

end Tls13.Spec
