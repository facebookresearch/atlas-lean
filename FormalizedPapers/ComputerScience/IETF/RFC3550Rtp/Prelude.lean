/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Shared helpers

Octet reads used by every module, and decidable equality on `Except` for the examples.
-/

namespace Rtp

universe u v

/-- Decidable equality on `Except`, so that `decide` can check parser results in the examples.
It is not a global instance; a module that needs it enables it with
`attribute [local instance]`. -/
@[instance_reducible]
def decEqExcept {ε : Type u} {α : Type v} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Octet `i` of `b` as a number, 0 past the end. Parsers check lengths before they read;
the structural projections (`Spec.blockAt`, `Spec.nackLost`, ...) document the packets
they assume. -/
def byteAt (b : List UInt8) (i : Nat) : Nat := (b.getD i 0).toNat

/-- Big-endian (network order) 16-bit field at offset `i`. -/
def be16 (b : List UInt8) (i : Nat) : Nat := byteAt b i * 256 + byteAt b (i + 1)

/-- Big-endian 32-bit field at offset `i`. -/
def be32 (b : List UInt8) (i : Nat) : Nat := be16 b i * 65536 + be16 b (i + 2)

theorem byteAt_lt (b : List UInt8) (i : Nat) : byteAt b i < 256 := (b.getD i 0).toNat_lt

theorem be16_lt (b : List UInt8) (i : Nat) : be16 b i < 65536 := by
  have := byteAt_lt b i; have := byteAt_lt b (i + 1); unfold be16; omega

theorem be32_lt (b : List UInt8) (i : Nat) : be32 b i < 4294967296 := by
  have := be16_lt b i; have := be16_lt b (i + 2); unfold be32; omega

theorem byteAt_drop (b : List UInt8) (k i : Nat) : byteAt (b.drop k) i = byteAt b (k + i) := by
  simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem be16_drop (b : List UInt8) (k i : Nat) : be16 (b.drop k) i = be16 b (k + i) := by
  simp only [be16, byteAt_drop, Nat.add_assoc]

theorem be32_drop (b : List UInt8) (k i : Nat) : be32 (b.drop k) i = be32 b (k + i) := by
  simp only [be32, be16_drop, Nat.add_assoc]

end Rtp
