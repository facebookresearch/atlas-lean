/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Shared octet helpers

Octet strings are `List UInt8`; lengths, offsets and 16-bit field values are `Nat`.
-/

namespace Dhcpv6Relay

/-- An octet string. -/
abbrev Bytes := List UInt8

/-- `n` octets of `bs` starting at offset `a` (fewer if `bs` is shorter). -/
def slice (bs : Bytes) (a n : Nat) : Bytes := (bs.drop a).take n

/-- The first `n` octets of `bs` and the octets after them, or `none` when `bs` has fewer than
`n` octets. One pass over those `n` octets: the remainder is returned without being read, so
the work is linear in `n`, not in the length of `bs`. -/
def splitExact : Nat → Bytes → Option (Bytes × Bytes)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | n + 1, b :: bs => (splitExact n bs).map fun p => (b :: p.1, p.2)

/-- The unsigned value of two octets in network byte order. -/
def be16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

/-- Two octets in network byte order for a value below 65536 (higher bits are dropped). -/
def enc16 (n : Nat) : Bytes := [UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- Membership by decidable equality. (`==` on `UInt8` goes through an order instance that
uses `Classical.choice`; `decide (a = b)` does not.) -/
def memB (x : Bytes) (l : List Bytes) : Bool := l.any (fun a => decide (a = x))

/-- The IPv6 unspecified address `::` (16 zero octets). -/
def zeroAddr : Bytes := List.replicate 16 0

/-- The Ethernet all-zero address. -/
def zeroMac : Bytes := List.replicate 6 0

theorem be16_lt (hi lo : UInt8) : be16 hi lo < 65536 := by
  have h1 := hi.toNat_lt
  have h2 := lo.toNat_lt
  simp only [be16]
  omega

theorem enc16_length (n : Nat) : (enc16 n).length = 2 := rfl

theorem be16_enc16 (n : Nat) (h : n < 65536) :
    be16 (UInt8.ofNat (n / 256)) (UInt8.ofNat n) = n := by
  simp only [be16, UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem enc16_be16 (hi lo : UInt8) : enc16 (be16 hi lo) = [hi, lo] := by
  have h1 := hi.toNat_lt
  have h2 := lo.toNat_lt
  simp only [enc16, be16, List.cons.injEq, and_true]
  constructor <;>
    (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega)

theorem slice_length (bs : Bytes) (a n : Nat) :
    (slice bs a n).length = min n (bs.length - a) := by
  simp [slice, List.length_take, List.length_drop]

theorem splitExact_append (d r : Bytes) : splitExact d.length (d ++ r) = some (d, r) := by
  induction d with
  | nil => rfl
  | cons b d ih => simp only [List.length_cons, List.cons_append, splitExact, ih, Option.map_some]

/-- A split returns a prefix of exactly `n` octets and the rest of the input. -/
theorem splitExact_eq_some (n : Nat) (bs d r : Bytes) (h : splitExact n bs = some (d, r)) :
    d ++ r = bs ∧ d.length = n := by
  induction n generalizing bs d r with
  | zero =>
    simp only [splitExact, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    match bs, h with
    | [], h => simp [splitExact] at h
    | b :: bs, h =>
      simp only [splitExact] at h
      cases hs : splitExact n bs with
      | none => simp [hs] at h
      | some p =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih bs p.1 p.2 hs
        exact ⟨by rw [List.cons_append, h1], by rw [List.length_cons, h2]⟩

/-- A split fails exactly when the input is too short. -/
theorem splitExact_eq_none (n : Nat) (bs : Bytes) : splitExact n bs = none ↔ bs.length < n := by
  induction n generalizing bs with
  | zero => simp [splitExact]
  | succ n ih =>
    cases bs with
    | nil => simp [splitExact]
    | cons b bs => simp [splitExact, ih]

theorem memB_iff (x : Bytes) (l : List Bytes) : memB x l = true ↔ x ∈ l := by
  simp only [memB, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨x, h, rfl⟩⟩

end Dhcpv6Relay
