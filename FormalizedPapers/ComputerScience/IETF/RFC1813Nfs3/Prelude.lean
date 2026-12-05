/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octets, padding and big-endian integers

Shared by the specification (`EdenNfs.Spec`) and the implementation model
(`EdenNfs.Model`). A byte string is a `List UInt8`; lengths and integer values are
`Nat`, with explicit `< 2^32` or `< 2^64` bounds where the wire format fixes a width.
-/

namespace EdenNfs

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- `n` zero octets. -/
def zeros (n : Nat) : Bytes := List.replicate n 0

/-- RFC 4506 §3: the number `r` of residual zero bytes after `n` data bytes, so that
`(n + r) mod 4 = 0`. -/
def pad (n : Nat) : Nat := (4 - n % 4) % 4

/-- `n` rounded up to a multiple of four (RFC 4506 §3, `n + r`). -/
def roundUp (n : Nat) : Nat := n + pad n

theorem pad_lt_four (n : Nat) : pad n < 4 := by unfold pad; omega

theorem roundUp_mod_four (n : Nat) : roundUp n % 4 = 0 := by unfold roundUp pad; omega

/-- Split off the first `n` octets, failing when fewer remain. -/
def split? (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

theorem split?_append (d r : Bytes) : split? d.length (d ++ r) = some (d, r) := by
  simp [split?]

theorem split?_append_of {n : Nat} {d r : Bytes} (h : d.length = n) :
    split? n (d ++ r) = some (d, r) := by
  subst h; exact split?_append d r

theorem split?_eq_some {n : Nat} {bs d r : Bytes} (h : split? n bs = some (d, r)) :
    bs = d ++ r ∧ d.length = n := by
  unfold split? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(List.take_append_drop n bs).symm, by simp; omega⟩
  · exact absurd h (by simp)

theorem split?_none {n : Nat} {bs : Bytes} : split? n bs = none ↔ bs.length < n := by
  unfold split?; split <;> simp <;> omega

theorem take_add_eq {α : Type} (l : List α) (m n : Nat) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction m generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a l => rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        ih, List.cons_append]

/-- Big-endian 32-bit encoding of `v mod 2^32` (RFC 4506 §4.2 unsigned integers; byte 0 is
the most significant, the layout §4.1 signed integers share). -/
def be32 (v : Nat) : Bytes :=
  [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536), UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- Read a big-endian 32-bit unsigned integer. -/
def rd32 : Bytes → Option (Nat × Bytes)
  | a :: b :: c :: d :: r =>
    some (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat, r)
  | _ => none

theorem be32_length (v : Nat) : (be32 v).length = 4 := rfl

theorem rd32_be32 {v : Nat} (h : v < 2 ^ 32) (r : Bytes) : rd32 (be32 v ++ r) = some (v, r) := by
  simp only [be32, rd32, List.cons_append, List.nil_append, UInt8.toNat_ofNat',
    Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem rd32_lt {bs r : Bytes} {v : Nat} (h : rd32 bs = some (v, r)) : v < 2 ^ 32 := by
  match bs, h with
  | a :: b :: c :: d :: r', h =>
    simp only [rd32, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
    simp only [Nat.reducePow] at *
    omega

theorem rd32_eq_some {bs r : Bytes} {v : Nat} (h : rd32 bs = some (v, r)) :
    bs = be32 v ++ r := by
  match bs, h with
  | a :: b :: c :: d :: r', h =>
    simp only [rd32, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
    simp only [Nat.reducePow] at ha hb hc hd
    simp only [be32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;>
      omega

theorem rd32_none_iff {bs : Bytes} : rd32 bs = none ↔ bs.length < 4 := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] => simp [rd32]
  | _ :: _ :: _ :: _ :: r => simp [rd32]

/-- Big-endian 64-bit encoding (RFC 4506 §4.5 unsigned hyper integers). -/
def be64 (v : Nat) : Bytes := be32 (v / 4294967296) ++ be32 v

/-- Read a big-endian 64-bit unsigned integer. -/
def rd64 (bs : Bytes) : Option (Nat × Bytes) :=
  match rd32 bs with
  | some (hi, r) =>
    match rd32 r with
    | some (lo, r') => some (hi * 4294967296 + lo, r')
    | none => none
  | none => none

theorem be64_length (v : Nat) : (be64 v).length = 8 := rfl

theorem be32_mod (v : Nat) : be32 (v % 4294967296) = be32 v := by
  simp only [be32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;>
    omega

theorem rd64_be64 {v : Nat} (h : v < 2 ^ 64) (r : Bytes) : rd64 (be64 v ++ r) = some (v, r) := by
  have h1 : v / 4294967296 < 2 ^ 32 := by simp only [Nat.reducePow] at *; omega
  have h2 : v % 4294967296 < 2 ^ 32 := by simp only [Nat.reducePow]; omega
  simp only [rd64, be64, List.append_assoc]
  rw [rd32_be32 h1, ← be32_mod v]
  dsimp only
  rw [rd32_be32 h2]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

/-- Decidable equality of results, scoped to `EdenNfs`. -/
scoped instance decEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b =>
  match a, b with
  | .ok x, .ok y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error x, .error y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- A decoder: the value and the unread rest, or `none`. -/
abbrev Dec (α : Type) := Bytes → Option (α × Bytes)

/-- Run `p`, then `f` on its value and the rest. -/
def Dec.bind {α β : Type} (p : Dec α) (f : α → Dec β) : Dec β := fun bs =>
  match p bs with
  | some (a, r) => f a r
  | none => none

theorem Dec.bind_some {α β : Type} {p : Dec α} {f : α → Dec β} {bs : Bytes} {a : α} {r : Bytes}
    (h : p bs = some (a, r)) : Dec.bind p f bs = f a r := by
  simp [Dec.bind, h]

theorem Dec.bind_none {α β : Type} {p : Dec α} {f : α → Dec β} {bs : Bytes}
    (h : p bs = none) : Dec.bind p f bs = none := by
  simp [Dec.bind, h]

theorem Dec.bind_eq_some {α β : Type} {p : Dec α} {f : α → Dec β} {bs : Bytes} {b : β}
    {r : Bytes} (h : Dec.bind p f bs = some (b, r)) :
    ∃ a r1, p bs = some (a, r1) ∧ f a r1 = some (b, r) := by
  unfold Dec.bind at h
  split at h
  · rename_i a r1 h1; exact ⟨a, r1, h1, h⟩
  · exact absurd h (by simp)

end EdenNfs
