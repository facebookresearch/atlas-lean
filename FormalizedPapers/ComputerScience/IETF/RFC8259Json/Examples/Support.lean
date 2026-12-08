/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Test support

`chars! "..."` is the list of the string's characters, written out as
`Char.ofNat` literals so that `decide` evaluates texts without decoding a
`String` in the kernel. The macro decodes the literal's UTF-8 octets
(`String.toUTF8`) with `utf8CodePoints` rather than calling `String.toList`,
which depends on `Classical.choice`. `Except` gets decidable equality for
comparing results.
-/

namespace Rfc8259JsonTest

/-- The code points of well-formed UTF-8, as `String.toUTF8` writes it. -/
def utf8CodePoints : List UInt8 → List Nat
  | [] => []
  | b :: bs =>
    if b.toNat < 0x80 then b.toNat :: utf8CodePoints bs
    else
      match bs with
      | c :: r =>
        if b.toNat < 0xE0 then (b.toNat % 0x20 * 0x40 + c.toNat % 0x40) :: utf8CodePoints r
        else
          match r with
          | d :: r' =>
            if b.toNat < 0xF0 then
              (b.toNat % 0x10 * 0x1000 + c.toNat % 0x40 * 0x40 + d.toNat % 0x40) :: utf8CodePoints r'
            else
              match r' with
              | e :: r'' =>
                (b.toNat % 0x08 * 0x40000 + c.toNat % 0x40 * 0x1000 + d.toNat % 0x40 * 0x40 +
                    e.toNat % 0x40) :: utf8CodePoints r''
              | [] => []
          | [] => []
      | [] => []

open Lean in
/-- The characters of a string literal, as a list literal. -/
scoped syntax "chars!" str : term

open Lean in
scoped macro_rules
  | `(chars! $s) => do
    let elems ← (utf8CodePoints s.getString.toUTF8.data.toList).mapM fun n =>
      `(Char.ofNat $(quote n))
    let elems := elems.toArray
    `([$elems,*])

/-- Decidable equality of results, scoped to `Rfc8259JsonTest`. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b =>
    match a, b with
    | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | .ok _, .error _ => isFalse (by intro e; cases e)
    | .error _, .ok _ => isFalse (by intro e; cases e)

end Rfc8259JsonTest
