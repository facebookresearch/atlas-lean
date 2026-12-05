/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Bytes

/-!
# RFC 9849 §5.1: encoding and reconstructing ClientHelloInner

Section numbers are RFC 9849's. draft-ietf-tls-esni-15 uses the same code points
(`encrypted_client_hello(0xfe0d)`, `ech_outer_extensions(0xfd00)`) and states the same §5.1
and §6.1.3 rules under the same numbers.

A ClientHello is represented by its extension block, a list of `(extension_type,
extension_data)` pairs; the other ClientHello fields are outside this module. The four abort
conditions of the server's reconstruction are stated over a ClientHelloOuter whose extension
types are distinct, as RFC 8446 §4.2 requires of every extension block.
-/

namespace Rfc9849.Ech

open Hkdf

/-- One extension: its type and its `extension_data` octets. -/
structure Ext where
  /-- The `extension_type`. -/
  type : Nat
  /-- The `extension_data` octets. -/
  data : List UInt8
  deriving DecidableEq, Repr

/-- The types of an extension block, in order. -/
def types (l : List Ext) : List Nat := l.map (·.type)

/-- `ech_outer_extensions(0xfd00)`. -/
def OE : Nat := 0xfd00
/-- `encrypted_client_hello(0xfe0d)`. -/
def ECH : Nat := 0xfe0d
/-- RFC 8446 `key_share(51)`. -/
def keyShareType : Nat := 51

/-- Whether `a` is a subsequence of `b` (greedy matching). -/
def subseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then subseq xs ys else subseq (x :: xs) ys

/-- Big-endian 16-bit values, two octets each. -/
def pairs : List UInt8 → List Nat
  | a :: b :: r => (a.toNat * 256 + b.toNat) :: pairs r
  | _ => []

/-- `ExtensionType OuterExtensions<2..254>` for `ts` (well formed when `1 ≤ ts.length ≤ 127`
and every type is below `2^16`). -/
def encodeTypes (ts : List Nat) : List UInt8 :=
  UInt8.ofNat (2 * ts.length) :: ts.flatMap (fun t => be t 2)

/-- Parse `extension_data` as `ExtensionType OuterExtensions<2..254>`: one length octet
between 2 and 254, even, followed by exactly that many octets. -/
def parseTypes : List UInt8 → Option (List Nat)
  | [] => none
  | l :: rest =>
    if 2 ≤ l.toNat ∧ l.toNat ≤ 254 ∧ l.toNat % 2 = 0 ∧ rest.length = l.toNat then
      some (pairs rest)
    else none

/-- §5.1, the client-facing server: reconstruct the ClientHelloInner extension block from the
EncodedClientHelloInner block `enc` and the ClientHelloOuter block `outer`, or abort (`none`).

- At most one `ech_outer_extensions`; the result has no duplicate types (RFC 8446 §4.2) and
  no `ech_outer_extensions` (§5.1: it "MUST NOT appear in ... ClientHelloInner"). Both are the
  `Nodup` condition on `types enc ++ refs`, which also covers "referenced more than once".
- "encrypted_client_hello is referenced": `ECH ∈ refs`.
- "Any referenced extension is missing" and "do not occur in the same order": `refs` is not a
  subsequence of the outer types.
- Otherwise the extension is replaced by the referenced outer extensions, in outer order. -/
def decode (enc outer : List Ext) : Option (List Ext) :=
  match enc.filter (fun e => e.type = OE) with
  | [] => if (types enc).Nodup then some enc else none
  | [oe] =>
    match parseTypes oe.data with
    | none => none
    | some refs =>
      if ECH ∉ refs ∧ subseq refs (types outer) = true ∧ (types enc ++ refs).Nodup then
        some (enc.flatMap fun e => if e.type = OE then outer.filter (fun o => o.type ∈ refs) else [e])
      else none
  | _ => none

/-- §5.1, the client: replace the contiguous run `sel` of `pre ++ sel ++ post` by one
`ech_outer_extensions` listing its types. -/
def compress (pre sel post : List Ext) : List Ext :=
  pre ++ ⟨OE, encodeTypes (types sel)⟩ :: post

/-- The client's obligations for `compress pre sel post` against the outer block: `sel` is
nonempty and fits `OuterExtensions<2..254>`, its extensions appear in ClientHelloOuter with
the same contents and in the same relative order (a sublist), and it does not contain
`encrypted_client_hello`. -/
structure ValidCompression (sel outer : List Ext) : Prop where
  nonempty : sel ≠ []
  fits : sel.length ≤ 127
  inOuter : sel.Sublist outer
  noEch : ECH ∉ types sel
  small : ∀ t ∈ types sel, t < 65536

/-! ## Padding (§6.1.3) -/

/-- §6.1.3 recommended padding for an EncodedClientHelloInner of `encodedLen` octets, where
`sni` is the length of the inner `server_name` (if any) and `maxLen` the ECHConfig's
`maximum_name_length`. -/
def padding (sni : Option Nat) (encodedLen maxLen : Nat) : Nat :=
  let p := match sni with
    | some d => maxLen - d
    | none => maxLen + 9
  let l := encodedLen + p
  p + (31 - (l - 1) % 32)

/-! ## Basic lemmas -/

theorem subseq_iff : ∀ (a b : List Nat), subseq a b = true ↔ a.Sublist b
  | [], b => by simp [subseq]
  | x :: xs, [] => by simp [subseq]
  | x :: xs, y :: ys => by
    unfold subseq
    by_cases h : x = y
    · rw [ite_eq_left h, subseq_iff xs ys, h]
      constructor
      · intro hs; exact List.cons_sublist_cons.mpr hs
      · intro hs
        cases hs with
        | cons _ h' => exact List.sublist_of_cons_sublist h'
        | cons_cons _ h' => exact h'
    · rw [ite_eq_right h, subseq_iff (x :: xs) ys]
      constructor
      · intro hs; exact List.Sublist.cons _ hs
      · intro hs
        cases hs with
        | cons _ h' => exact h'
        | cons_cons _ _ => exact absurd rfl h

theorem types_append (a b : List Ext) : types (a ++ b) = types a ++ types b := by
  simp [types]

theorem types_cons (e : Ext) (l : List Ext) : types (e :: l) = e.type :: types l := rfl

theorem be_two (t : Nat) : be t 2 = [UInt8.ofNat (t / 256), UInt8.ofNat t] := rfl

theorem pairs_flatMap_be (ts : List Nat) (h : ∀ t ∈ ts, t < 65536) :
    pairs (ts.flatMap fun t => be t 2) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : t < 65536 := h t (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, be_two]
    show ((UInt8.ofNat (t / 256)).toNat * 256 + (UInt8.ofNat t).toNat) ::
      pairs (List.flatMap (fun t => be t 2) ts) = t :: ts
    rw [ih', UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    have h1 : t / 256 % 2 ^ 8 = t / 256 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : t / 256 * 256 + t % 2 ^ 8 = t := by
      rw [show (2 : Nat) ^ 8 = 256 from rfl]; omega
    rw [h2]

theorem length_flatMap_be (ts : List Nat) : (ts.flatMap fun t => be t 2).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, be_two]
    simp only [List.length_cons, List.length_nil]
    omega

theorem parseTypes_encodeTypes (ts : List Nat) (h1 : ts ≠ []) (h2 : ts.length ≤ 127)
    (h3 : ∀ t ∈ ts, t < 65536) : parseTypes (encodeTypes ts) = some ts := by
  have hl : 1 ≤ ts.length := by
    cases ts with
    | nil => exact absurd rfl h1
    | cons _ _ => simp
  have hn : (UInt8.ofNat (2 * ts.length)).toNat = 2 * ts.length := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold encodeTypes parseTypes
  simp only
  rw [hn, length_flatMap_be, pairs_flatMap_be ts h3]
  have c1 : 2 ≤ 2 * ts.length := by omega
  have c2 : 2 * ts.length ≤ 254 := by omega
  have c3 : 2 * ts.length % 2 = 0 := by omega
  rw [ite_eq_left (⟨c1, c2, c3, rfl⟩)]

end Rfc9849.Ech
