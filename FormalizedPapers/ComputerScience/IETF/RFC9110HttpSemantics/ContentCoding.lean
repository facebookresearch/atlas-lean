/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.QValue

/-!
# Content codings and Content-Encoding (RFC 9110 §8.4, §8.4.1, §5.3)

Codings are case-insensitive tokens (§8.4.1); "x-gzip" and "x-compress" are the §8.4.1.1 and
§8.4.1.3 aliases. Repeated field lines combine into one comma-separated list in order (§5.3).
The codec algorithms (zlib, deflate, gzip, brotli, zstd) are not modeled: `decodeChain` takes the
per-coding decoders as a parameter. §8.4: the sender lists codings "in the order in which they
were applied", so a recipient undoes them right to left.
-/

set_option autoImplicit false

namespace HttpSemantics.ContentCoding

open Rfc9111Cache

/-- `Content-Encoding = #content-coding` over all field lines, or `none` if an element is not a
token. -/
def parse? (lines : List (List Char)) : Option (List (List Char)) :=
  (lines.flatMap listElements).mapM (fun e => if isToken e then some (canonicalCoding e) else none)

/-- Encode with codings applied left to right. -/
def encodeChain {α : Type} (enc : List Char → α → α) (cs : List (List Char)) (x : α) : α :=
  cs.foldl (fun acc c => enc c acc) x

/-- Decode right to left. -/
def decodeChain {α : Type} (dec : List Char → α → Option α) (cs : List (List Char)) (x : α) :
    Option α :=
  cs.reverse.foldlM (fun acc c => dec c acc) x

/-- Decoding undoes encoding when every coding's decoder inverts its encoder. -/
theorem decodeChain_encodeChain {α : Type} (enc : List Char → α → α)
    (dec : List Char → α → Option α) (cs : List (List Char))
    (h : ∀ c ∈ cs, ∀ y, dec c (enc c y) = some y) (x : α) :
    decodeChain dec cs (encodeChain enc cs x) = some x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    unfold decodeChain encodeChain at *
    simp only [List.foldl_cons, List.reverse_cons, List.foldlM_append]
    rw [ih (fun c' hc' y => h c' (by simp [hc']) y) (enc c x)]
    simp [h c (by simp) x]

end HttpSemantics.ContentCoding
