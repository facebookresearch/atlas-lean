/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Indexing.PrefixFreeParseOrder
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Workspace for the Burrows–Wheeler transform from a recursive parse

State a bounded-workspace construction for finite ordered words from two supplied dictionaries
and the second parse. The original word and first parse occur only in the specification.
The existing materialized transform supplies a correctness reference, not a space bound.
-/

@[expose] public section

namespace WantedExt.TheoryOfComputation.RecursivePfpWorkspace

open Cslib.Bioinformatics.Indexing
open MetaMathlibExt.BitstringEncoding (bitEncode)

/-- The input consists of two positive parsing widths (when the parse is valid), the dictionary
of full phrases, the dictionary of full meta-phrases, and the second parse as ranks. Neither
expanded text nor first parse is a field. This encoding supplies the widths explicitly and both
dictionaries use a fresh least padding symbol.

Source: Ferro, Oliva, Gagie and Boucher, *iScience* 27 (2024), 110933, Method details,
"Overview of recursive prefix-free parsing", Theorem 1, https://doi.org/10.1016/j.isci.2024.110933,
for the two dictionaries and the second parse. The width fields and the fresh padding convention
are choices for the `PrefixFreeParseOrder` model. -/
structure CompressedInput where
  firstWidth : ℕ
  secondWidth : ℕ
  firstDictionary : List (List (WithBot ℕ))
  secondDictionary : List (List (WithBot ℕ))
  secondParse : List ℕ

/-- Code the fresh least symbol as zero and a natural-number letter `a` as `a + 1`, so the
padding symbol cannot coincide with a text letter or a dictionary rank.

Source: derived here to encode the fresh padding convention of `PrefixFreeParseOrder`. -/
def symbolCode (a : WithBot ℕ) : ℕ := (show Option ℕ from a).elim 0 Nat.succ

/-- Encode the two widths, both dictionaries and the second parse with the library's framed
binary product and list encodings. Dictionary entries encode their symbols with `symbolCode`.

Source: derived here using the repository's `BitstringEncoding` codec. -/
def CompressedInput.encode (p : CompressedInput) : List Bool :=
  bitEncode (p.firstWidth, p.secondWidth, p.firstDictionary.map (·.map symbolCode),
    p.secondDictionary.map (·.map symbolCode), p.secondParse)

/-- The compressed size in words counts both dictionary symbol totals and the number of ranks
in the second parse. Count one extra word per phrase boundary and two for the widths.

Source: Ferro et al., Theorem 1, the total sizes of both dictionaries and the second parse.
The constant header and one-word-per-phrase accounting are conventions of this encoding. -/
def CompressedInput.wordCount (p : CompressedInput) : ℕ :=
  2 + (p.firstDictionary.map (·.length + 1)).sum +
    (p.secondDictionary.map (·.length + 1)).sum + p.secondParse.length

/-- Choose a word width large enough for the widths, compressed size, text indices through
`n + 1`, every dictionary symbol code and every second-parse rank. The length `n` is used in
this budget, not passed on the input tape.

Source: derived here to express a bounded-word budget in binary work-tape cells. -/
def CompressedInput.wordBits (p : CompressedInput) (n : ℕ) : ℕ :=
  let header := max (n + 1) (max p.wordCount (max p.firstWidth p.secondWidth))
  let payload := ((p.firstDictionary ++ p.secondDictionary).flatten.map symbolCode) ++ p.secondParse
  Nat.log2 (payload.foldl max header) + 1

/-- The two dictionaries and second parse associated to a reference text. The library parses
with deterministic whole-window rules and a fresh sentinel at both levels. The intermediate
first parse is used here only to specify the compressed input supplied to the machine.

Source: Ferro et al., Method details, "Overview of recursive prefix-free parsing", for the
recursive construction. The source uses Karp–Rabin trigger windows at widths greater than one;
this specification uses the more general `PrefixFreeParseOrder.dictionary` and
`PrefixFreeParseOrder.parse`, with arbitrary whole-window rules and widths that may be one. -/
def CompressedInput.ofText (w v : ℕ) (r s : List (WithBot ℕ) → Bool) (t : List ℕ) :
    CompressedInput :=
  let p := PrefixFreeParseOrder.parse w r t
  ⟨w, v, PrefixFreeParseOrder.dictionary w r t, PrefixFreeParseOrder.dictionary v s p,
    PrefixFreeParseOrder.parse v s p⟩

/-- There is a single deterministic finite-state machine for all valid doubly parsed words
and all positive widths. Given only the compressed data and widths on its read-only input tape,
it halts with the encoded symbols of the canonical single-sentinel BWT on the write-only output
tape. With $W$ the compressed size in words and $b$ the word width, it visits at most
$b(cW+d)$ binary work-tape cells for uniform constants $c,d$. The trigger predicates, original
word and first parse are not machine inputs. No running-time bound is stated.

Source: Ferro et al., Theorem 1, for workspace linear in the compressed input in words,
attributed there to Oliva, Gagie and Boucher, *Recursive Prefix-Free Parsing for Building Big
BWTs* (DCC 2023). The source uses Karp–Rabin windows of width greater than one. It does not prove
the extension to arbitrary deterministic whole-window rules and all positive widths stated here,
nor state the binary multi-tape encoding and fresh least sentinel convention used here. -/
public theorem_wanted exists_bwt_from_recursive_pfp_in_workspace :
    ∃ (k c d : ℕ) (State : Type) (_ : Finite State) (tm : _root_.Turing.MultiTapeTM k Bool State),
      ∀ (w v : ℕ) (r s : List (WithBot ℕ) → Bool) (t : List ℕ), 0 < w → 0 < v →
        let p := CompressedInput.ofText w v r s t
        tm.Computes p.encode (bitEncode ((BWT.bwt t).map symbolCode)) ∧
          tm.RunsInSpace p.encode (p.wordBits t.length * (c * p.wordCount + d))

end WantedExt.TheoryOfComputation.RecursivePfpWorkspace
