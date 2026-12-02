/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

meta import CSLibExt.Bioinformatics.Indexing.PrefixFreeParse
import CSLibExt.Bioinformatics.Indexing.PrefixFreeParse

/-!
# Tests of the prefix-free parse of a text

Fixtures over the binary alphabet `Bool` (`false < true`, written `0 < 1`), with `# < ⊣` below
both letters. The dictionary `D` and the set `S` are checked in the kernel with `decide`; values
that sort (the parse `P`, the prefix map `f`, the suffix array) are evaluated with `#guard`, as
sorting uses `List.mergeSort`.

* `T = 011101`, `w = 2`, `E = {11}`: the two trigger occurrences overlap; `D`, `S`, `P`, `f` on
  every suffix of `#T⊣^w` longer than `w`, and the suffix array of `T⊣`, which sorts the padded
  suffixes (Lemma 5);
* `T = 110`, `w = 1`, `E = {1}`: `#11` satisfies conditions 2–4 if condition 4 is read for
  strings, but not for occurrences, and it is not in `D`;
* the empty text.

The example of the source (`w = 2`, `E = {AC, AG, T!}`, `T = GATTACAT!GATACAT!GATTAGATA`, with
`D = {#GATTAC, ACAT!, AGATA⊣⊣, T!GATAC, T!GATTAG}` and `P = [0, 1, 3, 1, 4, 2]`) is evaluated
with `#guard`.
-/

open Cslib.Bioinformatics.Indexing.PrefixFreeParse
open Cslib.Bioinformatics.Indexing.PrefixFreeParse.Sym
open Cslib.Algorithms.Lean.SuffixArray

namespace CslibTest.PrefixFreeParse

private def key : Sym Bool → ℕ
  | start => 0
  | stop => 1
  | letter false => 2
  | letter true => 3

private theorem key_injective : Function.Injective key := by
  intro a b h
  rcases a with _ | _ | (_ | _) <;> rcases b with _ | _ | (_ | _) <;> simp_all [key]

private instance : LinearOrder (Sym Bool) := LinearOrder.lift' key key_injective

private abbrev o : Sym Bool := letter false
private abbrev l : Sym Bool := letter true

/-! ### `T = 011101`, `w = 2`, `E = {11}` -/

private def E₁ : Set (List Bool) := {e | e = [true, true]}
private instance : DecidablePred (· ∈ E₁) := fun e => inferInstanceAs (Decidable (e = _))
private def T₁ : List Bool := [false, true, true, true, false, true]

example : padded 2 T₁ = [start, o, l, l, l, o, l, stop, stop] := by decide

example : dictionary 2 E₁ T₁ = {[start, o, l, l], [l, l, l], [l, l, o, l, stop, stop]} := by
  decide

example : suffixSet 2 E₁ T₁ =
    {[start, o, l, l], [o, l, l], [l, l, l], [l, l, o, l, stop, stop], [l, o, l, stop, stop],
      [o, l, stop, stop], [l, stop, stop]} := by
  decide

#guard (dictionary 2 E₁ T₁).sort == [[start, o, l, l], [l, l, o, l, stop, stop], [l, l, l]]
#guard parse 2 E₁ T₁ == [0, 2, 1]
#guard (List.range 7).map (fun p => prefixMap 2 E₁ T₁ ((padded 2 T₁).drop p)) ==
    [[start, o, l, l], [o, l, l], [l, l, l], [l, l, o, l, stop, stop], [l, o, l, stop, stop],
      [o, l, stop, stop], [l, stop, stop]]
#guard suffixArray (T₁.map letter ++ [stop]) == [6, 4, 0, 5, 3, 2, 1]
#guard decide (((suffixArray (T₁.map letter ++ [stop])).map (paddedSuffix 2 T₁)).Pairwise (· < ·))

/-! ### `T = 110`, `w = 1`, `E = {1}` -/

private def E₂ : Set (List Bool) := {e | e = [true]}
private instance : DecidablePred (· ∈ E₂) := fun e => inferInstanceAs (Decidable (e = _))
private def T₂ : List Bool := [true, true, false]

example : dictionary 1 E₂ T₂ = {[start, l], [l, l], [l, o, stop]} := by decide

-- `#` is the one proper prefix of `#11` in `E′` and `1` its one proper suffix in `E′`, but `1`
-- also occurs at position 1, which condition 4 forbids.
example : [start, l, l] ∉ dictionary 1 E₂ T₂ := by decide

#guard parse 1 E₂ T₂ == [0, 2, 1]

/-! ### The empty text -/

example : dictionary 2 E₁ [] = {[start, stop, stop]} := by decide

#guard parse 2 E₁ [] == [0]

/-! ### The example of the source -/

private def keyChar : Sym Char → ℕ
  | start => 0
  | stop => 1
  | letter c => c.toNat + 2

private theorem keyChar_injective : Function.Injective keyChar := by
  intro a b h
  cases a <;> cases b <;> simp_all [keyChar, Char.toNat_inj]

private instance : LinearOrder (Sym Char) := LinearOrder.lift' keyChar keyChar_injective

private def E₃ : Set (List Char) := {e | e ∈ ["AC".toList, "AG".toList, "T!".toList]}
private instance : DecidablePred (· ∈ E₃) := fun e =>
  inferInstanceAs (Decidable (e ∈ ["AC".toList, "AG".toList, "T!".toList]))
private def T₃ : List Char := "GATTACAT!GATACAT!GATTAGATA".toList
private def word (s : String) : List (Sym Char) := s.toList.map letter

#guard (dictionary 2 E₃ T₃).sort ==
  [start :: word "GATTAC", word "ACAT!", word "AGATA" ++ [stop, stop], word "T!GATAC",
    word "T!GATTAG"]
#guard parse 2 E₃ T₃ == [0, 1, 3, 1, 4, 2]

end CslibTest.PrefixFreeParse
