/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BisulfiteDeBruijnHash
public meta import CSLibExt.Bioinformatics.Assembly.BisulfiteDeBruijnHash

/-!
# Bisulfite-aware de Bruijn hash tests

Executed fixtures, checked by `decide +kernel`: the bisulfite code of the four letters; the hash
of `CATTAGG` at `w = 3` (blocks `CAT`, `TAG` and the overlapping last block `AGG`), of `ACGTTG` at
`w = 3` (no overlap), of `TGCATGC` and `GACTTAG` at `w = 2`, at `w = 1` (parity), at `w = m` and
at `w = 0`; a C-to-T and G-to-A conversion that keeps the hash; one mismatch in the overlap that
flips two bits; bitwise XOR; the hash of the text `CATTAGGA` for `m = 3`, `w = 2`, its windows, a
true occurrence and a false positive.

Closed checks, proved from the definitions: a prefix hash is a de Bruijn hash, and so is a hash
at `m = 0` whose fingerprints of other lengths are never compared; a reversed code and a
one-bit code of two-letter words are not. The codes of one-letter and two-letter words are
Hamming-aware with XOR (constants `1, 2` for both, and `2, 1` for one letter); the code of
two-letter words is not for constants `1, 1`; the projection `fun _ z => z` is Hamming-aware for
constants `2, 1` but not `1, 2`; operations that need differences longer or shorter than `w`
fail. The theorems are instantiated at the end.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.BisulfiteDeBruijnHash

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Assembly.KmerMapability

namespace Letters

/-- Adenine, letter `0`. -/
abbrev A : Fin 4 := 0
/-- Cytosine, letter `1`. -/
abbrev C : Fin 4 := 1
/-- Guanine, letter `2`. -/
abbrev G : Fin 4 := 2
/-- Thymine, letter `3`. -/
abbrev T : Fin 4 := 3

end Letters

open Letters

/-- The word `CATTAGG` (`m = 7`). -/
def wCATTAGG : List (Fin 4) := [C, A, T, T, A, G, G]

/-- The word `CATTCGG`: one mismatch against `CATTAGG`, at position 4. -/
def wCATTCGG : List (Fin 4) := [C, A, T, T, C, G, G]

/-- The text `CATTAGGA` (`n = 8`). -/
def tCATTAGGA : List (Fin 4) := [C, A, T, T, A, G, G, A]

-- The code identifies C with T (`false`) and G with A (`true`).
example : [A, C, G, T].map bsCode = [true, false, true, false] := by decide +kernel
example : bsEncode [G, A, T, T, A, C, A] = [true, true, false, false, true, false, true] := by
  decide +kernel

-- `m = 7`, `w = 3`: blocks `CAT` = 010, `TAG` = 011 and the last block `AGG` = 111.
example : bsHash 3 wCATTAGG = [true, true, false] := by decide +kernel
-- `m = 6`, `w = 3`: blocks `ACG` = 101 and `TTG` = 001, no overlap.
example : bsHash 3 [A, C, G, T, T, G] = [true, false, false] := by decide +kernel
-- `m = 7`, `w = 2`: three blocks and a last block overlapping the third.
example : bsHash 2 [T, G, C, A, T, G, C] = [true, true] := by decide +kernel
example : bsHash 2 [G, A, C, T, T, A, G] = [false, true] := by decide +kernel
-- `w = 1`: the parity of the code; `w = m`: the code itself; `w = 0`: the empty string.
example : bsHash 1 [A, C, G, T, T, G, C] = [true] := by decide +kernel
example : bsHash 3 [A, C, G] = bsEncode [A, C, G] := by decide +kernel
example : bsHash 0 [A, C, G] = [] := by decide +kernel

-- Converting C to T (position 0) and G to A (positions 5 and 6) keeps the hash.
example : bsHash 3 [T, A, T, T, A, A, A] = bsHash 3 wCATTAGG := by decide +kernel
-- One mismatch at position 4, which lies in two blocks, flips two bits.
example : bsHash 3 wCATTCGG = [false, false, false] := by decide +kernel
example : withinMismatches (bsHash 3 wCATTAGG) (bsHash 3 wCATTCGG) 2 = true ∧
    withinMismatches (bsHash 3 wCATTAGG) (bsHash 3 wCATTCGG) 1 = false := by
  decide +kernel

-- Bitwise XOR.
example : List.zipWith xor [true, true, false, false] [true, false, true, false] =
    [false, true, true, false] := by
  decide +kernel
-- Arguments of different lengths: the result is as long as the shorter one.
example : List.zipWith xor [true, false, true] [true] = [false] := by decide +kernel

-- The hash of `CATTAGGA` with `m = 3`, `w = 2`: fingerprints 11, 10, 01, 10, 00, 00.
example : (kmers 3 tCATTAGGA).map (bsHash 2) =
    [[true, true], [true, false], [false, true], [true, false], [false, false],
      [false, false]] := by
  decide +kernel
example : textHash 3 (bsHash 2) tCATTAGGA = [true, true, false, true, false, false, false] := by
  decide +kernel
example : kmers 2 (textHash 3 (bsHash 2) tCATTAGGA) = (kmers 3 tCATTAGGA).map (bsHash 2) := by
  decide +kernel
-- `TAG` occurs at offset 3, and so does its fingerprint; `GCC` does not occur, but its
-- fingerprint does (false positives at offsets 1 and 3).
example : occurrences [T, A, G] tCATTAGGA = [3] := by decide +kernel
example : occurrences (bsHash 2 [T, A, G]) (textHash 3 (bsHash 2) tCATTAGGA) = [1, 3] := by
  decide +kernel
example : occurrences [G, C, C] tCATTAGGA = [] := by decide +kernel
example : occurrences (bsHash 2 [G, C, C]) (textHash 3 (bsHash 2) tCATTAGGA) = [1, 3] := by
  decide +kernel

/-! ### de Bruijn hash functions -/

/-- The code of the first two letters. -/
def prefixCode (P : List (Fin 4)) : List Bool := bsEncode (P.take 2)

/-- The code read backwards. -/
def revCode (P : List (Fin 4)) : List Bool := (bsEncode P).reverse

/-- `[true]` on the empty word and `[true, false]` elsewhere. -/
def emptyOnly (P : List (Fin 4)) : List Bool := if P = [] then [true] else [true, false]

/-- **A prefix hash is a de Bruijn hash.** The code of the first two letters of a three-letter
word: overlapping words have overlapping fingerprints. -/
theorem isDeBruijnHash_prefixCode : IsDeBruijnHash 3 2 prefixCode := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, P⟩⟩⟩⟩) hP <;> simp_all [prefixCode, bsEncode]
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, P⟩⟩⟩⟩) (_ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', Q⟩⟩⟩⟩)
      hP hQ h <;> simp_all [prefixCode, bsEncode]

/-- **A reversed code is not a de Bruijn hash.** `AC` and `CC` overlap, but their reversed codes
`01` and `00` do not. -/
theorem not_isDeBruijnHash_revCode : ¬IsDeBruijnHash 2 2 revCode := by
  intro h
  have := h.tail_eq_dropLast [0, 1] [1, 1] rfl rfl rfl
  simp [revCode, bsEncode, bsCode] at this

/-- **Only words of length `m` count.** At `m = 0` only the empty word is constrained, so a hash
whose other fingerprints have length two is a de Bruijn hash from `0`-letter words to one bit. -/
theorem isDeBruijnHash_emptyOnly : IsDeBruijnHash 0 1 emptyOnly := by
  refine ⟨fun P hP => ?_, fun P Q hP hQ _ => ?_⟩
  · simp [List.length_eq_zero_iff.mp hP, emptyOnly]
  · simp [List.length_eq_zero_iff.mp hP, List.length_eq_zero_iff.mp hQ, emptyOnly]

/-- **Fingerprints must have length `w`.** The code of the first letter of a two-letter word
overlaps trivially, but it has one bit, not two. -/
theorem not_isDeBruijnHash_firstLetter : ¬IsDeBruijnHash 2 2 fun P => bsEncode (P.take 1) := by
  intro h
  have := h.length_eq [A, A] rfl
  simp [bsEncode] at this

/-! ### Hamming-aware hash functions -/

/-- Witness sets for one-letter words: the zero bit at `k = 0` and both one-bit strings
otherwise. -/
def oneBitSets (k : ℕ) : Finset (List Bool) := if k = 0 then {[false]} else {[false], [true]}

private theorem oneBitSets_length (k : ℕ) : ∀ z ∈ oneBitSets k, z.length = 1 := by
  intro z hz
  unfold oneBitSets at hz
  split at hz
  · rw [Finset.mem_singleton] at hz
    rw [hz]
    rfl
  · rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rfl

private theorem oneBitSets_incl (k : ℕ) (P P' : List (Fin 4)) (hP : P.length = 1)
    (hk : withinMismatches P P' k = true) :
    ∃ z ∈ oneBitSets k, bsEncode P' = List.zipWith xor (bsEncode P) z := by
  match P, hP with
  | [a], _ =>
    have hl : P'.length = 1 := by
      unfold withinMismatches at hk
      split at hk
      · simpa using ‹P'.length = [a].length›
      · exact absurd hk Bool.false_ne_true
    match P', hl with
    | [a'], _ =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · refine ⟨[false], by simp [oneBitSets], ?_⟩
        revert hk
        revert a a'
        decide
      · refine ⟨[bsCode a ^^ bsCode a'], ?_, ?_⟩
        · simp only [oneBitSets, hk0.ne', ↓reduceIte]
          cases bsCode a ^^ bsCode a' <;> simp
        · change [bsCode a'] = [bsCode a ^^ (bsCode a ^^ bsCode a')]
          cases bsCode a <;> cases bsCode a' <;> rfl

/-- **The one-letter code is Hamming-aware** with `|Z(k)| ≤ 2^k`. -/
theorem isHammingAware_oneLetter : IsHammingAware 1 1 bsEncode (List.zipWith xor) 1 2 := by
  refine ⟨oneBitSets, oneBitSets_length, fun k => ?_, oneBitSets_incl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · simp only [oneBitSets, hk.ne', ↓reduceIte, one_pow, mul_one, one_mul]
    rw [show ({[false], [true]} : Finset (List Bool)).card = 2 by decide]
    exact Nat.le_self_pow hk.ne' 2

/-- **The one-letter code is Hamming-aware with leading constant two**, `|Z(k)| ≤ 2`. -/
theorem isHammingAware_oneLetter_two : IsHammingAware 1 1 bsEncode (List.zipWith xor) 2 1 := by
  refine ⟨oneBitSets, oneBitSets_length, fun k => ?_, oneBitSets_incl⟩
  unfold oneBitSets
  split <;> simp only [one_pow, mul_one] <;> decide

/-- Witness sets for two-letter words: the zero string at `k = 0`, the strings with at most one
`true` at `k = 1`, and all four strings for `k ≥ 2`. -/
def twoBitSets (k : ℕ) : Finset (List Bool) :=
  if k = 0 then {[false, false]}
  else if k = 1 then {[false, false], [true, false], [false, true]}
  else {[false, false], [true, false], [false, true], [true, true]}

private theorem twoBitSets_length (k : ℕ) : ∀ z ∈ twoBitSets k, z.length = 2 := by
  intro z hz
  unfold twoBitSets at hz
  split_ifs at hz <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl <;> rfl

private theorem twoBitSets_incl (k : ℕ) (P P' : List (Fin 4)) (hP : P.length = 2)
    (hk : withinMismatches P P' k = true) :
    ∃ z ∈ twoBitSets k, bsEncode P' = List.zipWith xor (bsEncode P) z := by
  match P, hP with
  | [a, b], _ =>
    have hl : P'.length = 2 := by
      unfold withinMismatches at hk
      split at hk
      · simpa using ‹P'.length = [a, b].length›
      · exact absurd hk Bool.false_ne_true
    match P', hl with
    | [a', b'], _ =>
      refine ⟨[bsCode a ^^ bsCode a', bsCode b ^^ bsCode b'], ?_, ?_⟩
      · rcases k with _ | _ | k
        · simp only [twoBitSets, ↓reduceIte]
          revert hk
          revert a b a' b'
          decide +kernel
        · simp only [twoBitSets, ↓reduceIte]
          revert hk
          revert a b a' b'
          decide +kernel
        · simp only [twoBitSets, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
          cases bsCode a ^^ bsCode a' <;> cases bsCode b ^^ bsCode b' <;> decide
      · change [bsCode a', bsCode b'] =
          [bsCode a ^^ (bsCode a ^^ bsCode a'), bsCode b ^^ (bsCode b ^^ bsCode b')]
        cases bsCode a <;> cases bsCode a' <;> cases bsCode b <;> cases bsCode b' <;> rfl

/-- **The two-letter code is Hamming-aware** with `|Z(k)| ≤ 2^k 2^k`. -/
theorem isHammingAware_twoLetter : IsHammingAware 2 2 bsEncode (List.zipWith xor) 1 2 := by
  refine ⟨twoBitSets, twoBitSets_length, fun k => ?_, twoBitSets_incl⟩
  rcases k with _ | _ | k
  · decide
  · decide
  · simp only [twoBitSets, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte,
      one_mul]
    rw [show ({[false, false], [true, false], [false, true], [true, true]} :
      Finset (List Bool)).card = 4 by decide]
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ (k + 2) * 2 ^ (k + 2) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

/-- **A bound too small for two-letter words.** The code of two-letter words is not
Hamming-aware with `|Z(k)| ≤ 2^k`: the words within one mismatch of `CC` already have three
fingerprints, `00`, `10` and `01`. -/
theorem not_isHammingAware_twoLetter : ¬IsHammingAware 2 2 bsEncode (List.zipWith xor) 1 1 := by
  rintro ⟨Z, hlen, hcard, hincl⟩
  have key : ∀ P' : List (Fin 4), withinMismatches [1, 1] P' 1 = true →
      bsEncode P' ∈ Z 1 := by
    intro P' hP'
    obtain ⟨z, hz, e⟩ := hincl 1 [1, 1] P' rfl hP'
    have hl := hlen 1 z hz
    match z, hl with
    | [a, b], _ =>
      have : bsEncode P' = [a, b] := by rw [e]; simp [bsEncode, bsCode]
      rwa [this]
  have hsub : ({[false, false], [true, false], [false, true]} : Finset (List Bool)) ⊆ Z 1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact key [1, 1] (by decide)
    · exact key [0, 1] (by decide)
    · exact key [1, 0] (by decide)
  have h3 := (Finset.card_le_card hsub).trans (hcard 1)
  rw [show ({[false, false], [true, false], [false, true]} : Finset (List Bool)).card = 3 by
    decide] at h3
  omega

/-- An operation that only reads the length of its second argument. -/
def lengthOp (_x z : List Bool) : List Bool := if z.length = 2 then [true] else [false]

/-- **Differences must have length `w`.** With `lengthOp`, the constant fingerprint `[true]`
would need differences of length two, so it is not Hamming-aware for `w = 1`. -/
theorem not_isHammingAware_lengthOp :
    ¬IsHammingAware 1 1 (fun _ : List (Fin 4) => [true]) lengthOp 1 1 := by
  rintro ⟨Z, hlen, -, hincl⟩
  obtain ⟨z, hz, e⟩ := hincl 0 [0] [0] rfl (by decide)
  have hl := hlen 0 z hz
  simp [lengthOp, hl] at e

/-- An operation that only accepts the empty difference. -/
def emptyOp (_x z : List Bool) : List Bool := if z = [] then [true] else [false]

/-- **Differences must not be shorter than `w` either.** With `emptyOp`, the constant fingerprint
`[true]` would need the empty difference, so it is not Hamming-aware for `w = 1`. -/
theorem not_isHammingAware_emptyOp :
    ¬IsHammingAware 1 1 (fun _ : List (Fin 4) => [true]) emptyOp 1 1 := by
  rintro ⟨Z, hlen, -, hincl⟩
  obtain ⟨z, hz, e⟩ := hincl 0 [0] [0] rfl (by decide)
  have hl := hlen 0 z hz
  have hne : z ≠ [] := by
    rintro rfl
    simp at hl
  simp [emptyOp, hne] at e

/-- **An operation that returns its second argument.** With `fun _ z => z`, the witness set must
hold every fingerprint, so the one-letter code is Hamming-aware with `|Z(k)| ≤ 2`. -/
theorem isHammingAware_proj : IsHammingAware 1 1 bsEncode (fun _ z => z) 2 1 := by
  refine ⟨fun _ => {[false], [true]}, fun k z hz => ?_, fun k => ?_, fun k P P' hP hk => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rfl
  · simp only [one_pow, mul_one]
    decide
  · have hl : P'.length = 1 := by
      unfold withinMismatches at hk
      split at hk
      · simpa [hP] using ‹P'.length = P.length›
      · exact absurd hk Bool.false_ne_true
    match P', hl with
    | [a'], _ =>
      refine ⟨[bsCode a'], ?_, rfl⟩
      cases bsCode a' <;> simp

/-- **The projection needs two witnesses already at `k = 0`**, so the bound `|Z(k)| ≤ 2^k` fails
at `k = 0`. -/
theorem not_isHammingAware_proj : ¬IsHammingAware 1 1 bsEncode (fun _ z => z) 1 2 := by
  rintro ⟨Z, -, hcard, hincl⟩
  obtain ⟨z₁, hz₁, e₁⟩ := hincl 0 [A] [A] rfl (by decide)
  obtain ⟨z₂, hz₂, e₂⟩ := hincl 0 [C] [C] rfl (by decide)
  have h1 : z₁ = [true] := e₁.symm
  have h2 : z₂ = [false] := e₂.symm
  have hsub : ({[true], [false]} : Finset (List Bool)) ⊆ Z 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h1 ▸ hz₁
    · exact h2 ▸ hz₂
  have h3 := (Finset.card_le_card hsub).trans (hcard 0)
  rw [show ({[true], [false]} : Finset (List Bool)).card = 2 by decide] at h3
  simp at h3

/-- An operation that complements its first argument when the second has length two. -/
def flipOp (x z : List Bool) : List Bool := if z.length = 2 then x.map not else x

/-- **Differences of the wrong length do not count, for every `k`.** With `flipOp`, a mismatch
that changes the code needs a difference of length two, so the one-letter code is not
Hamming-aware with `flipOp` for `w = 1`. -/
theorem not_isHammingAware_flipOp : ¬IsHammingAware 1 1 bsEncode flipOp 1 2 := by
  rintro ⟨Z, hlen, -, hincl⟩
  obtain ⟨z, hz, e⟩ := hincl 1 [A] [C] rfl (by decide)
  have hl := hlen 1 z hz
  have hf : flipOp (bsEncode [A]) z = bsEncode [A] := by simp [flipOp, hl]
  rw [hf] at e
  exact absurd e (by decide)

/-! ### The theorems, instantiated -/

example : IsDeBruijnHash 7 3 (bsHash 3) := isDeBruijnHash_bsHash (by decide)

example : ∃ y : List Bool, y.length = 3 ∧
    kmerEdge y = (bsHash 2 [C, A, T], bsHash 2 [A, T, T]) :=
  ((isDeBruijnHash_iff_kmerEdge (m := 3) (by decide) _).mp
    (isDeBruijnHash_bsHash (by decide))).2 [C, A, T, T] rfl

example : (bsHash 3 wCATTAGG).length = 3 := length_bsHash (by decide)

example : IsHammingAware 7 3 (bsHash 3) (List.zipWith xor) 1 3 :=
  isHammingAware_bsHash (by decide) (by decide)

example : kmers 2 (textHash 3 (bsHash 2) tCATTAGGA) =
    (kmers 3 tCATTAGGA).map (bsHash 2) :=
  kmers_textHash (isDeBruijnHash_bsHash (by decide)) (by decide) (by decide)

example : (textHash 3 (bsHash 2) tCATTAGGA).length = 7 :=
  length_textHash (isDeBruijnHash_bsHash (by decide)) (by decide) (by decide)

example : ∃! H : List Bool, H.length = 7 ∧ kmers 2 H = (kmers 3 tCATTAGGA).map (bsHash 2) :=
  existsUnique_textHash (m := 3) (w := 2) (T := tCATTAGGA) (isDeBruijnHash_bsHash (by decide))
    (by decide) (by decide)

example : MatchAt (bsHash 2 [T, A, G]) (textHash 3 (bsHash 2) tCATTAGGA) 3 :=
  matchAt_textHash (isDeBruijnHash_bsHash (by decide)) (by decide) rfl (by decide)

example : withinMismatches (bsHash 3 wCATTAGG) (bsHash 3 wCATTCGG) 2 = true :=
  withinMismatches_bsHash (k := 1) (by decide) rfl (by decide)

example : bsHash 3 wCATTCGG ∈ hammingBall (bsHash 3 wCATTAGG) 2 :=
  bsHash_mem_hammingBall (k := 1) (by decide) rfl (by decide)

example : bsHash 3 [T, A, T, T, A, A, A] = bsHash 3 wCATTAGG :=
  bsHash_eq_of_bisulfite 3 rfl (by decide)

example : ∃ P T : List (Fin 4), P.length = 3 ∧
    MatchAt (bsHash 2 P) (textHash 3 (bsHash 2) T) 0 ∧ ¬MatchAt P T 0 :=
  exists_not_matchAt_bsHash (by decide) 2

end Cslib.Bioinformatics.Assembly.BisulfiteDeBruijnHash
