/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.KmerMapability
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bisulfite-aware de Bruijn hashing with Hamming control

Prezza, Vezzi, Käller and Policriti, *Fast, accurate, and lightweight analysis of BS-treated
reads with ERNE 2*, BMC Bioinformatics 17 (Suppl 4) (2016) 69,
doi:10.1186/s12859-016-0910-3, Methods, Definitions 1–4, Lemma 1 and Eq (1).

Words are lists. A hash `h : List α → List Bool` is read on words of length `m` and is meant to
return bit strings of length `w`. It is a *de Bruijn hash function* (`IsDeBruijnHash`) when
overlapping words (`P.tail = Q.dropLast`, that is `P[1..m-1] = Q[0..m-2]`) get overlapping
fingerprints; for `1 ≤ m`, equivalently, it maps every edge `kmerEdge x` of the order-`m`
de Bruijn graph to an edge of the order-`w` de Bruijn graph (`isDeBruijnHash_iff_kmerEdge`).
The hash of a text (`textHash`) spells the walk of the fingerprints of its `m`-mers, with
`DeBruijn.kmers` and `DeBruijn.spell`. Mismatches are counted by
`KmerMapability.withinMismatches`, and matches at an offset by `StringMatching.MatchAt`.

DNA letters are `Fin 4` in the order A, C, G, T, as elsewhere in `CSLibExt`. The bisulfite code
`bsCode` sends C and T to `0` (`false`) and G and A to `1` (`true`); `bsHash w P` is the XOR of the
codes of the length-`w` blocks `P[i w .. i w + w - 1]`, `i = 0, …, ⌈m/w⌉ - 2`, and of the last
block `P[m - w .. m - 1]`, which may overlap the one before it.

## Main results

* `kmers_textHash`, `length_textHash`, `existsUnique_textHash`: for a de Bruijn hash with
  `0 < w` and a text of length `n ≥ m`, `textHash` is the unique bit string of length
  `n - m + w` whose `w`-mers are the fingerprints of the `m`-mers of the text (Definition 2).
* `matchAt_textHash`: **pattern matching through hashes** (Lemma 1): for a de Bruijn hash with
  `0 < w`, an occurrence of a length-`m` word `P` at offset `i` gives an occurrence of `h P` at
  offset `i`; `exists_not_matchAt_bsHash` shows that the converse fails for the bisulfite hash
  (false positives) whenever `0 < m`.
* `isDeBruijnHash_iff_kmerEdge`: for `1 ≤ m`, de Bruijn hashes are the maps that send the edges
  of the order-`m` de Bruijn graph to edges of the order-`w` de Bruijn graph.
* `isDeBruijnHash_bsHash`, `bsHash_eq_of_bisulfite`: the bisulfite hash is a de Bruijn hash
  function for `w ≤ m`, and it is invariant under C-to-T and G-to-A substitutions.
* `withinMismatches_bsHash`, `bsHash_mem_hammingBall`: for words of length `m ≥ w`, `k`
  mismatches change at most `2 k` fingerprint bits, so a search with up to `k` mismatches only
  visits the radius-`2 k` Hamming ball around `bsHash w P`.
* `isHammingAware_bsHash`: for `0 < w ≤ m`, the bisulfite hash is Hamming-aware (Definition 3)
  with the bitwise XOR `xorBits` as operation and `|Z(k)| ≤ 3^k w^k`.

## Scope

Definition 3 asks for `|Z(k)| ∈ O(c^k w^k)` and for an operation `φ` computable in `O(w)` time.
`IsHammingAware m w h φ C c` takes `φ` as a parameter and fixes the constants: `|Z(k)| ≤
C c^k w^k` for every `k`. The running time of `φ` is not part of the predicate; the operation used
here, `xorBits`, is one Boolean operation per bit. The radius-`2 k` Hamming ball contains every
fingerprint at `k` mismatches, but it has `∑_{j ≤ 2k} C(w, j)` elements, which grows like
`w^{2k}`, so the witness set `Z(k)` of `isHammingAware_bsHash` is smaller: XORs of at most `k`
patterns of one or two bits, one for each mismatch. Not covered: the succinct index over
`textHash` and the dB-hash query time.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.BisulfiteDeBruijnHash

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Assembly.KmerMapability

variable {α : Type*}

/-! ### de Bruijn hash functions and the hash of a text -/

/-- **de Bruijn hash function.** A map `h` from words to bit strings is a de Bruijn hash
function from length-`m` words to length-`w` bit strings when it sends words of length `m` to bit
strings of length `w` and, for all words `P`, `Q` of length `m`, `P[1..m-1] = Q[0..m-2]`
(`P.tail = Q.dropLast`) implies `h(P)[1..w-1] = h(Q)[0..w-2]` (`(h P).tail = (h Q).dropLast`).

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 1.
https://doi.org/10.1186/s12859-016-0910-3 -/
structure IsDeBruijnHash (m w : ℕ) (h : List α → List Bool) : Prop where
  /-- Words of length `m` get fingerprints of length `w`. -/
  length_eq : ∀ P : List α, P.length = m → (h P).length = w
  /-- Overlapping words get overlapping fingerprints. -/
  tail_eq_dropLast : ∀ P Q : List α, P.length = m → Q.length = m → P.tail = Q.dropLast →
    (h P).tail = (h Q).dropLast

/-- **A de Bruijn hash maps de Bruijn edges to de Bruijn edges.** For `1 ≤ m`, a map `h`
sending length-`m` words to length-`w` bit strings is a de Bruijn hash function exactly when, for
every word `x` of length `m + 1`, the fingerprints of the endpoints of its de Bruijn edge
`kmerEdge x = (x.dropLast, x.tail)` are the endpoints `kmerEdge y` of a bit string `y` of length
`w + 1`, that is, an edge of the order-`w` de Bruijn graph.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 1 and the remark after it.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem isDeBruijnHash_iff_kmerEdge {m w : ℕ} (hm : 1 ≤ m) (h : List α → List Bool) :
    IsDeBruijnHash m w h ↔ (∀ P : List α, P.length = m → (h P).length = w) ∧
      ∀ x : List α, x.length = m + 1 →
        ∃ y : List Bool, y.length = w + 1 ∧ kmerEdge y = (h (kmerEdge x).1, h (kmerEdge x).2) := by
  constructor
  · intro hh
    refine ⟨hh.length_eq, fun x hx => ?_⟩
    have hP : x.dropLast.length = m := by simp [hx]
    have hQ : x.tail.length = m := by simp [hx]
    have ho := hh.tail_eq_dropLast _ _ hP hQ List.tail_dropLast
    refine ⟨(h x.dropLast).headD false :: h x.tail, by simp [hh.length_eq _ hQ], ?_⟩
    simp only [kmerEdge, List.tail_cons, Prod.mk.injEq, and_true]
    rcases hlx : h x.dropLast with _ | ⟨a, t⟩
    · have h0 : (h x.tail).length = 0 := by
        rw [hh.length_eq _ hQ, ← hh.length_eq _ hP, hlx, List.length_nil]
      rw [List.length_eq_zero_iff.mp h0]
      rfl
    · rw [hlx] at ho
      have hne : h x.tail ≠ [] := by
        intro he
        have h1 := hh.length_eq _ hQ
        have h2 := hh.length_eq _ hP
        rw [he] at h1
        rw [hlx] at h2
        simp at h1 h2
        omega
      simp only [List.headD_cons, List.dropLast_cons_of_ne_nil hne, ← ho, List.tail_cons]
  · rintro ⟨hlen, hedge⟩
    refine ⟨hlen, fun P Q hP hQ hPQ => ?_⟩
    obtain ⟨a, t, rfl⟩ : ∃ a t, P = a :: t := by
      cases P with
      | nil => simp at hP; omega
      | cons a t => exact ⟨a, t, rfl⟩
    have hx : (a :: Q).length = m + 1 := by simp [hQ]
    obtain ⟨y, -, hy⟩ := hedge (a :: Q) hx
    have hQne : Q ≠ [] := by
      intro he
      simp [he] at hQ
      omega
    simp only [List.tail_cons] at hPQ
    simp only [kmerEdge, List.dropLast_cons_of_ne_nil hQne, ← hPQ, List.tail_cons,
      Prod.mk.injEq] at hy
    rw [← hy.1, ← hy.2, List.tail_dropLast]

/-- **Hash of a text.** For a text `T` and a hash `h`, the fingerprints of the `m`-mers of
`T`, in order of position, spelled as a walk of the de Bruijn graph on bit strings: the first
fingerprint followed by the last bit of each later one.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 2.
https://doi.org/10.1186/s12859-016-0910-3 -/
def textHash (m : ℕ) (h : List α → List Bool) (T : List α) : List Bool :=
  spell ((kmers m T).map h)

private theorem length_of_mem_kmers {k : ℕ} {s w : List α} (hw : w ∈ kmers k s) :
    w.length = k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have hb := List.mem_range.mp hi
  simp only [List.length_take, List.length_drop]
  omega

private theorem length_kmers (k : ℕ) (s : List α) : (kmers k s).length = s.length + 1 - k := by
  simp [kmers]

private theorem getElem_kmers {k : ℕ} {s : List α} {i : ℕ} (hi : i < (kmers k s).length) :
    (kmers k s)[i] = (s.drop i).take k := by
  simp [kmers]

/-- Consecutive `m`-mers of a text overlap. -/
private theorem kmers_overlap (m : ℕ) (T : List α) :
    ∀ e ∈ (kmers m T).zip (kmers m T).tail, e.1.tail = e.2.dropLast := by
  intro e he
  have hz := zip_tail_kmers (m + 1) (by omega) T
  simp only [Nat.add_sub_cancel] at hz
  rw [hz] at he
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  exact List.tail_dropLast

/-- A nonempty walk of overlapping length-`w` words, `0 < w`, is the list of `w`-mers of the
string it spells, and that string has length `w + |W| - 1`. -/
private theorem kmers_spell {β : Type*} {w : ℕ} (hw : 0 < w) :
    ∀ W : List (List β), W ≠ [] → (∀ v ∈ W, v.length = w) →
      (∀ e ∈ W.zip W.tail, e.1.tail = e.2.dropLast) →
      kmers w (spell W) = W ∧ (spell W).length = w + W.length - 1
  | [], hne, _, _ => absurd rfl hne
  | [v], _, hl, _ => by
    have hv := hl v (by simp)
    simp only [spell, List.flatMap_nil, List.append_nil, List.length_singleton]
    exact ⟨kmers_exact w v hv, by omega⟩
  | v :: u :: T, _, hl, ho => by
    have hv := hl v (by simp)
    have hu := hl u (by simp)
    have ih := kmers_spell hw (u :: T) (by simp) (fun z hz => hl z (List.mem_cons_of_mem v hz))
      (fun e he => ho e (by simpa using Or.inr he))
    have hvu : v.tail = u.dropLast := ho (v, u) (by simp)
    obtain ⟨a, t, rfl⟩ : ∃ a t, v = a :: t := by
      cases v with
      | nil => simp at hv; omega
      | cons a t => exact ⟨a, t, rfl⟩
    simp only [List.tail_cons] at hvu
    subst hvu
    rw [spell_prepend]
    have hs : w ≤ (spell (u :: T)).length + 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [kmers_cons w a _ hs, ih.1]
      congr 1
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      rw [List.take_succ_cons]
      congr 1
      have hsp : spell (u :: T) = u ++ T.flatMap fun z => z.getLast?.toList := rfl
      rw [hsp, List.take_append_of_le_length (by omega), List.dropLast_eq_take, hu]
      rfl
    · simp only [List.length_cons, ih.2]
      omega

private theorem textHash_spec {m w : ℕ} {h : List α → List Bool} (hh : IsDeBruijnHash m w h)
    (hw : 0 < w) {T : List α} (hm : m ≤ T.length) :
    kmers w (textHash m h T) = (kmers m T).map h ∧
      (textHash m h T).length = T.length - m + w := by
  have hne : (kmers m T).map h ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [length_kmers] at this
    omega
  have hl : ∀ v ∈ (kmers m T).map h, v.length = w := by
    intro v hv
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hv
    exact hh.length_eq P (length_of_mem_kmers hP)
  have ho : ∀ e ∈ ((kmers m T).map h).zip ((kmers m T).map h).tail,
      e.1.tail = e.2.dropLast := by
    intro e he
    rw [← List.map_tail, List.zip_map] at he
    obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := List.mem_map.mp he
    exact hh.tail_eq_dropLast P Q (length_of_mem_kmers (List.of_mem_zip hPQ).1)
      (length_of_mem_kmers (List.mem_of_mem_tail (List.of_mem_zip hPQ).2))
      (kmers_overlap m T _ hPQ)
  obtain ⟨h1, h2⟩ := kmers_spell hw _ hne hl ho
  refine ⟨h1, ?_⟩
  rw [textHash, h2, List.length_map, length_kmers]
  omega

/-- **The windows of the hash of a text.** For a de Bruijn hash `h` with `0 < w` and a text
`T` of length at least `m`, the `w`-mers of `textHash m h T` are the fingerprints of the `m`-mers
of `T`, in order: `h(T)[i..i+w-1] = h(T[i..i+m-1])` for `0 ≤ i ≤ n - m`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 2.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem kmers_textHash {m w : ℕ} {h : List α → List Bool} (hh : IsDeBruijnHash m w h)
    (hw : 0 < w) {T : List α} (hm : m ≤ T.length) :
    kmers w (textHash m h T) = (kmers m T).map h :=
  (textHash_spec hh hw hm).1

/-- **Length of the hash of a text.** For a de Bruijn hash `h` with `0 < w` and a text `T` of
length `n ≥ m`, `textHash m h T` has length `n - m + w`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 2.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem length_textHash {m w : ℕ} {h : List α → List Bool} (hh : IsDeBruijnHash m w h)
    (hw : 0 < w) {T : List α} (hm : m ≤ T.length) :
    (textHash m h T).length = T.length - m + w :=
  (textHash_spec hh hw hm).2

/-- **The hash of a text is well defined.** For a de Bruijn hash `h` with `0 < w` and a text
`T` of length `n ≥ m`, there is exactly one bit string of length `n - m + w` whose `w`-mers are
the fingerprints of the `m`-mers of `T`; `textHash m h T` is that string.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 2.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem existsUnique_textHash {m w : ℕ} {h : List α → List Bool} (hh : IsDeBruijnHash m w h)
    (hw : 0 < w) {T : List α} (hm : m ≤ T.length) :
    ∃! H : List Bool, H.length = T.length - m + w ∧ kmers w H = (kmers m T).map h := by
  refine ⟨textHash m h T, ⟨length_textHash hh hw hm, kmers_textHash hh hw hm⟩, ?_⟩
  rintro H ⟨hlen, hk⟩
  have hsp := spell_kmers (w + 1) (by omega) H (by simp only [Nat.add_sub_cancel]; omega)
  simp only [Nat.add_sub_cancel] at hsp
  rw [← hsp, hk]
  rfl

/-- **Pattern matching through hashes.** Let `h` be a de Bruijn hash with `0 < w`. If a word
`P` of length `m` matches a text `T` at offset `i`, then `h P` matches `textHash m h T` at
offset `i`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Lemma 1.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem matchAt_textHash {m w : ℕ} {h : List α → List Bool} (hh : IsDeBruijnHash m w h)
    (hw : 0 < w) {P T : List α} {i : ℕ} (hP : P.length = m) (hPT : MatchAt P T i) :
    MatchAt (h P) (textHash m h T) i := by
  obtain ⟨hi, hpre⟩ := hPT
  have hlen := hpre.length_le
  simp only [List.length_drop] at hlen
  have hm : m ≤ T.length := by omega
  have hwin : (T.drop i).take m = P := by
    rw [← hP]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  have hik : i < (kmers m T).length := by rw [length_kmers]; omega
  have hk := kmers_textHash hh hw hm
  have hlt : i < (kmers w (textHash m h T)).length := by rw [hk, List.length_map]; exact hik
  have he : (kmers w (textHash m h T))[i] = h P := by
    simp only [hk, List.getElem_map, getElem_kmers, hwin]
  rw [getElem_kmers] at he
  refine ⟨?_, ?_⟩
  · rw [length_textHash hh hw hm]
    omega
  · rw [← he]
    exact List.take_prefix _ _

/-! ### Hamming-aware hash functions -/

/-- **Bitwise XOR of bit strings.** Bit `i` of `xorBits x y` is `x[i] ⊕ y[i]`; the result is
as long as the shorter argument.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "Definitions".
https://doi.org/10.1186/s12859-016-0910-3 -/
def xorBits (x y : List Bool) : List Bool := List.zipWith xor x y

/-- **Hamming-aware hash, with explicit constants.** A map `h` from words to bit strings is
Hamming-aware for length-`m` words and length-`w` fingerprints, with operation `φ` and constants
`C` and `c`, when there are sets `Z k` of bit strings of length `w` with `|Z k| ≤ C c^k w^k` such
that for every word `P` of length `m` and every `P'` at Hamming distance at most `k` from `P`
(`withinMismatches P P' k`), `h P' = φ (h P) z` for some `z ∈ Z k`, that is,
`{h P' : d_H(P, P') ≤ k} ⊆ h(P) φ Z(k)`. The running time of `φ` (`O(w)` in the source) is not
part of this predicate.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Definition 3 and Eq (1).
https://doi.org/10.1186/s12859-016-0910-3 -/
def IsHammingAware [DecidableEq α] (m w : ℕ) (h : List α → List Bool)
    (φ : List Bool → List Bool → List Bool) (C c : ℕ) : Prop :=
  ∃ Z : ℕ → Finset (List Bool), (∀ k, ∀ z ∈ Z k, z.length = w) ∧
    (∀ k, (Z k).card ≤ C * c ^ k * w ^ k) ∧
    ∀ (k : ℕ) (P P' : List α), P.length = m → withinMismatches P P' k = true →
      ∃ z ∈ Z k, h P' = φ (h P) z

/-! ### The bisulfite hash -/

/-- **Bisulfite code of a DNA letter.** Letters are `Fin 4` in the order A, C, G, T; the code is
`α(C) = α(T) = 0` and `α(G) = α(A) = 1`, with `false` for `0` and `true` for `1`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function".
https://doi.org/10.1186/s12859-016-0910-3 -/
def bsCode (a : Fin 4) : Bool := decide (a = 0) || decide (a = 2)

/-- **Bisulfite code of a word.** The bisulfite code applied letter by letter: the bits of the
binary number `α(P)`, most significant bit first.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function".
https://doi.org/10.1186/s12859-016-0910-3 -/
def bsEncode (P : List (Fin 4)) : List Bool := P.map bsCode

/-- **Bisulfite-aware de Bruijn hash.** For a word `P` of length `m` and `w ≤ m`, the XOR of
the codes of the blocks `P[i w .. i w + w - 1]` for `i = 0, …, ⌈m/w⌉ - 2` and of the code of the
last `w` letters `P[m - w .. m - 1]`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function", Definition 4.
https://doi.org/10.1186/s12859-016-0910-3 -/
def bsHash (w : ℕ) (P : List (Fin 4)) : List Bool :=
  ((List.range (P.length ⌈/⌉ w - 1)).map fun i => bsEncode ((P.drop (i * w)).take w)).foldr
    xorBits (bsEncode (P.drop (P.length - w)))

/-- An XOR of the values of `f` along a list, starting from `x`. -/
private def xorFold (L : List ℕ) (f : ℕ → Bool) (x : Bool) : Bool :=
  L.foldr (fun i acc => f i ^^ acc) x

private theorem xorFold_xor (L : List ℕ) (f g : ℕ → Bool) (x y : Bool) :
    (xorFold L f x ^^ xorFold L g y) = xorFold L (fun i => f i ^^ g i) (x ^^ y) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [xorFold, List.foldr_cons] at ih ⊢
    rw [← ih]
    cases f a <;> cases g a <;> cases List.foldr (fun i acc => f i ^^ acc) x L <;>
      cases List.foldr (fun i acc => g i ^^ acc) y L <;> rfl

private theorem xorFold_congr {L : List ℕ} {f g : ℕ → Bool} {x y : Bool}
    (hfg : ∀ i ∈ L, f i = g i) (hxy : x = y) : xorFold L f x = xorFold L g y := by
  induction L with
  | nil => exact hxy
  | cons a L ih =>
    simp only [xorFold, List.foldr_cons] at ih ⊢
    rw [hfg a (by simp), ih fun i hi => hfg i (by simp [hi])]

private theorem xorFold_init (L : List ℕ) (f : ℕ → Bool) (x : Bool) :
    xorFold L f x = (xorFold L f false ^^ x) := by
  induction L with
  | nil => simp [xorFold]
  | cons a L ih =>
    simp only [xorFold, List.foldr_cons] at ih ⊢
    rw [ih, Bool.xor_assoc]

private theorem xorFold_eq_true {L : List ℕ} {f : ℕ → Bool} {x : Bool}
    (h : xorFold L f x = true) : (∃ i ∈ L, f i = true) ∨ x = true := by
  induction L with
  | nil => exact Or.inr h
  | cons a L ih =>
    simp only [xorFold, List.foldr_cons] at h ih
    cases hfa : f a
    · rw [hfa, Bool.false_xor] at h
      rcases ih h with ⟨i, hi, hfi⟩ | hx
      · exact Or.inl ⟨i, by simp [hi], hfi⟩
      · exact Or.inr hx
    · exact Or.inl ⟨a, by simp, hfa⟩

private theorem xorFold_false {L : List ℕ} {f : ℕ → Bool} {x : Bool}
    (h : ∀ i ∈ L, f i = false) : xorFold L f x = x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [xorFold, List.foldr_cons] at ih ⊢
    rw [h a (by simp), Bool.false_xor, ih fun i hi => h i (by simp [hi])]

/-- Bit `b` of the bisulfite hash: the XOR of bit `i w + b` of the code for `i < ⌈m/w⌉ - 1` and
bit `m - w + b`. -/
private def bit (w : ℕ) (s : List Bool) (b : ℕ) : Bool :=
  xorFold (List.range (s.length ⌈/⌉ w - 1)) (fun i => s.getD (i * w + b) false)
    (s.getD (s.length - w + b) false)

/-- `⌈m/w⌉` brackets `m`: `(⌈m/w⌉ - 1) w < m ≤ ⌈m/w⌉ w` for `0 < w` and `0 < m`. -/
private theorem ceilDiv_bounds {m w : ℕ} (hw : 0 < w) (hm : 0 < m) :
    (m ⌈/⌉ w - 1) * w < m ∧ m ≤ (m ⌈/⌉ w) * w := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have h1 := Nat.div_add_mod (m + w - 1) w
  have h2 := Nat.mod_lt (m + w - 1) hw
  rw [Nat.sub_one_mul, Nat.mul_comm ((m + w - 1) / w) w]
  constructor <;> omega

private theorem getD_of_lt {l : List Bool} {b : ℕ} (hb : b < l.length) :
    l.getD b false = l[b] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]

private theorem getD_xorBits {x y : List Bool} {b : ℕ} (hx : b < x.length) (hy : b < y.length) :
    (xorBits x y).getD b false = (x.getD b false ^^ y.getD b false) := by
  rw [getD_of_lt (by simp [xorBits]; omega), getD_of_lt hx, getD_of_lt hy]
  simp [xorBits]

private theorem foldr_xorBits {L : List (List Bool)} {init : List Bool} {w : ℕ}
    (hL : ∀ l ∈ L, l.length = w) (hi : init.length = w) :
    (L.foldr xorBits init).length = w ∧ ∀ b < w, (L.foldr xorBits init).getD b false =
      L.foldr (fun l acc => l.getD b false ^^ acc) (init.getD b false) := by
  induction L with
  | nil => exact ⟨hi, fun _ _ => rfl⟩
  | cons l L ih =>
    obtain ⟨ih1, ih2⟩ := ih fun z hz => hL z (by simp [hz])
    have hl := hL l (by simp)
    refine ⟨?_, fun b hb => ?_⟩
    · simp [xorBits, ih1, hl]
    · simp only [List.foldr_cons]
      rw [getD_xorBits (by omega) (by omega), ih2 b hb]

private theorem getD_bsEncode_block (P : List (Fin 4)) {a w b : ℕ} (hb : b < w) :
    (bsEncode ((P.drop a).take w)).getD b false = (bsEncode P).getD (a + b) false := by
  simp only [bsEncode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
    List.getElem?_drop, hb, ↓reduceIte]

private theorem getD_bsEncode_drop (P : List (Fin 4)) (a b : ℕ) :
    (bsEncode (P.drop a)).getD b false = (bsEncode P).getD (a + b) false := by
  simp only [bsEncode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]

/-- The bisulfite hash has length `w` and its bits are given by `bit`. -/
private theorem bsHash_spec {w : ℕ} {P : List (Fin 4)} (hw : w ≤ P.length) :
    (bsHash w P).length = w ∧ ∀ b < w, (bsHash w P).getD b false = bit w (bsEncode P) b := by
  have hblocks : ∀ l ∈ (List.range (P.length ⌈/⌉ w - 1)).map
      (fun i => bsEncode ((P.drop (i * w)).take w)), l.length = w := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' := List.mem_range.mp hi
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp [bsEncode]
    · have hm : 0 < P.length := by omega
      have hb := (ceilDiv_bounds hw0 hm).1
      have : (i + 1) * w ≤ (P.length ⌈/⌉ w - 1) * w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      simp only [bsEncode, List.length_map, List.length_take, List.length_drop]
      omega
  have hinit : (bsEncode (P.drop (P.length - w))).length = w := by
    simp only [bsEncode, List.length_map, List.length_drop]
    omega
  obtain ⟨h1, h2⟩ := foldr_xorBits hblocks hinit
  refine ⟨h1, fun b hb => ?_⟩
  have hl : (bsEncode P).length = P.length := by simp [bsEncode]
  rw [bsHash, h2 b hb, List.foldr_map, bit, hl]
  simp only [getD_bsEncode_block P hb, getD_bsEncode_drop]
  rfl

/-- Two lists of the same length are equal when their entries agree (read with `getD`). -/
private theorem ext_getD {x y : List Bool} (hl : x.length = y.length)
    (h : ∀ b < x.length, x.getD b false = y.getD b false) : x = y := by
  apply List.ext_getElem hl
  intro b hb hb'
  have := h b hb
  rwa [getD_of_lt hb, getD_of_lt hb'] at this

/-- **The bisulfite hash has `w` bits.** For `w ≤ |P|`, the bisulfite hash of `P` is a bit
string of length `w`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function", Definition 4.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem length_bsHash {w : ℕ} {P : List (Fin 4)} (hw : w ≤ P.length) :
    (bsHash w P).length = w :=
  (bsHash_spec hw).1

/-- The bisulfite hash only depends on the bisulfite code of the word. -/
private theorem bsHash_congr {w : ℕ} {P P' : List (Fin 4)} (h : bsEncode P = bsEncode P') :
    bsHash w P = bsHash w P' := by
  have hl : P.length = P'.length := by
    simpa [bsEncode] using congrArg List.length h
  have hblock : ∀ a, bsEncode ((P.drop a).take w) = bsEncode ((P'.drop a).take w) := by
    intro a
    simp only [bsEncode, List.map_take, List.map_drop] at h ⊢
    rw [h]
  have hlast : bsEncode (P.drop (P.length - w)) = bsEncode (P'.drop (P'.length - w)) := by
    simp only [bsEncode, List.map_drop] at h ⊢
    rw [h, hl]
  unfold bsHash
  rw [hlast]
  simp only [hblock, hl]

/-- **The bisulfite hash is invariant under bisulfite conversions.** If `P'` is obtained from
`P` by changing some C (`1`) to T (`3`) and some G (`2`) to A (`0`), then `P` and `P'` have the
same bisulfite hash, so one index serves both converted strands.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function".
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem bsHash_eq_of_bisulfite (w : ℕ) {P P' : List (Fin 4)} (hl : P'.length = P.length)
    (hc : ∀ (i : ℕ) (hi : i < P.length), P'[i] = P[i] ∨ (P[i] = 1 ∧ P'[i] = 3) ∨
      (P[i] = 2 ∧ P'[i] = 0)) :
    bsHash w P' = bsHash w P := by
  apply bsHash_congr
  apply List.ext_getElem (by simp [bsEncode, hl])
  intro i hi hi'
  simp only [bsEncode, List.length_map] at hi hi'
  simp only [bsEncode, List.getElem_map]
  rcases hc i hi' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl

/-- **The bisulfite hash is a de Bruijn hash function.** For `w ≤ m`, `bsHash w` sends words of
length `m` to bit strings of length `w`, and overlapping words get overlapping fingerprints.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem isDeBruijnHash_bsHash {m w : ℕ} (hwm : w ≤ m) : IsDeBruijnHash m w (bsHash w) := by
  refine ⟨fun P hP => length_bsHash (by omega), fun P Q hP hQ hPQ => ?_⟩
  have hsP := bsHash_spec (w := w) (P := P) (by omega)
  have hsQ := bsHash_spec (w := w) (P := Q) (by omega)
  -- the codes of `P` shifted by one agree with those of `Q`
  have hcode : ∀ j, j + 1 < m → (bsEncode P).getD (j + 1) false = (bsEncode Q).getD j false := by
    intro j hj
    have h1 : P.tail[j]? = Q.dropLast[j]? := by rw [hPQ]
    have hj' : j < Q.length - 1 := by omega
    simp only [List.getElem?_tail, List.getElem?_dropLast, hj', ↓reduceIte] at h1
    simp only [bsEncode, List.getD_eq_getElem?_getD, List.getElem?_map, h1]
  apply ext_getD (by simp [hsP.1, hsQ.1])
  intro b hb
  simp only [List.length_tail, hsP.1] at hb
  have e1 : (bsHash w P).tail.getD b false = (bsHash w P).getD (b + 1) false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_tail]
  have hbw : b < (bsHash w Q).length - 1 := by rw [hsQ.1]; omega
  have e2 : (bsHash w Q).dropLast.getD b false = (bsHash w Q).getD b false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast, hbw, ↓reduceIte]
  rw [e1, e2, hsP.2 (b + 1) (by omega), hsQ.2 b (by omega)]
  have hlP : (bsEncode P).length = m := by simp [bsEncode, hP]
  have hlQ : (bsEncode Q).length = m := by simp [bsEncode, hQ]
  have hm : 0 < m := by omega
  have hw : 0 < w := by omega
  have hq := (ceilDiv_bounds hw hm).1
  unfold bit
  rw [hlP, hlQ]
  apply xorFold_congr
  · intro i hi
    have hi' := List.mem_range.mp hi
    have : (i + 1) * w ≤ (m ⌈/⌉ w - 1) * w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    rw [show i * w + (b + 1) = (i * w + b) + 1 by omega]
    exact hcode _ (by omega)
  · rw [show m - w + (b + 1) = (m - w + b) + 1 by omega]
    exact hcode _ (by omega)

/-! ### Mismatches -/

private theorem hammingDist_get_eq {β : Type*} [DecidableEq β] (s t : List β)
    (f : Fin s.length → β) (hf : ∀ i : Fin s.length, t[i.val]? = f i) :
    hammingDist s.get f = ((Finset.range s.length).filter fun j => s[j]? ≠ t[j]?).card := by
  change (Finset.univ.filter fun i : Fin s.length => s.get i ≠ f i).card = _
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.isLt, ?_⟩
    rw [List.getElem?_eq_getElem i.isLt, hf i]
    simpa using hi
  · rintro ⟨hj, hne⟩
    refine ⟨⟨j, hj⟩, ?_, rfl⟩
    rw [List.getElem?_eq_getElem hj, hf ⟨j, hj⟩] at hne
    simpa using hne

/-- `withinMismatches` as a count of differing positions. -/
private theorem withinMismatches_iff {β : Type*} [DecidableEq β] {s t : List β} {k : ℕ} :
    withinMismatches s t k = true ↔
      t.length = s.length ∧ ((Finset.range s.length).filter fun j => s[j]? ≠ t[j]?).card ≤ k := by
  unfold withinMismatches
  split
  · rename_i hl
    rw [decide_eq_true_iff, hammingDist_get_eq s t _ (fun i => by simp)]
    exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
  · rename_i hl
    simp [hl]

private theorem bit_xor {w : ℕ} {s s' : List Bool} (hl : s'.length = s.length) (b : ℕ) :
    (bit w s b ^^ bit w s' b) = xorFold (List.range (s.length ⌈/⌉ w - 1))
      (fun i => s.getD (i * w + b) false ^^ s'.getD (i * w + b) false)
      (s.getD (s.length - w + b) false ^^ s'.getD (s.length - w + b) false) := by
  unfold bit
  rw [hl, xorFold_xor]

/-- Positions where the bisulfite codes of two words of the same length differ are positions
where the letters differ. -/
private theorem code_ne {P P' : List (Fin 4)} (hl : P'.length = P.length) {j : ℕ}
    (h : ((bsEncode P).getD j false ^^ (bsEncode P').getD j false) = true) :
    j < P.length ∧ P[j]? ≠ P'[j]? := by
  have hne : P[j]? ≠ P'[j]? := by
    intro he
    simp only [bsEncode, List.getD_eq_getElem?_getD, List.getElem?_map, he,
      Bool.xor_self] at h
    exact Bool.false_ne_true h
  refine ⟨?_, hne⟩
  by_contra hj
  exact hne (by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])

/-- An upper-region term of the change: only block `⌈m/w⌉ - 2` meets the last `w` positions, at
bit offsets `b ≥ r` with `r = m - (⌈m/w⌉ - 1) w`. -/
private theorem xorFold_upper {m w : ℕ} (hw : 0 < w) (hwm : w ≤ m) (d : ℕ → Bool) {b : ℕ}
    (hb : b < w) :
    xorFold (List.range (m ⌈/⌉ w - 1)) (fun i => decide ¬(i * w + b < m - w) && d (i * w + b))
        false =
      (decide (m - (m ⌈/⌉ w - 1) * w ≤ b) && d (m - w + (b - (m - (m ⌈/⌉ w - 1) * w)))) := by
  obtain ⟨h1, h2⟩ := ceilDiv_bounds hw (by omega : 0 < m)
  generalize m ⌈/⌉ w = q at *
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have hq0 : q - 1 = 0 := by omega
    have hmw : q * w ≤ 1 * w := Nat.mul_le_mul_right _ (by omega)
    have hnot : ¬(m ≤ b) := by omega
    rw [hq0]
    simp [xorFold, hnot]
  · obtain ⟨p, hp⟩ : ∃ p, q - 1 = p + 1 := ⟨q - 2, by omega⟩
    have hA : (q - 1) * w = p * w + w := by rw [hp, Nat.succ_mul]
    rw [hA] at h1 ⊢
    have hlow : ∀ i ∈ List.range p,
        (decide ¬(i * w + b < m - w) && d (i * w + b)) = false := by
      intro i hi
      have hi' := List.mem_range.mp hi
      have : (i + 1) * w ≤ p * w := Nat.mul_le_mul_right _ hi'
      rw [Nat.succ_mul] at this
      have hlt : i * w + b < m - w := by omega
      simp [hlt]
    rw [hp, List.range_succ]
    unfold xorFold
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, Bool.xor_false]
    rw [show List.foldr (fun i acc => (decide ¬(i * w + b < m - w) && d (i * w + b)) ^^ acc)
        (decide ¬(p * w + b < m - w) && d (p * w + b)) (List.range p) =
        xorFold (List.range p) (fun i => decide ¬(i * w + b < m - w) && d (i * w + b))
          (decide ¬(p * w + b < m - w) && d (p * w + b)) from rfl, xorFold_false hlow]
    by_cases hr : m - (p * w + w) ≤ b
    · have hc : ¬(p * w + b < m - w) := by omega
      have he : m - w + (b - (m - (p * w + w))) = p * w + b := by omega
      simp [hc, hr, he]
    · have hc : p * w + b < m - w := by omega
      simp [hc, hr]

/-- **Mismatches move the bisulfite hash by at most twice as many bits.** For `w ≤ m`, if `P`
has length `m` and `P'` differs from `P` in at most `k` positions, then `bsHash w P'` differs from
`bsHash w P` in at most `2 k` bits.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem withinMismatches_bsHash {m w k : ℕ} (hwm : w ≤ m) {P P' : List (Fin 4)}
    (hP : P.length = m) (hk : withinMismatches P P' k = true) :
    withinMismatches (bsHash w P) (bsHash w P') (2 * k) = true := by
  obtain ⟨hl, hcard⟩ := withinMismatches_iff.mp hk
  have hsP := bsHash_spec (w := w) (P := P) (by omega)
  have hsP' := bsHash_spec (w := w) (P := P') (by omega)
  rw [withinMismatches_iff, hsP.1, hsP'.1]
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  set s := bsEncode P with hs
  set s' := bsEncode P' with hs'
  have hls : s.length = m := by simp [hs, bsEncode, hP]
  have hls' : s'.length = s.length := by simp [hs, hs', bsEncode, hl]
  let d : ℕ → Bool := fun j => s.getD j false ^^ s'.getD j false
  let D := (Finset.range m).filter fun j => d j = true
  have hD : D.card ≤ k := by
    refine le_trans (Finset.card_le_card ?_) hcard
    intro j hj
    obtain ⟨hjm, hj⟩ := Finset.mem_filter.mp hj
    obtain ⟨-, hne⟩ := code_ne hl hj
    simp only [Finset.mem_filter, Finset.mem_range, hP]
    exact ⟨Finset.mem_range.mp hjm, hne⟩
  have hsub : ((Finset.range w).filter fun b => (bsHash w P)[b]? ≠ (bsHash w P')[b]?) ⊆
      D.image (· % w) ∪ D.image (· - (m - w)) := by
    intro b hb
    obtain ⟨hbw, hne⟩ := Finset.mem_filter.mp hb
    have hbw := Finset.mem_range.mp hbw
    have hne' : (bit w s b ^^ bit w s' b) = true := by
      rw [← hsP.2 b hbw, ← hsP'.2 b hbw]
      rw [List.getElem?_eq_getElem (by omega : b < (bsHash w P).length),
        List.getElem?_eq_getElem (by omega : b < (bsHash w P').length)] at hne
      rw [getD_of_lt (by omega), getD_of_lt (by omega)]
      simpa using hne
    rw [bit_xor hls'] at hne'
    rcases xorFold_eq_true hne' with ⟨i, -, hi⟩ | hlast
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i * w + b, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := (code_ne hl hi).1; omega), hi⟩
      · simp [Nat.mul_comm i w, Nat.mod_eq_of_lt hbw]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s.length - w + b, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := (code_ne hl hlast).1; omega), hlast⟩
      · simp only [hls]
        omega
  calc _ ≤ (D.image (· % w) ∪ D.image (· - (m - w))).card := Finset.card_le_card hsub
    _ ≤ (D.image (· % w)).card + (D.image (· - (m - w))).card := Finset.card_union_le _ _
    _ ≤ D.card + D.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 * k := by omega

/-- **A `k`-mismatch search only visits the radius-`2 k` ball.** For `w ≤ m`, a word `P` of
length `m` and a word `P'` with at most `k` mismatches against `P`, the fingerprint `bsHash w P'`
lies in the radius-`2 k` Hamming ball around `bsHash w P`.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem bsHash_mem_hammingBall {m w k : ℕ} (hwm : w ≤ m) {P P' : List (Fin 4)}
    (hP : P.length = m) (hk : withinMismatches P P' k = true) :
    bsHash w P' ∈ hammingBall (bsHash w P) (2 * k) :=
  mem_hammingBall.mpr (withinMismatches_bsHash hwm hP hk)

/-- The fingerprint change for a pair `(u, v)` of bit strings of length `w`: bit `b` is
`u b ⊕ v b ⊕ v (b - r)`, the last term only for `b ≥ r = m - (⌈m/w⌉ - 1) w`. -/
private def change (m w : ℕ) (x : Fin w ⊕ Fin w → Bool) : List Bool :=
  List.ofFn fun b : Fin w => x (.inl b) ^^ x (.inr b) ^^
    (decide (m - (m ⌈/⌉ w - 1) * w ≤ b.val) &&
      x (.inr ⟨b.val - (m - (m ⌈/⌉ w - 1) * w), lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩))

private theorem sum_choose_le (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), n.choose i ≤ (n + 1) ^ k := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_pow, mul_one]
  calc n.choose i ≤ n ^ i := Nat.choose_le_pow n i
    _ ≤ n ^ i * k.choose i := Nat.le_mul_of_pos_right _ (Nat.choose_pos hik)

/-- **The bisulfite hash is Hamming-aware.** For `0 < w ≤ m`, `bsHash w` is Hamming-aware on
words of length `m` with the bitwise XOR `xorBits` as operation and `|Z(k)| ≤ 3^k w^k`; each
`Z(k)` is made of XORs of at most `k` patterns of one or two bits, one for each mismatch.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem isHammingAware_bsHash {m w : ℕ} (hw : 0 < w) (hwm : w ≤ m) :
    IsHammingAware m w (bsHash w) xorBits 1 3 := by
  refine ⟨fun k => (Hamming.ball (fun _ => false) k).image (change m w), ?_, ?_, ?_⟩
  · intro k z hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
    simp [change]
  · intro k
    calc _ ≤ (Hamming.ball (fun _ : Fin w ⊕ Fin w => false) k).card := Finset.card_image_le
      _ = ∑ i ∈ Finset.range (k + 1), (2 * w).choose i := by
        rw [Hamming.card_ball]
        simp [Fintype.card_sum, two_mul]
      _ ≤ (2 * w + 1) ^ k := sum_choose_le _ _
      _ ≤ (3 * w) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 1 * 3 ^ k * w ^ k := by rw [mul_pow, one_mul]
  · intro k P P' hP hk
    obtain ⟨hl, hcard⟩ := withinMismatches_iff.mp hk
    have hsP := bsHash_spec (w := w) (P := P) (by omega)
    have hsP' := bsHash_spec (w := w) (P := P') (by omega)
    set s := bsEncode P with hs
    set s' := bsEncode P' with hs'
    have hls : s.length = m := by simp [hs, bsEncode, hP]
    have hls' : s'.length = s.length := by simp [hs, hs', bsEncode, hl]
    let d : ℕ → Bool := fun j => s.getD j false ^^ s'.getD j false
    let D := (Finset.range m).filter fun j => d j = true
    have hD : D.card ≤ k := by
      refine le_trans (Finset.card_le_card ?_) hcard
      intro j hj
      obtain ⟨hjm, hj⟩ := Finset.mem_filter.mp hj
      obtain ⟨-, hne⟩ := code_ne hl hj
      simp only [Finset.mem_filter, Finset.mem_range, hP]
      exact ⟨Finset.mem_range.mp hjm, hne⟩
    let u : Fin w → Bool := fun b =>
      xorFold (List.range (m ⌈/⌉ w - 1)) (fun i => decide (i * w + b < m - w) && d (i * w + b))
        false
    let x : Fin w ⊕ Fin w → Bool := Sum.elim u fun t => d (m - w + t)
    refine ⟨change m w x, Finset.mem_image.mpr ⟨x, ?_, rfl⟩, ?_⟩
    · -- the pair `(u, v)` has at most `k` ones
      rw [Hamming.mem_ball]
      have hA : (Finset.univ.filter fun b : Fin w => u b = true).card ≤
          (D.filter fun j => j < m - w).card := by
        refine le_trans (Finset.card_le_card ?_)
          (Finset.card_image_le (f := fun j => (⟨j % w, Nat.mod_lt _ hw⟩ : Fin w)))
        intro b hb
        have hub := (Finset.mem_filter.mp hb).2
        rcases xorFold_eq_true hub with ⟨i, -, hi⟩ | hf
        · rw [Bool.and_eq_true, decide_eq_true_iff] at hi
          refine Finset.mem_image.mpr ⟨i * w + b, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi.2⟩, hi.1⟩, ?_⟩
          ext
          simp [Nat.mul_comm i w, Nat.mod_eq_of_lt b.isLt]
        · exact absurd hf Bool.false_ne_true
      have hB : (Finset.univ.filter fun t : Fin w => d (m - w + t) = true).card ≤
          (D.filter fun j => ¬(j < m - w)).card := by
        apply Finset.card_le_card_of_injOn (fun t : Fin w => m - w + t.val)
        · intro t ht
          have ht' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
          rw [Finset.mem_coe, Finset.mem_filter]
          have htw := t.isLt
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ht'⟩, ?_⟩ <;> simp only <;> omega
        · intro t₁ _ t₂ _ h
          ext
          simp only at h
          omega
      have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun j => j < m - w)
      have hx : (Finset.univ.filter fun σ : Fin w ⊕ Fin w => false ≠ x σ) ⊆
          (Finset.univ.filter fun b : Fin w => u b = true).map Function.Embedding.inl ∪
            (Finset.univ.filter fun t : Fin w => d (m - w + t) = true).map
              Function.Embedding.inr := by
        intro σ hσ
        have hσ' := (Finset.mem_filter.mp hσ).2
        rcases σ with b | t
        · refine Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
          have hxb : x (Sum.inl b) = u b := rfl
          revert hσ'
          rw [hxb]
          cases u b <;> simp
        · refine Finset.mem_union_right _ (Finset.mem_map.mpr
            ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
          have hxt : x (Sum.inr t) = d (m - w + t) := rfl
          revert hσ'
          rw [hxt]
          cases d (m - w + t) <;> simp
      change (Finset.univ.filter fun σ : Fin w ⊕ Fin w => false ≠ x σ).card ≤ k
      calc _ ≤ _ := Finset.card_le_card hx
        _ ≤ _ := Finset.card_union_le _ _
        _ = (Finset.univ.filter fun b : Fin w => u b = true).card +
            (Finset.univ.filter fun t : Fin w => d (m - w + t) = true).card := by
          rw [Finset.card_map, Finset.card_map]
        _ ≤ k := by omega
    · -- the fingerprint of `P'` is that of `P` XOR the change
      have hlen : (xorBits (bsHash w P) (change m w x)).length = w := by
        simp [xorBits, hsP.1, change]
      apply ext_getD (by rw [hsP'.1, hlen])
      intro b hb
      rw [hsP'.1] at hb
      rw [getD_xorBits (by omega) (by simp [change]; omega), hsP'.2 b hb, hsP.2 b hb]
      have hz : (change m w x).getD b false = (u ⟨b, hb⟩ ^^ d (m - w + b) ^^
          (decide (m - (m ⌈/⌉ w - 1) * w ≤ b) &&
            d (m - w + (b - (m - (m ⌈/⌉ w - 1) * w))))) := by
        simp [change, List.getD_eq_getElem?_getD, hb, x]
      rw [hz]
      have hdiff := bit_xor (w := w) hls' b
      rw [hls] at hdiff
      rw [xorFold_init] at hdiff
      have hsplit : xorFold (List.range (m ⌈/⌉ w - 1)) (fun i => d (i * w + b)) false =
          (u ⟨b, hb⟩ ^^ (decide (m - (m ⌈/⌉ w - 1) * w ≤ b) &&
            d (m - w + (b - (m - (m ⌈/⌉ w - 1) * w))))) := by
        rw [← xorFold_upper hw hwm d hb, xorFold_xor]
        apply xorFold_congr
        · intro i _
          cases d (i * w + b) <;> by_cases hc : i * w + b < m - w <;> simp [hc]
        · rfl
      change (bit w s b ^^ bit w s' b) =
        (xorFold (List.range (m ⌈/⌉ w - 1)) (fun i => d (i * w + b)) false ^^ d (m - w + b))
        at hdiff
      rw [hsplit] at hdiff
      revert hdiff
      cases bit w s b <;> cases bit w s' b <;> cases u ⟨b, hb⟩ <;> cases d (m - w + b) <;>
        cases (decide (m - (m ⌈/⌉ w - 1) * w ≤ b) &&
          d (m - w + (b - (m - (m ⌈/⌉ w - 1) * w)))) <;> simp

/-- **The bisulfite hash has false positives.** For `0 < m` and every `w`, the word of `m`
letters C does not match the text of `m` letters T at offset `0`, but its bisulfite hash matches
the hash of that text there, so the converse of `matchAt_textHash` fails.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69,
Methods, "The dB-hash data structure", Lemma 1.
https://doi.org/10.1186/s12859-016-0910-3 -/
theorem exists_not_matchAt_bsHash {m : ℕ} (hm : 0 < m) (w : ℕ) :
    ∃ P T : List (Fin 4), P.length = m ∧ MatchAt (bsHash w P) (textHash m (bsHash w) T) 0 ∧
      ¬MatchAt P T 0 := by
  refine ⟨List.replicate m 1, List.replicate m 3, by simp, ?_, ?_⟩
  · have hT : textHash m (bsHash w) (List.replicate m 3) = bsHash w (List.replicate m 3) := by
      rw [textHash, kmers_exact m _ (by simp)]
      simp [spell]
    rw [hT, bsHash_eq_of_bisulfite (P := List.replicate m 1) (P' := List.replicate m 3) w
      (by simp) (fun i hi => Or.inr (Or.inl ⟨by simp, by simp⟩))]
    exact ⟨Nat.zero_le _, List.prefix_refl _⟩
  · rintro ⟨-, hpre⟩
    have he := hpre.eq_of_length (by simp)
    have h0 := congrArg (fun l => l[0]?) he
    simp [hm] at h0

end Cslib.Bioinformatics.Assembly.BisulfiteDeBruijnHash
