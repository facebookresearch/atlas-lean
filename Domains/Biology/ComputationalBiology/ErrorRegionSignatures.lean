/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Error-region length signatures of single-nucleotide read errors

Skums et al. (2012) correct amplicon reads from the abundance of their `k`-mers (the KEC algorithm).
A read `r = r₀ r₁ ⋯ r_{n-1}` is a list over an alphabet `α`, positions start at `0`, and `S_k(p)`
(`kmerAt k r p`) is the `k`-mer of `r` starting at `p`, for `p + k ≤ n` the entry `p` of the base
`DeBruijn.kmers k r`. Its `k`-count (`kCount`) is its number of occurrences over a multiset of
reads, counted with multiplicity, and for an error threshold `t_er` a `k`-mer is solid (`IsSolid`)
when its `k`-count exceeds `t_er` and weak otherwise. An error region (`IsErrorRegion`) is a maximal
interval `[b, e]` of start positions of weak `k`-mers, of length `l(x) = e - b + 1`
(`regionLength`); it is a tail (`IsTail`) when `b = 0` or `e + k = n`.

A read arises from its true sequence `t` by one single-nucleotide error (`SingleError`): a
substitution `Rep`, an insertion `Ins_p` that leaves a run of exactly `p` copies of the inserted
letter, or a deletion `Del_m` that shortens a run of `m + 1` copies of a letter to `m` copies.
The error region is caused by the error (`CausedBy`) when the solid `k`-mers of `r` are exactly
those preserved from `t` (`Preserved`): equal to the `k`-mer of `t` at the same offset from the
start of the read or at the same offset from its end. Lemma 1 of the source computes the length of
such a region and the letters after it; every statement below holds for any solidity predicate
`solid`, and KEC's is `IsSolid k reads t_er`.

## Main results

* `not_preserved_rep_iff`, `not_preserved_ins_iff`, `not_preserved_del_iff`: the windows of `r`
  that an error spoils, those whose span `q, …, q + k - 1` covers the following positions. For
  `r = u ++ c' :: v` and `t = u ++ c :: v`, position `|u|`; for an insertion `Ins_p`, the whole
  run of `p` letters; for a deletion `Del_m`, the run of `m` letters together with the position
  on each side of it.
* `regionLength_of_rep`, `regionLength_of_ins`, `regionLength_of_del` (Lemma 1): for a non-tail
  error region `x = [b, e]` caused by one error `E`, with `w = r_e`,
  1. if `E = Rep`, then `l(x) = k`;
  2. if `E = Ins_p`, then `l(x) = k - p + 1`, and for `p ≥ 2` the region is followed by `p - 1`
     copies of `w`;
  3. if `E = Del_m`, then `l(x) = k - m - 1`, and for `m ≥ 1` the region is followed by `m`
     copies of a letter `c ≠ w`.
* `preserved_of_ins_of_lt`, `preserved_of_del_of_le`: an insertion `Ins_p` with `p > k` and a
  deletion `Del_m` with `m + 1 ≥ k` spoil no window, so Lemma 1 is stated without the bounds
  `p ≤ k` and `m ≤ k` of the source.
* `eq_eraseIdx_of_ins`, `eq_insertIdx_of_del`: the correction. For a non-tail region caused by an
  insertion the true sequence is `r` with `r_e` removed; for one caused by a deletion `Del_m` with
  `m ≥ 1` it is `r` with a second copy of `r_{e+1}` inserted after `r_e`.
* `errorType_eq_and_eq_of_regionLength_add_one_lt`: a non-tail region of length `l(x) < k - 1`
  determines the error type and the true sequence.
* `ambiguous_of_errorType_ne`: two errors of different types cause the same non-tail region only
  when `l(x) = k` (a substitution and an insertion `Ins_1`) or when `l(x) = k - 1` and
  `r_e = r_{e+1}` (an insertion `Ins_2` and a deletion `Del_0`).
* `exists_ambiguous_rep_ins_one`, `exists_ambiguous_ins_two_del_zero`: both cases occur, for every
  `k ≥ 1` and every `k ≥ 2` respectively, over any alphabet with two distinct letters.

## Implementation notes

* Positions start at `0`, so the tail condition `b = 1 or e = n - k + 1` of the source reads
  `b = 0 or e + k = n`.
* `Preserved` compares the window of `r` at `q` with the window of `t` at `q` and, when
  `|r| ≤ q + |t|`, with the window of `t` at `q + |t| - |r|`, the same offset from the end. After
  an indel inside a run, a window that overlaps the run without covering it matches `t` at one of
  the two offsets, which is how a homopolymer masks part of the error.
* `CausedBy solid k t r` asks that a window of `r` be solid exactly when it is preserved: the true
  `k`-mers are solid and the `k`-mers the error creates are weak. Without the second half a
  spoiled `k`-mer that also occurs elsewhere could shorten the region.
* An error type is stated by the runs around it: `Ins_p` relates `t = u ++ w^{p-1} ++ v` and
  `r = u ++ w^p ++ v`, and `Del_m` relates `t = u ++ c^{m+1} ++ v` and `r = u ++ c^m ++ v`, where
  `u` does not end and `v` does not begin with the repeated letter.
* Not covered: the choice of the threshold `t_er` from the `k`-count histogram, the rule that
  resolves the ambiguous cases by the solid `k`-mer of highest `k`-count, and the extension of
  error regions by clustering in the source's algorithm.

## References

* P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
  A. Zelikovsky and Y. Khudyakov, *Efficient error correction for next-generation sequencing of
  viral amplicons*, BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
  steps (1)-(3) and (4a), Lemma 1 and Algorithm 1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ErrorRegionSignatures

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

variable {α : Type*}

/-! ### k-mers, k-counts and error regions -/

/-- **The `k`-mer of a read at a position.** For a read `r = r₀ r₁ ⋯ r_{n-1}` over `α` and a
position `p`, `S_k(p)` is the window `r_p r_{p+1} ⋯ r_{p+k-1}`: `(r.drop p).take k`. For
`p + k ≤ n` it is the entry `p` of `DeBruijn.kmers k r` (`getElem?_kmers`); for `p + k > n` it
has fewer than `k` letters.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm"
(notation `S_k(i)`). -/
def kmerAt (k : ℕ) (r : List α) (p : ℕ) : List α :=
  (r.drop p).take k

/-- **`k`-count.** The `k`-count of a word `s` in a multiset of reads is the total number of its
occurrences as a `k`-mer of the reads, each read counted with its multiplicity: the sum over the
reads `r'` of the number of positions `i` with `i + k ≤ |r'|` and `S_k(i) = s` in `r'`. The
`k`-count `KC_k(p)` of position `p` of a read `r` is `kCount k reads (kmerAt k r p)`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (1) "Calculating k-mers and k-counts". -/
def kCount [DecidableEq α] (k : ℕ) (reads : Multiset (List α)) (s : List α) : ℕ :=
  (reads.map fun r => (kmers k r).count s).sum

/-- **Solid `k`-mer.** For an error threshold `t_er`, a word is solid when its `k`-count exceeds
`t_er`; otherwise it is weak.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
steps (2) and (3). -/
def IsSolid [DecidableEq α] (k : ℕ) (reads : Multiset (List α)) (ter : ℕ) (s : List α) : Prop :=
  ter < kCount k reads s

/-- **Error region.** For a solidity predicate `solid` on words, an error region of a read `r` is
an interval `[b, e]` of start positions of `k`-mers of `r` (`b ≤ e` and `e + k ≤ |r|`) all of
whose `k`-mers `S_k(q)`, `b ≤ q ≤ e`, are weak (not solid), and which is maximal: `b = 0` or
`S_k(b - 1)` is solid, and `e + k = |r|` or `S_k(e + 1)` is solid. The source then extends such
intervals by clustering the `k`-counts; that step is not part of this definition.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (3) "Finding error regions". -/
def IsErrorRegion (solid : List α → Prop) (k : ℕ) (r : List α) (b e : ℕ) : Prop :=
  b ≤ e ∧ e + k ≤ r.length ∧ (∀ q, b ≤ q → q ≤ e → ¬ solid (kmerAt k r q)) ∧
    (b = 0 ∨ solid (kmerAt k r (b - 1))) ∧ (e + k = r.length ∨ solid (kmerAt k r (e + 1)))

/-- **Tail region.** An interval `[b, e]` of start positions of `k`-mers of `r` is a tail when it
touches an end of the read: `b = 0` or `e + k = |r|` (the source's `b = 1` or `e = n - k + 1`,
with positions from `1`).

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (4a). -/
def IsTail (k : ℕ) (r : List α) (b e : ℕ) : Prop :=
  b = 0 ∨ e + k = r.length

/-- **Length of a region.** The length `l(x) = e - b + 1` of an interval `x = [b, e]` with
`b ≤ e`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (4a). -/
def regionLength (b e : ℕ) : ℕ :=
  e + 1 - b

/-! ### Single-nucleotide errors -/

/-- **Type of a single-nucleotide error.** `rep` is a substitution `Rep`, `ins p` an insertion
`Ins_p` and `del m` a deletion `Del_m` (`SingleError`).

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (4a). -/
inductive ErrorType where
  /-- **Substitution type.** `Rep`, the replacement of one letter by another.

  Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
  Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
  amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step
  (4a) (notation `Rep`). -/
  | rep
  /-- **Insertion type.** `Ins_p`, an insertion that leaves a run of exactly `p` copies of the
  inserted letter (`Ins_1` creates no homopolymer).

  Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
  Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
  amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step
  (4a) (notation `Ins_p`). -/
  | ins (p : ℕ)
  /-- **Deletion type.** `Del_m`, the deletion of one letter from a run of exactly `m + 1`
  copies (`Del_0` deletes an isolated letter).

  Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
  Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
  amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step
  (4a) (notation `Del_m`). -/
  | del (m : ℕ)
  deriving DecidableEq

/-- **Single-nucleotide error.** `SingleError E t r` says that the read `r` arises from the true
sequence `t` by one error of type `E`:
* `Rep`: `t = u ++ c :: v` and `r = u ++ c' :: v` with `c ≠ c'`;
* `Ins_p`, `p ≥ 1`: `t = u ++ w^{p-1} ++ v` and `r = u ++ w^p ++ v`, where `u` does not end with
  `w` and `v` does not begin with `w`, so that the inserted `w` lies in a run of exactly `p`
  copies of `w` in `r` (no homopolymer for `p = 1`, one of length `p` for `p ≥ 2`);
* `Del_m`: `t = u ++ c^{m+1} ++ v` and `r = u ++ c^m ++ v`, where `u` does not end with `c` and
  `v` does not begin with `c`: one `c` is deleted from a run of exactly `m + 1` copies (an
  isolated `c` for `m = 0`).

Here `w^j` is `List.replicate j w`, the run `h_j(w)` of the source.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (4a) (notation `Rep`, `Ins_p`, `Del_m`, `h_i(w)`). -/
def SingleError : ErrorType → List α → List α → Prop
  | .rep, t, r => ∃ (u v : List α) (c c' : α), c ≠ c' ∧ t = u ++ c :: v ∧ r = u ++ c' :: v
  | .ins p, t, r => 1 ≤ p ∧ ∃ (u v : List α) (w : α), u.getLast? ≠ some w ∧ v.head? ≠ some w ∧
      t = u ++ List.replicate (p - 1) w ++ v ∧ r = u ++ List.replicate p w ++ v
  | .del m, t, r => ∃ (u v : List α) (c : α), u.getLast? ≠ some c ∧ v.head? ≠ some c ∧
      t = u ++ List.replicate (m + 1) c ++ v ∧ r = u ++ List.replicate m c ++ v

/-- **Preserved window.** The window of a read `r` at `q` is preserved from the true sequence `t`
when it equals the window of `t` at the same offset from the start, `q`, or, when
`|r| ≤ q + |t|`, the window of `t` at the same offset from the end, `q + |t| - |r|`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (4a), Lemma 1 (the `k`-mers of `r` that the error leaves correct). -/
def Preserved (k : ℕ) (t r : List α) (q : ℕ) : Prop :=
  kmerAt k r q = kmerAt k t q ∨
    (r.length ≤ q + t.length ∧ kmerAt k r q = kmerAt k t (q + t.length - r.length))

/-- **Weak windows caused by the error.** `CausedBy solid k t r` says that the solid windows of
`r` are exactly the windows preserved from `t`: for every start `q` with `q + k ≤ |r|`, `S_k(q)`
is solid if and only if it is preserved. The true `k`-mers are solid and the `k`-mers created by
the error are weak.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa,
A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of
viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm",
step (4a), Lemma 1 (an error region "caused by" an error). -/
def CausedBy (solid : List α → Prop) (k : ℕ) (t r : List α) : Prop :=
  ∀ q, q + k ≤ r.length → (solid (kmerAt k r q) ↔ Preserved k t r q)

/-! ### Windows -/

/-- **Letters of a window.** The letter `i` of `S_k(q)` is the letter `q + i` of `r` for
`i < k`, and there is none for `i ≥ k`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", notation
`S_k(i)`. -/
theorem getElem?_kmerAt (k : ℕ) (r : List α) (q i : ℕ) :
    (kmerAt k r q)[i]? = if i < k then r[q + i]? else none := by
  simp [kmerAt, List.getElem?_take, List.getElem?_drop]

/-- **Windows as entries of the `k`-mer list.** For `q + k ≤ |r|`, `S_k(q)` is the entry `q` of
`DeBruijn.kmers k r`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (1)
and notation `S_k(i)`. -/
theorem getElem?_kmers (k : ℕ) (r : List α) {q : ℕ} (hq : q + k ≤ r.length) :
    (kmers k r)[q]? = some (kmerAt k r q) := by
  simp [kmers, kmerAt, List.getElem?_map, List.getElem?_range (show q < r.length + 1 - k by omega)]

/-- **Equal windows.** Two windows of length `k` are equal exactly when they agree letter by
letter: `S_k(q)` of `r` equals `S_k(q')` of `t` if and only if `r[q + i]? = t[q' + i]?` for every
`i < k`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", notation
`S_k(i)`. -/
theorem kmerAt_eq_kmerAt_iff {k : ℕ} {r t : List α} {q q' : ℕ} :
    kmerAt k r q = kmerAt k t q' ↔ ∀ i < k, r[q + i]? = t[q' + i]? := by
  constructor
  · intro h i hi
    have h' := congrArg (·[i]?) h
    simpa [getElem?_kmerAt, hi] using h'
  · intro h
    apply List.ext_getElem?
    intro i
    rw [getElem?_kmerAt, getElem?_kmerAt]
    split_ifs with hi
    · exact h i hi
    · rfl

private theorem getElem?_run (u v : List α) (j : ℕ) (w : α) (n : ℕ) :
    (u ++ List.replicate j w ++ v)[n]? =
      if n < u.length then u[n]? else if n < u.length + j then some w
      else v[n - (u.length + j)]? := by
  simp only [List.append_assoc, List.getElem?_append, List.getElem?_replicate,
    List.length_replicate]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

private theorem getElem?_pred_length {u : List α} {w : α} (hu : u.getLast? ≠ some w) :
    u[u.length - 1]? ≠ some w := by
  rwa [← List.getLast?_eq_getElem?]

private theorem getElem?_zero_ne {v : List α} {w : α} (hv : v.head? ≠ some w) :
    v[0]? ≠ some w := by
  rwa [← List.head?_eq_getElem?]

/-! ### The windows an error spoils -/

/-- **Windows spoiled by a substitution.** For `t = u ++ c :: v` and `r = u ++ c' :: v` with
`c ≠ c'`, the window of `r` at `q` is not preserved exactly when its span `q, …, q + k - 1` covers
position `|u|`: `q ≤ |u| < q + k`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 1. -/
theorem not_preserved_rep_iff {k : ℕ} {u v : List α} {c c' : α} (hc : c ≠ c') (q : ℕ) :
    ¬ Preserved k (u ++ c :: v) (u ++ c' :: v) q ↔ q ≤ u.length ∧ u.length < q + k := by
  have hrw : ∀ x : α, u ++ x :: v = u ++ List.replicate 1 x ++ v := fun x => by simp
  have hagree : ∀ n, n ≠ u.length → (u ++ c' :: v)[n]? = (u ++ c :: v)[n]? := by
    intro n hn
    rw [hrw c, hrw c', getElem?_run, getElem?_run]
    split_ifs <;> first | rfl | omega
  have hdiff : (u ++ c' :: v)[u.length]? ≠ (u ++ c :: v)[u.length]? := by
    simpa using hc.symm
  have hlen : (u ++ c' :: v).length = (u ++ c :: v).length := by simp
  have hP : Preserved k (u ++ c :: v) (u ++ c' :: v) q ↔
      kmerAt k (u ++ c' :: v) q = kmerAt k (u ++ c :: v) q := by
    unfold Preserved
    rw [hlen, Nat.add_sub_cancel]
    exact ⟨fun h => h.elim id And.right, Or.inl⟩
  rw [hP, kmerAt_eq_kmerAt_iff]
  constructor
  · intro h
    by_contra hq
    exact h fun i _ => hagree _ (by omega)
  · rintro ⟨h1, h2⟩ h
    have := h (u.length - q) (by omega)
    rw [show q + (u.length - q) = u.length by omega] at this
    exact hdiff this

/-- **Windows spoiled by an insertion.** For an insertion `Ins_p` (`1 ≤ p`) with
`t = u ++ w^{p-1} ++ v` and `r = u ++ w^p ++ v`, where `u` does not end and `v` does not begin with
`w`, the window of `r` at `q` is not preserved exactly when its span `q, …, q + k - 1` covers the
whole run of `p` copies of `w`, the positions `|u|, …, |u| + p - 1`: `q ≤ |u|` and
`|u| + p ≤ q + k`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 2. -/
theorem not_preserved_ins_iff {k p : ℕ} {u v : List α} {w : α} (hp : 1 ≤ p)
    (hu : u.getLast? ≠ some w) (hv : v.head? ≠ some w) (q : ℕ) :
    ¬ Preserved k (u ++ List.replicate (p - 1) w ++ v) (u ++ List.replicate p w ++ v) q ↔
      q ≤ u.length ∧ u.length + p ≤ q + k := by
  have hlen : (u ++ List.replicate p w ++ v).length =
      (u ++ List.replicate (p - 1) w ++ v).length + 1 := by
    simp only [List.length_append, List.length_replicate]
    omega
  have I1 : ∀ n, n < u.length + p - 1 →
      (u ++ List.replicate p w ++ v)[n]? = (u ++ List.replicate (p - 1) w ++ v)[n]? := by
    intro n hn
    rw [getElem?_run, getElem?_run]
    split_ifs <;> first | rfl | omega
  have I2 : ∀ n, u.length + 1 ≤ n →
      (u ++ List.replicate p w ++ v)[n]? = (u ++ List.replicate (p - 1) w ++ v)[n - 1]? := by
    intro n hn
    rw [getElem?_run, getElem?_run]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have I3 : (u ++ List.replicate p w ++ v)[u.length + p - 1]? ≠
      (u ++ List.replicate (p - 1) w ++ v)[u.length + p - 1]? := by
    rw [getElem?_run, getElem?_run, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      show u.length + p - 1 - (u.length + (p - 1)) = 0 by omega]
    exact fun h => getElem?_zero_ne hv h.symm
  have I4 : 1 ≤ u.length → (u ++ List.replicate p w ++ v)[u.length]? ≠
      (u ++ List.replicate (p - 1) w ++ v)[u.length - 1]? := by
    intro ha
    rw [getElem?_run, getElem?_run, ite_eq_right (lt_irrefl _), ite_eq_left (by omega),
      ite_eq_left (by omega)]
    exact fun h => getElem?_pred_length hu h.symm
  unfold Preserved
  rw [kmerAt_eq_kmerAt_iff, kmerAt_eq_kmerAt_iff]
  constructor
  · intro h
    by_contra hq
    apply h
    by_cases hqa : u.length + 1 ≤ q
    · refine Or.inr ⟨by omega, fun i _ => ?_⟩
      rw [I2 (q + i) (by omega)]
      congr 1
      omega
    · exact Or.inl fun i _ => I1 _ (by omega)
  · rintro ⟨h1, h2⟩ (h | ⟨hg, h⟩)
    · have h' := h (u.length + p - 1 - q) (by omega)
      rw [show q + (u.length + p - 1 - q) = u.length + p - 1 by omega] at h'
      exact I3 h'
    · have h' := h (u.length - q) (by omega)
      rw [show q + (u.length - q) = u.length by omega,
        show q + (u ++ List.replicate (p - 1) w ++ v).length -
          (u ++ List.replicate p w ++ v).length + (u.length - q) = u.length - 1 by omega] at h'
      exact I4 (by omega) h'

/-- **Windows spoiled by a deletion.** For a deletion `Del_m` with `t = u ++ c^{m+1} ++ v` and
`r = u ++ c^m ++ v`, where `u` does not end and `v` does not begin with `c`, the window of `r` at
`q` is not preserved exactly when its span `q, …, q + k - 1` covers the run of `m` copies of `c`
together with the position on each side of it, the positions `|u| - 1, …, |u| + m`: `q < |u|` and
`|u| + m < q + k`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 3. -/
theorem not_preserved_del_iff {k m : ℕ} {u v : List α} {c : α} (hu : u.getLast? ≠ some c)
    (hv : v.head? ≠ some c) (q : ℕ) :
    ¬ Preserved k (u ++ List.replicate (m + 1) c ++ v) (u ++ List.replicate m c ++ v) q ↔
      q < u.length ∧ u.length + m < q + k := by
  have hlen : (u ++ List.replicate (m + 1) c ++ v).length =
      (u ++ List.replicate m c ++ v).length + 1 := by
    simp only [List.length_append, List.length_replicate]
    omega
  have D1 : ∀ n, n < u.length + m →
      (u ++ List.replicate m c ++ v)[n]? = (u ++ List.replicate (m + 1) c ++ v)[n]? := by
    intro n hn
    rw [getElem?_run, getElem?_run]
    split_ifs <;> first | rfl | omega
  have D2 : ∀ n, u.length ≤ n →
      (u ++ List.replicate m c ++ v)[n]? = (u ++ List.replicate (m + 1) c ++ v)[n + 1]? := by
    intro n hn
    rw [getElem?_run, getElem?_run]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have D3 : (u ++ List.replicate m c ++ v)[u.length + m]? ≠
      (u ++ List.replicate (m + 1) c ++ v)[u.length + m]? := by
    rw [getElem?_run, getElem?_run, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self]
    exact getElem?_zero_ne hv
  have D4 : 1 ≤ u.length → (u ++ List.replicate m c ++ v)[u.length - 1]? ≠
      (u ++ List.replicate (m + 1) c ++ v)[u.length]? := by
    intro ha
    rw [getElem?_run, getElem?_run, ite_eq_left (by omega), ite_eq_right (lt_irrefl _),
      ite_eq_left (by omega)]
    exact getElem?_pred_length hu
  unfold Preserved
  rw [kmerAt_eq_kmerAt_iff, kmerAt_eq_kmerAt_iff]
  constructor
  · intro h
    by_contra hq
    apply h
    by_cases hqa : u.length ≤ q
    · refine Or.inr ⟨by omega, fun i _ => ?_⟩
      rw [D2 (q + i) (by omega)]
      congr 1
      omega
    · exact Or.inl fun i _ => D1 _ (by omega)
  · rintro ⟨h1, h2⟩ (h | ⟨-, h⟩)
    · have h' := h (u.length + m - q) (by omega)
      rw [show q + (u.length + m - q) = u.length + m by omega] at h'
      exact D3 h'
    · have h' := h (u.length - 1 - q) (by omega)
      rw [show q + (u.length - 1 - q) = u.length - 1 by omega,
        show q + (u ++ List.replicate (m + 1) c ++ v).length -
          (u ++ List.replicate m c ++ v).length + (u.length - 1 - q) = u.length by omega] at h'
      exact D4 (by omega) h'

/-- **Long insertion runs spoil nothing.** An insertion `Ins_p` with `p > k` leaves every window
of the read preserved: no span of `k` positions covers the whole run of `p` letters.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 2 (the range `1 ≤ p ≤ k`). -/
theorem preserved_of_ins_of_lt {k p : ℕ} {t r : List α} (hE : SingleError (.ins p) t r)
    (hk : k < p) (q : ℕ) : Preserved k t r q := by
  obtain ⟨hp, u, v, w, hu, hv, rfl, rfl⟩ := hE
  by_contra h
  have := (not_preserved_ins_iff hp hu hv q).1 h
  omega

/-- **Long deletion runs spoil nothing.** A deletion `Del_m` with `k ≤ m + 1` leaves every window
of the read preserved: no span of `k` positions covers the run of `m` letters and a position on
each side of it.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 3 (the range `0 ≤ m ≤ k`). -/
theorem preserved_of_del_of_le {k m : ℕ} {t r : List α} (hE : SingleError (.del m) t r)
    (hk : k ≤ m + 1) (q : ℕ) : Preserved k t r q := by
  obtain ⟨u, v, c, hu, hv, rfl, rfl⟩ := hE
  by_contra h
  have := (not_preserved_del_iff hu hv q).1 h
  omega

/-! ### Lemma 1: the length of an error region -/

/- If the weak windows of `r` are those with `q < A` and `B ≤ q + k`, a non-tail error region is
`[B - k, A - 1]`. -/
private theorem region_of_iff {solid : List α → Prop} {k : ℕ} {t r : List α} {b e A B : ℕ}
    (hC : CausedBy solid k t r) (hP : ∀ q, ¬ Preserved k t r q ↔ q < A ∧ B ≤ q + k)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) : b + k = B ∧ e + 1 = A := by
  obtain ⟨hbe, hek, hweak, hb, he⟩ := hx
  simp only [IsTail, not_or] at hnt
  obtain ⟨hb0, hek'⟩ := hnt
  have hw : ∀ q, q + k ≤ r.length → (¬ solid (kmerAt k r q) ↔ q < A ∧ B ≤ q + k) :=
    fun q hq => (not_congr (hC q hq)).trans (hP q)
  have h1 := (hw b (by omega)).1 (hweak b le_rfl hbe)
  have h2 := (hw e hek).1 (hweak e hbe le_rfl)
  have h3 := mt (hw (b - 1) (by omega)).2 (not_not.2 (hb.resolve_left hb0))
  have h4 := mt (hw (e + 1) (by omega)).2 (not_not.2 (he.resolve_left hek'))
  omega

private theorem rep_bounds {solid : List α → Prop} {k : ℕ} {u v : List α} {c c' : α} {b e : ℕ}
    (hc : c ≠ c') (hC : CausedBy solid k (u ++ c :: v) (u ++ c' :: v))
    (hx : IsErrorRegion solid k (u ++ c' :: v) b e) (hnt : ¬ IsTail k (u ++ c' :: v) b e) :
    b + k = u.length + 1 ∧ e = u.length := by
  have h := region_of_iff (A := u.length + 1) (B := u.length + 1) hC
    (fun q => (not_preserved_rep_iff hc q).trans (by omega)) hx hnt
  omega

private theorem ins_bounds {solid : List α → Prop} {k p : ℕ} {u v : List α} {w : α} {b e : ℕ}
    (hp : 1 ≤ p) (hu : u.getLast? ≠ some w) (hv : v.head? ≠ some w)
    (hC : CausedBy solid k (u ++ List.replicate (p - 1) w ++ v) (u ++ List.replicate p w ++ v))
    (hx : IsErrorRegion solid k (u ++ List.replicate p w ++ v) b e)
    (hnt : ¬ IsTail k (u ++ List.replicate p w ++ v) b e) :
    b + k = u.length + p ∧ e = u.length := by
  have h := region_of_iff (A := u.length + 1) (B := u.length + p) hC
    (fun q => (not_preserved_ins_iff hp hu hv q).trans (by omega)) hx hnt
  omega

private theorem del_bounds {solid : List α → Prop} {k m : ℕ} {u v : List α} {c : α} {b e : ℕ}
    (hu : u.getLast? ≠ some c) (hv : v.head? ≠ some c)
    (hC : CausedBy solid k (u ++ List.replicate (m + 1) c ++ v) (u ++ List.replicate m c ++ v))
    (hx : IsErrorRegion solid k (u ++ List.replicate m c ++ v) b e)
    (hnt : ¬ IsTail k (u ++ List.replicate m c ++ v) b e) :
    b + k = u.length + m + 1 ∧ e + 1 = u.length := by
  have h := region_of_iff (A := u.length) (B := u.length + m + 1) hC
    (fun q => (not_preserved_del_iff hu hv q).trans (by omega)) hx hnt
  omega

private theorem replicate_eq_cons {p : ℕ} (hp : 1 ≤ p) (w : α) :
    List.replicate p w = w :: List.replicate (p - 1) w := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  simp [List.replicate_succ]

/-- **Lemma 1, substitution.** A non-tail error region `x = [b, e]` caused by a substitution has
length `l(x) = k`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 1. -/
theorem regionLength_of_rep {solid : List α → Prop} {k : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError .rep t r) (hC : CausedBy solid k t r) (hx : IsErrorRegion solid k r b e)
    (hnt : ¬ IsTail k r b e) : regionLength b e = k := by
  obtain ⟨u, v, c, c', hc, rfl, rfl⟩ := hE
  have := rep_bounds hc hC hx hnt
  unfold regionLength
  omega

/-- **Lemma 1, insertion.** A non-tail error region `x = [b, e]` caused by an insertion `Ins_p`
has length `l(x) = k - p + 1` (written `l(x) + p = k + 1`), and for `p ≥ 2` it is followed by
`p - 1` copies of `w = r_e`: the letters `r_{e+1}, …, r_{e+p-1}` all equal `r_e`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 2. -/
theorem regionLength_of_ins {solid : List α → Prop} {k p : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError (.ins p) t r) (hC : CausedBy solid k t r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) :
    regionLength b e + p = k + 1 ∧
      (2 ≤ p → ∃ w, r[e]? = some w ∧ List.replicate (p - 1) w <+: r.drop (e + 1)) := by
  obtain ⟨hp, u, v, w, hu, hv, rfl, rfl⟩ := hE
  obtain ⟨hb, he⟩ := ins_bounds hp hu hv hC hx hnt
  have hbe := hx.1
  refine ⟨by unfold regionLength; omega, fun _ => ⟨w, ?_, ?_⟩⟩
  · rw [he, getElem?_run, ite_eq_right (lt_irrefl _), ite_eq_left (by omega)]
  · rw [he, replicate_eq_cons hp, List.append_assoc, List.cons_append,
      show u.length + 1 = u.length + 1 from rfl, List.drop_append, List.drop_eq_nil_of_le
        (by omega), List.nil_append, show u.length + 1 - u.length = 1 by omega,
      List.drop_one, List.tail_cons]
    exact List.prefix_append _ _

/-- **Lemma 1, deletion.** A non-tail error region `x = [b, e]` caused by a deletion `Del_m` has
length `l(x) = k - m - 1` (written `l(x) + m + 1 = k`), and for `m ≥ 1` it is followed by `m`
copies of a letter `c` different from `w = r_e`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Lemma 1, part 3. -/
theorem regionLength_of_del {solid : List α → Prop} {k m : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError (.del m) t r) (hC : CausedBy solid k t r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) :
    regionLength b e + m + 1 = k ∧
      (1 ≤ m → ∃ w c, r[e]? = some w ∧ c ≠ w ∧ List.replicate m c <+: r.drop (e + 1)) := by
  obtain ⟨u, v, c, hu, hv, rfl, rfl⟩ := hE
  obtain ⟨hb, he⟩ := del_bounds hu hv hC hx hnt
  have hbe := hx.1
  refine ⟨by unfold regionLength; omega, fun _ => ⟨u[u.length - 1]'(by omega), c, ?_, ?_, ?_⟩⟩
  · have he' : e = u.length - 1 := by omega
    subst he'
    rw [getElem?_run, ite_eq_left (by omega)]
    exact List.getElem?_eq_getElem _
  · intro h
    apply getElem?_pred_length hu
    rw [List.getElem?_eq_getElem (by omega), h]
  · rw [he, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _

/-! ### The correction and the ambiguous cases -/

private theorem eraseIdx_append_cons (u l : List α) (x : α) :
    (u ++ x :: l).eraseIdx u.length = u ++ l := by
  induction u with
  | nil => simp
  | cons a u ih => simp [List.eraseIdx_cons_succ, ih]

private theorem insertIdx_append (u l : List α) (x : α) :
    (u ++ l).insertIdx u.length x = u ++ x :: l := by
  induction u with
  | nil => simp [List.insertIdx_zero]
  | cons a u ih => simp [List.insertIdx_succ_cons, ih]

/-- **Correction of an insertion.** If a non-tail error region `[b, e]` is caused by an insertion,
the true sequence is the read with the letter `r_e` removed.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Algorithm 1, step 1. -/
theorem eq_eraseIdx_of_ins {solid : List α → Prop} {k p : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError (.ins p) t r) (hC : CausedBy solid k t r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) : t = r.eraseIdx e := by
  obtain ⟨hp, u, v, w, hu, hv, rfl, rfl⟩ := hE
  obtain ⟨-, he⟩ := ins_bounds hp hu hv hC hx hnt
  rw [he, replicate_eq_cons hp]
  simp only [List.append_assoc, List.cons_append]
  rw [eraseIdx_append_cons]

/-- **Correction of a deletion.** If a non-tail error region `[b, e]` is caused by a deletion
`Del_m` with `m ≥ 1`, then `r_{e+1}` is a letter `c` and the true sequence is the read with a
second copy of `c` inserted at position `e + 1`, between `r_e` and `r_{e+1}`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Algorithm 1, step 1. -/
theorem eq_insertIdx_of_del {solid : List α → Prop} {k m : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError (.del m) t r) (hC : CausedBy solid k t r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) (hm : 1 ≤ m) :
    ∃ c, r[e + 1]? = some c ∧ t = r.insertIdx (e + 1) c := by
  obtain ⟨u, v, c, hu, hv, rfl, rfl⟩ := hE
  obtain ⟨-, he⟩ := del_bounds hu hv hC hx hnt
  refine ⟨c, ?_, ?_⟩
  · rw [he, getElem?_run, ite_eq_right (lt_irrefl _), ite_eq_left (by omega)]
  · rw [he]
    simp only [List.append_assoc]
    rw [insertIdx_append, List.replicate_succ, List.cons_append]

private theorem ins_signature {solid : List α → Prop} {k p : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError (.ins p) t r) (hC : CausedBy solid k t r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) :
    regionLength b e + p = k + 1 ∧ (2 ≤ p → r[e + 1]? = r[e]?) ∧ t = r.eraseIdx e := by
  refine ⟨(regionLength_of_ins hE hC hx hnt).1, fun hp2 => ?_, eq_eraseIdx_of_ins hE hC hx hnt⟩
  obtain ⟨hp, u, v, w, hu, hv, rfl, rfl⟩ := hE
  obtain ⟨-, he⟩ := ins_bounds hp hu hv hC hx hnt
  rw [he, getElem?_run, getElem?_run, ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (lt_irrefl _), ite_eq_left (by omega)]

private theorem del_signature {solid : List α → Prop} {k m : ℕ} {t r : List α} {b e : ℕ}
    (hE : SingleError (.del m) t r) (hC : CausedBy solid k t r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) :
    regionLength b e + m + 1 = k ∧
      (1 ≤ m → r[e + 1]? ≠ r[e]? ∧ ∃ c, r[e + 1]? = some c ∧ t = r.insertIdx (e + 1) c) := by
  refine ⟨(regionLength_of_del hE hC hx hnt).1, fun hm => ⟨?_, eq_insertIdx_of_del hE hC hx hnt hm⟩⟩
  obtain ⟨u, v, c, hu, hv, rfl, rfl⟩ := hE
  obtain ⟨-, he⟩ := del_bounds hu hv hC hx hnt
  rw [he, show e = u.length - 1 by omega, getElem?_run, getElem?_run, ite_eq_right (lt_irrefl _),
    ite_eq_left (by omega), ite_eq_left (by omega)]
  exact fun h => getElem?_pred_length hu h.symm

/-- **Short regions determine the error.** If a non-tail error region `x = [b, e]` of `r` is
caused by an error of type `E₁` from `t₁` and also by an error of type `E₂` from `t₂`, and
`l(x) < k - 1` (written `l(x) + 1 < k`), then `E₁ = E₂` and `t₁ = t₂`: the length of the region and
whether `r_{e+1} = r_e` determine the type of the error and its correction.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Algorithm 1, step 1. -/
theorem errorType_eq_and_eq_of_regionLength_add_one_lt {solid : List α → Prop} {k : ℕ}
    {t₁ t₂ r : List α} {E₁ E₂ : ErrorType} {b e : ℕ} (h₁ : SingleError E₁ t₁ r)
    (h₂ : SingleError E₂ t₂ r) (hC₁ : CausedBy solid k t₁ r) (hC₂ : CausedBy solid k t₂ r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e)
    (hL : regionLength b e + 1 < k) : E₁ = E₂ ∧ t₁ = t₂ := by
  cases E₁ with
  | rep => have := regionLength_of_rep h₁ hC₁ hx hnt; omega
  | ins p =>
    obtain ⟨hL₁, hs₁, ht₁⟩ := ins_signature h₁ hC₁ hx hnt
    cases E₂ with
    | rep => have := regionLength_of_rep h₂ hC₂ hx hnt; omega
    | ins p' =>
      obtain ⟨hL₂, -, ht₂⟩ := ins_signature h₂ hC₂ hx hnt
      exact ⟨by rw [show p = p' by omega], ht₁.trans ht₂.symm⟩
    | del m =>
      obtain ⟨hL₂, hs₂⟩ := del_signature h₂ hC₂ hx hnt
      exact absurd (hs₁ (by omega)) (hs₂ (by omega)).1
  | del m =>
    obtain ⟨hL₁, hs₁⟩ := del_signature h₁ hC₁ hx hnt
    obtain ⟨-, c₁, hc₁, ht₁⟩ := hs₁ (by omega)
    cases E₂ with
    | rep => have := regionLength_of_rep h₂ hC₂ hx hnt; omega
    | ins p =>
      obtain ⟨hL₂, hs₂, -⟩ := ins_signature h₂ hC₂ hx hnt
      exact absurd (hs₂ (by omega)) ((del_signature h₁ hC₁ hx hnt).2 (by omega)).1
    | del m' =>
      obtain ⟨hL₂, hs₂⟩ := del_signature h₂ hC₂ hx hnt
      obtain ⟨-, c₂, hc₂, ht₂⟩ := hs₂ (by omega)
      have hc : c₁ = c₂ := Option.some.inj (hc₁.symm.trans hc₂)
      exact ⟨by rw [show m = m' by omega], by rw [ht₁, ht₂, hc]⟩

/-- **The ambiguous cases.** If a non-tail error region `x = [b, e]` of `r` is caused by errors
of two different types `E₁ ≠ E₂`, then either `l(x) = k` and the two types are a substitution and
an insertion `Ins_1`, or `l(x) = k - 1` (written `l(x) + 1 = k`), `r_{e+1} = r_e`, and the two
types are an insertion `Ins_2` and a deletion `Del_0`.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Algorithm 1, step 1. -/
theorem ambiguous_of_errorType_ne {solid : List α → Prop} {k : ℕ} {t₁ t₂ r : List α}
    {E₁ E₂ : ErrorType} {b e : ℕ} (h₁ : SingleError E₁ t₁ r) (h₂ : SingleError E₂ t₂ r)
    (hC₁ : CausedBy solid k t₁ r) (hC₂ : CausedBy solid k t₂ r)
    (hx : IsErrorRegion solid k r b e) (hnt : ¬ IsTail k r b e) (hne : E₁ ≠ E₂) :
    (regionLength b e = k ∧ (E₁ = .rep ∧ E₂ = .ins 1 ∨ E₁ = .ins 1 ∧ E₂ = .rep)) ∨
      (regionLength b e + 1 = k ∧ r[e + 1]? = r[e]? ∧
        (E₁ = .ins 2 ∧ E₂ = .del 0 ∨ E₁ = .del 0 ∧ E₂ = .ins 2)) := by
  cases E₁ with
  | rep =>
    have hL₁ := regionLength_of_rep h₁ hC₁ hx hnt
    cases E₂ with
    | rep => exact absurd rfl hne
    | ins p =>
      have hL₂ := (regionLength_of_ins h₂ hC₂ hx hnt).1
      exact Or.inl ⟨hL₁, Or.inl ⟨rfl, by rw [show p = 1 by omega]⟩⟩
    | del m => have := (regionLength_of_del h₂ hC₂ hx hnt).1; omega
  | ins p =>
    obtain ⟨hL₁, hs₁, -⟩ := ins_signature h₁ hC₁ hx hnt
    cases E₂ with
    | rep =>
      have hL₂ := regionLength_of_rep h₂ hC₂ hx hnt
      exact Or.inl ⟨hL₂, Or.inr ⟨by rw [show p = 1 by omega], rfl⟩⟩
    | ins p' =>
      have hL₂ := (regionLength_of_ins h₂ hC₂ hx hnt).1
      exact absurd (by rw [show p = p' by omega]) hne
    | del m =>
      obtain ⟨hL₂, hs₂⟩ := del_signature h₂ hC₂ hx hnt
      by_cases hm : 1 ≤ m
      · exact absurd (hs₁ (by omega)) (hs₂ hm).1
      · refine Or.inr ⟨by omega, hs₁ (by omega), Or.inl ⟨?_, ?_⟩⟩
        · rw [show p = 2 by omega]
        · rw [show m = 0 by omega]
  | del m =>
    obtain ⟨hL₁, hs₁⟩ := del_signature h₁ hC₁ hx hnt
    cases E₂ with
    | rep => have := regionLength_of_rep h₂ hC₂ hx hnt; omega
    | ins p =>
      obtain ⟨hL₂, hs₂, -⟩ := ins_signature h₂ hC₂ hx hnt
      by_cases hm : 1 ≤ m
      · exact absurd (hs₂ (by omega)) (hs₁ hm).1
      · refine Or.inr ⟨by omega, hs₂ (by omega), Or.inr ⟨?_, ?_⟩⟩
        · rw [show m = 0 by omega]
        · rw [show p = 2 by omega]
    | del m' =>
      have hL₂ := (regionLength_of_del h₂ hC₂ hx hnt).1
      exact absurd (by rw [show m = m' by omega]) hne

/-! ### Both ambiguous cases occur -/

/-- **A substitution and an insertion `Ins_1` give the same region.** For letters `x ≠ y` and every
`k ≥ 1` there are a read `r`, true sequences `t₁` and `t₂` and a solidity predicate for which one
non-tail error region `[b, e]` of `r`, of length `k`, is caused both by a substitution from `t₁`
and by an insertion `Ins_1` from `t₂`. The proof takes `r = x^k y x^k`, `t₁ = x^{2k+1}`,
`t₂ = x^{2k}`, the region `[1, k]` and the words that do not contain `y` as the solid ones.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Algorithm 1, step 1. -/
theorem exists_ambiguous_rep_ins_one {x y : α} (hxy : x ≠ y) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (r t₁ t₂ : List α) (solid : List α → Prop) (b e : ℕ),
      SingleError .rep t₁ r ∧ SingleError (.ins 1) t₂ r ∧ CausedBy solid k t₁ r ∧
        CausedBy solid k t₂ r ∧ IsErrorRegion solid k r b e ∧ ¬ IsTail k r b e ∧
        regionLength b e = k := by
  set X := List.replicate k x with hX
  have hXl : X.length = k := by simp [hX]
  have hu : X.getLast? ≠ some y := by
    simp [hX, List.getLast?_replicate, show k ≠ 0 by omega, hxy]
  have hv : X.head? ≠ some y := by
    simp [hX, List.head?_replicate, show k ≠ 0 by omega, hxy]
  have hr : X ++ y :: X = X ++ List.replicate 1 y ++ X := by simp
  have hy : ∀ n, (X ++ y :: X)[n]? = some y ↔ n = k := by
    intro n
    rw [hr, getElem?_run, hXl, hX]
    split_ifs <;> simp [List.getElem?_replicate, hxy] <;> omega
  have key : ∀ q, y ∈ kmerAt k (X ++ y :: X) q ↔ q ≤ k ∧ k < q + k := by
    intro q
    rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨i, hi⟩
      rw [getElem?_kmerAt] at hi
      split_ifs at hi with hik
      · have := (hy _).1 hi
        omega
    · rintro ⟨h1, h2⟩
      exact ⟨k - q, by rw [getElem?_kmerAt, ite_eq_left (by omega),
        show q + (k - q) = k by omega, hy]⟩
  have caused : ∀ t : List α, (∀ q, ¬ Preserved k t (X ++ y :: X) q ↔ q ≤ k ∧ k < q + k) →
      CausedBy (fun s => y ∉ s) k t (X ++ y :: X) := by
    intro t ht q _
    constructor
    · intro h
      by_contra hP
      exact h ((key q).2 ((ht q).1 hP))
    · intro hP h
      exact (ht q).2 ((key q).1 h) hP
  refine ⟨X ++ y :: X, X ++ x :: X, X ++ X, fun s => y ∉ s, 1, k,
    ⟨X, X, x, y, hxy, rfl, rfl⟩, ⟨le_rfl, X, X, y, hu, hv, by simp, hr⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact caused _ fun q => by rw [← hXl]; exact not_preserved_rep_iff hxy q
  · refine caused _ fun q => ?_
    have h := not_preserved_ins_iff (k := k) le_rfl hu hv q
    rw [show X ++ List.replicate (1 - 1) y ++ X = X ++ X by simp, ← hr, hXl] at h
    rw [h]
    omega
  · refine ⟨hk, by simp only [List.length_append, List.length_cons, hXl]; omega,
      fun q h1 h2 h => h ((key q).2 ⟨h2, by omega⟩),
      Or.inr fun h => by have := (key _).1 h; omega, Or.inr fun h => by have := (key _).1 h; omega⟩
  · simp only [IsTail, List.length_append, List.length_cons, hXl]
    omega
  · unfold regionLength
    omega

/-- **An insertion `Ins_2` and a deletion `Del_0` give the same region.** For letters `x ≠ y` and
every `k ≥ 2` there are a read `r`, true sequences `t₁` and `t₂` and a solidity predicate for which
one non-tail error region `[b, e]` of `r`, of length `k - 1` and with `r_{e+1} = r_e`, is caused
both by an insertion `Ins_2` from `t₁` and by a deletion `Del_0` from `t₂`. The proof takes
`r = x^k y y x^k`, `t₁ = x^k y x^k`, `t₂ = x^k y x y x^k`, the region `[2, k]` and the words
without two consecutive letters `y` as the solid ones.

Source: P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A.
Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral
amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a),
Algorithm 1, step 1. -/
theorem exists_ambiguous_ins_two_del_zero {x y : α} (hxy : x ≠ y) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (r t₁ t₂ : List α) (solid : List α → Prop) (b e : ℕ),
      SingleError (.ins 2) t₁ r ∧ SingleError (.del 0) t₂ r ∧ CausedBy solid k t₁ r ∧
        CausedBy solid k t₂ r ∧ IsErrorRegion solid k r b e ∧ ¬ IsTail k r b e ∧
        regionLength b e + 1 = k ∧ r[e + 1]? = r[e]? := by
  set X := List.replicate k x with hX
  have hXl : X.length = k := by simp [hX]
  have hu : X.getLast? ≠ some y := by
    simp [hX, List.getLast?_replicate, show k ≠ 0 by omega, hxy]
  have hv : X.head? ≠ some y := by
    simp [hX, List.head?_replicate, show k ≠ 0 by omega, hxy]
  have hu' : (X ++ [y]).getLast? ≠ some x := by simp [Ne.symm hxy]
  have hv' : (y :: X).head? ≠ some x := by simp [Ne.symm hxy]
  have hr : X ++ List.replicate 2 y ++ X = X ++ [y] ++ List.replicate 0 x ++ y :: X := by simp
  have hy : ∀ n, (X ++ List.replicate 2 y ++ X)[n]? = some y ↔ n = k ∨ n = k + 1 := by
    intro n
    rw [getElem?_run, hXl, hX]
    split_ifs <;> simp [List.getElem?_replicate, hxy] <;> omega
  let solid : List α → Prop := fun s => ∀ i, s[i]? = some y → s[i + 1]? ≠ some y
  have key : ∀ q, ¬ solid (kmerAt k (X ++ List.replicate 2 y ++ X) q) ↔ q ≤ k ∧ k + 2 ≤ q + k := by
    intro q
    simp only [solid, not_forall, not_not]
    constructor
    · rintro ⟨i, hi, hi'⟩
      rw [getElem?_kmerAt] at hi hi'
      split_ifs at hi hi' with h1 h2
      · have := (hy _).1 hi
        have := (hy _).1 hi'
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨k - q, ?_, ?_⟩
      · rw [getElem?_kmerAt, ite_eq_left (by omega), show q + (k - q) = k by omega, hy]
        exact Or.inl rfl
      · rw [getElem?_kmerAt, ite_eq_left (by omega), show q + (k - q + 1) = k + 1 by omega, hy]
        exact Or.inr rfl
  have caused : ∀ t : List α,
      (∀ q, ¬ Preserved k t (X ++ List.replicate 2 y ++ X) q ↔ q ≤ k ∧ k + 2 ≤ q + k) →
      CausedBy solid k t (X ++ List.replicate 2 y ++ X) := by
    intro t ht q _
    constructor
    · intro h
      by_contra hP
      exact (key q).2 ((ht q).1 hP) h
    · intro hP
      by_contra h
      exact (ht q).2 ((key q).1 h) hP
  refine ⟨X ++ List.replicate 2 y ++ X, X ++ List.replicate (2 - 1) y ++ X,
    X ++ [y] ++ List.replicate (0 + 1) x ++ y :: X, solid, 2, k,
    ⟨by omega, X, X, y, hu, hv, rfl, rfl⟩, ⟨X ++ [y], y :: X, x, hu', hv', rfl, hr⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine caused _ fun q => ?_
    rw [not_preserved_ins_iff (by omega) hu hv q, hXl]
  · refine caused _ fun q => ?_
    rw [hr, not_preserved_del_iff hu' hv' q]
    simp only [List.length_append, List.length_singleton, hXl]
    omega
  · refine ⟨hk, by simp only [List.length_append, List.length_replicate, hXl]; omega,
      fun q h1 h2 => (key q).2 ⟨h2, by omega⟩,
      Or.inr (by_contra fun h => by have := (key _).1 h; omega),
      Or.inr (by_contra fun h => by have := (key _).1 h; omega)⟩
  · simp only [IsTail, List.length_append, List.length_replicate, hXl]
    omega
  · unfold regionLength
    omega
  · rw [((hy (k + 1)).2 (Or.inr rfl)), ((hy k).2 (Or.inl rfl))]

end Domains.Biology.ComputationalBiology.ErrorRegionSignatures
