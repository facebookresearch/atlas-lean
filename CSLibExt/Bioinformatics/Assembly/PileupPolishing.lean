/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Dedup

/-!
# Fractional-depth pileup polishing

Polypolish (Wick and Holt) corrects base-level errors of a long-read genome assembly with short
reads aligned to it, every alignment of each read being reported, so that reads from the copies of
a repeat are aligned to every copy. This module states its pileup, its fractional read depth and
its two-threshold rule for changing a base call, and proves the properties that make the rule
conservative.

An alignment of a read to the assembly (`ReadAlignment`) is a list of columns of
`Cslib.Algorithms.Lean.Alignment`, each pairing an optional assembly letter with an optional read
letter, starting at assembly position `start`. The column of the `i`-th assembly letter gives the
pileup entry of position `start + i` (`entries`): its read letter, if any, followed by the read
letters of the insertion columns after it, so an entry is a base, a short string for an insertion,
or empty for a deletion. Before the pileup is built, each alignment loses its last entry, every
entry before it equal to it in an unbroken run, and one more entry (`trimEnd`,
`ReadAlignment.pileupEntry`). The pileup at a position `x` (`pileupList`) holds the entries at `x`
of all alignments of all reads, `count reads x ν` counts those equal to `ν`, and `pileup reads x`
lists the distinct ones. A read with `a ≥ 1` alignments adds `1 / a` to the depth of `x` for each
of its alignments that covers `x` (`readDepth`), and the fractional depth `depth reads x` is the sum
over the reads.

With thresholds `φ_val`, `φ_inv` and `n_min` (`Params`, defaults `1 / 2`, `1 / 5` and `5`,
`Params.default`), an entry `ν` is valid at `x` when `count reads x ν > max (φ_val d) n_min` and
invalid when `count reads x ν < φ_inv d`, where `d = depth reads x` (`IsValid`, `IsInvalid`). The
call `cur` at `x` changes to `ν` exactly when `ν` is the only valid entry, `ν ≠ cur`, and every
other entry of the pileup is invalid (`ChangesTo`, `polishedCall`); `polish` applies the rule at
every position of an assembly.

## Main results

* `length_entries`, `trimEnd_prefix`, `ReadAlignment.covers_of_pileupEntry_eq_some`: an alignment
  has one entry per assembly letter, trimming keeps a prefix of the entries, and an alignment
  contributes to the pileup only at positions it covers.
* `count_pos_iff`, `mem_pileup_of_isValid`, `sum_count_pileup`: the counts at `x` are positive
  exactly on the pileup, a valid entry lies in the pileup, and the counts of the pileup add up to
  its size.
* `sum_count_le_depth`, `sum_count_eq_depth`: if every read with an alignment covering `x` has only
  that alignment, the counts at `x` add up to at most the depth, and to the depth when no alignment
  covering `x` is trimmed at `x`.
* `eq_of_isValid_of_isValid`: under the same hypothesis and `φ_val ≥ 1 / 2`, at most one entry is
  valid at `x`.
* `not_isValid_and_not_isInvalid_iff`, `not_isInvalid_of_isValid`: an entry is neither valid nor
  invalid exactly when its count lies between `φ_inv d` and `max (φ_val d) n_min`, and for
  `φ_inv ≤ φ_val` no entry is both.
* `changesTo_iff`: for `φ_inv ≤ φ_val`, the rule changes the call to `ν` exactly when `ν` is valid,
  differs from the call, and every other entry of the pileup is invalid.
* `polishedCall_eq_of_changesTo`, `polishedCall_eq_of_forall_not_changesTo`, `changesTo_unique`:
  the polished call is the entry the rule names, if any, and the current call otherwise.
* `polishedCall_eq_of_not_isValid_of_not_isInvalid`, `polishedCall_eq_of_forall_count_le`: an
  entry of the pileup that is neither valid nor invalid blocks every change, and a position where no
  entry is counted more than `n_min` times keeps its call.
* `polish_eq_self`: an assembly where the rule changes no call is unchanged.
* `readDepth_eq_of_alignsOnceToEach`, `sum_readDepth_eq_one`, `depth_eq_of_copies`,
  `sum_depth_eq_of_copies`, `count_eq_of_copies`: a read aligned once to each of `a` copies of a
  repeat adds depth `1 / a` at each copy and `1` in all; if every read covering a copy is aligned
  once to each copy, the depth at each copy is `N / a` for the number `N` of such reads, the depths
  at the copies add up to `N`, and when the copies hold the same entries every copy counts the
  entries of all `N` reads.

## Notes

* Entries are compared as words over the alphabet `α`. Trimming acts on entries: where the trimmed
  entries are single bases, as in the source's Supplementary Figure S2, these are the terminal run
  of identical bases and one more base. Trimming applies at the end of each alignment, its last
  entries in assembly order, as that figure shows it.
* Depth counts every position an alignment covers, trimmed or not; the pileup holds only the
  entries kept by trimming. Hence the counts at `x` can fall short of the depth where an alignment
  is trimmed at `x`.
* Alignments are given; how a read aligner finds them is not formalized, and the columns need not
  form a valid alignment of anything: only their shape is read.
* The hypotheses `0 < φ_inv < φ_val` and `n_min ≥ 1` of the defaults are not assumed; each theorem
  states the relations it uses.

Source: R. R. Wick and K. E. Holt, "Polypolish: Short-read polishing of long-read bacterial genome
assemblies", *PLOS Computational Biology* 18 (1) (2022), e1009802,
doi:10.1371/journal.pcbi.1009802, PMC8812927: Results, "Implementation", and Supplementary
Figures S1 (the steps of the algorithm), S2 (alignment trimming) and S3 (fractional depth).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.PileupPolishing

open Cslib.Algorithms.Lean (Alignment)

variable {α : Type*}

/-! ### Pileup entries of an alignment -/

/-- **Pileup entries of an alignment.** The entries that the columns `A` of an alignment give, one
for each column with an assembly letter, in order: the read letter of that column, if any, followed
by the read letters of the columns without an assembly letter that come after it, up to the next
column with an assembly letter. Columns without an assembly letter before the first one give no
entry. So an entry is one base, a short string for an insertion, or empty for a deletion.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (read
nucleotides associated with an assembly position; more than one base for an insertion). -/
def entries : Alignment α → List (List α)
  | [] => []
  | (some _, r) :: A => (r.toList ++ (A.takeWhile fun c => c.1.isNone).filterMap Prod.snd) ::
      entries A
  | (none, _) :: A => entries A

/-- **One entry per assembly letter.** The columns of an alignment give as many pileup entries as
they hold assembly letters.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (one
pileup position for each assembly position). -/
theorem length_entries (A : Alignment α) :
    (entries A).length = (A.filterMap Prod.fst).length := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    obtain ⟨a | _, r⟩ := c <;> simp [entries, ih]

/-- **End trimming.** The list `l` without its last element, every element before it equal to it
in an unbroken run, and one more element; the empty list when nothing is left.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S2 (the base at the end of the read, however many times it occurs, and one
more base are trimmed). -/
def trimEnd {β : Type*} [DecidableEq β] (l : List β) : List β :=
  match l.getLast? with
  | none => []
  | some b => ((l.reverse.dropWhile fun c => decide (c = b)).drop 1).reverse

/-- **Trimming keeps a prefix.** The end-trimmed list is a prefix of the list.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Supplementary Figure S2 (bases
are trimmed from the end of each alignment). -/
theorem trimEnd_prefix {β : Type*} [DecidableEq β] (l : List β) : trimEnd l <+: l := by
  unfold trimEnd
  split
  · exact List.nil_prefix
  · rename_i b _
    have h : ((l.reverse.dropWhile fun c => decide (c = b)).drop 1) <:+ l.reverse :=
      (List.drop_suffix _ _).trans (List.dropWhile_suffix _)
    simpa using List.reverse_prefix.mpr h

/-- **Alignment of a read to the assembly.** The columns `columns` of an alignment of a read to the
assembly, each pairing an optional assembly letter with an optional read letter, whose first
assembly letter is at assembly position `start`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (short
reads aligned to the assembly, all alignments of each read reported). -/
structure ReadAlignment (α : Type*) where
  /-- The assembly position of the first assembly letter of the alignment. -/
  start : ℕ
  /-- The columns of the alignment: assembly letter first, read letter second. -/
  columns : Alignment α

namespace ReadAlignment

/-- **Covered position.** An alignment covers the assembly positions of its assembly letters:
`start ≤ x < start + n`, where `n` is the number of its assembly letters.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (the
positions a read covers). -/
def Covers (A : ReadAlignment α) (x : ℕ) : Prop :=
  A.start ≤ x ∧ x < A.start + (A.columns.filterMap Prod.fst).length

instance (A : ReadAlignment α) (x : ℕ) : Decidable (A.Covers x) := by
  unfold Covers; infer_instance

/-- **Pileup entry of an alignment.** The entry that the alignment `A` contributes to the pileup at
assembly position `x`: for `start ≤ x`, the entry with index `x - start` of its end-trimmed entries,
if there is one; none otherwise.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S2 (the pileup is built from the trimmed alignments). -/
def pileupEntry [DecidableEq α] (A : ReadAlignment α) (x : ℕ) : Option (List α) :=
  if A.start ≤ x then (trimEnd (entries A.columns))[x - A.start]? else none

/-- **Pileup entries lie in the alignment.** An alignment contributes an entry to the pileup only
at a position that it covers.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem covers_of_pileupEntry_eq_some [DecidableEq α] {A : ReadAlignment α} {x : ℕ} {ν : List α}
    (h : A.pileupEntry x = some ν) : A.Covers x := by
  unfold pileupEntry at h
  split_ifs at h with hx
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  have hle := (trimEnd_prefix (entries A.columns)).length_le
  rw [length_entries] at hle
  exact ⟨hx, by omega⟩

end ReadAlignment

/-! ### Pileup and fractional depth -/

section Pileup

variable [DecidableEq α]

/-- **Pileup.** The entries at assembly position `x` of all alignments of all reads, with
multiplicity; each read is the list of all its alignments.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S1 (for each position, all the read nucleotides associated with it). -/
def pileupList (reads : List (List (ReadAlignment α))) (x : ℕ) : List (List α) :=
  reads.flatMap fun r => r.filterMap fun A => A.pileupEntry x

/-- **Count of an entry.** The number `c_x(ν)` of alignments whose entry at assembly position `x`
is `ν`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (the
count of a nucleotide in the pileup). -/
def count (reads : List (List (ReadAlignment α))) (x : ℕ) (ν : List α) : ℕ :=
  (pileupList reads x).countP fun μ => decide (μ = ν)

/-- **Entries of the pileup.** The distinct entries of the pileup at assembly position `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (the
nucleotides in the pileup). -/
def pileup (reads : List (List (ReadAlignment α))) (x : ℕ) : List (List α) :=
  (pileupList reads x).dedup

end Pileup

/-- **Fractional depth contributed by a read.** A read with `a` alignments `r` adds `1 / a` to the
depth of assembly position `x` for each of its alignments that covers `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S3 (each alignment contributes `1 / n` depth, `n` the number of alignments of
the read). -/
def readDepth (r : List (ReadAlignment α)) (x : ℕ) : ℚ :=
  ((r.countP fun A => decide (A.Covers x) : ℕ) : ℚ) / r.length

/-- **Fractional depth.** The read depth `d_x` of assembly position `x`: the sum over the reads of
the depth that each contributes.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S3. -/
def depth (reads : List (List (ReadAlignment α))) (x : ℕ) : ℚ :=
  (reads.map fun r => readDepth r x).sum

/-! ### The polishing rule -/

/-- **Thresholds of the rule.** The valid fraction `φ_val` (`fracValid`), the invalid fraction
`φ_inv` (`fracInvalid`) and the minimum count `n_min` (`minDepth`).

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (the
options `--fraction_valid`, `--fraction_invalid` and `--min_depth`). -/
structure Params where
  /-- The valid fraction `φ_val`. -/
  fracValid : ℚ
  /-- The invalid fraction `φ_inv`. -/
  fracInvalid : ℚ
  /-- The minimum count `n_min` of a valid entry. -/
  minDepth : ℕ

/-- **Default thresholds.** `φ_val = 1 / 2`, `φ_inv = 1 / 5` and `n_min = 5`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (50% of
the read depth or five, whichever is greater; 20% of the read depth). -/
def Params.default : Params := ⟨1 / 2, 1 / 5, 5⟩

section Rule

variable [DecidableEq α]

/-- **Valid entry.** An entry `ν` is valid at assembly position `x` when its count exceeds
`max (φ_val d_x) n_min`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (a count
greater than the valid threshold). -/
def IsValid (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (ν : List α) : Prop :=
  max (p.fracValid * depth reads x) (p.minDepth : ℚ) < count reads x ν

instance (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (ν : List α) :
    Decidable (IsValid p reads x ν) := by
  unfold IsValid; infer_instance

/-- **Invalid entry.** An entry `ν` is invalid at assembly position `x` when its count is less than
`φ_inv d_x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (a count
less than the invalid threshold). -/
def IsInvalid (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (ν : List α) : Prop :=
  (count reads x ν : ℚ) < p.fracInvalid * depth reads x

instance (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (ν : List α) :
    Decidable (IsInvalid p reads x ν) := by
  unfold IsInvalid; infer_instance

/-- **The rule changes the call.** The call `cur` at assembly position `x` is changed to `ν` when
`ν` is valid, no other entry of the pileup is valid, `ν` differs from `cur`, and every other entry
of the pileup is invalid. A valid entry always lies in the pileup (`mem_pileup_of_isValid`), so `ν`
is then the only valid entry.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (one and
only one valid nucleotide, which differs from the assembly, all other nucleotides invalid). -/
def ChangesTo (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (cur ν : List α) :
    Prop :=
  IsValid p reads x ν ∧ (∀ μ ∈ pileup reads x, IsValid p reads x μ → μ = ν) ∧ ν ≠ cur ∧
    ∀ μ ∈ pileup reads x, μ ≠ ν → IsInvalid p reads x μ

instance (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (cur ν : List α) :
    Decidable (ChangesTo p reads x cur ν) := by
  unfold ChangesTo; infer_instance

/-- **Polished call.** The call at assembly position `x` after polishing: the entry of the pileup
to which the rule changes the current call `cur`, if there is one, and `cur` otherwise.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S1 (the call is changed to the valid nucleotide; in all other cases it is
left unchanged). -/
def polishedCall (p : Params) (reads : List (List (ReadAlignment α))) (x : ℕ) (cur : List α) :
    List α :=
  ((pileup reads x).find? fun ν => decide (ChangesTo p reads x cur ν)).getD cur

/-- **Polished assembly.** The assembly `asm` after polishing every position: the polished calls
of its positions, each starting from the base at that position, concatenated.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (each
base call in the assembly is assessed). -/
def polish (p : Params) (reads : List (List (ReadAlignment α))) (asm : List α) : List α :=
  (asm.mapIdx fun x b => polishedCall p reads x [b]).flatten

end Rule

/-! ### Repeats -/

/-- **Read aligned once to each copy.** The read `r` has one alignment for each position of `S`,
and each position of `S` is covered by exactly one of its alignments.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S3 (a read aligned to several locations). -/
def AlignsOnceToEach (r : List (ReadAlignment α)) (S : Finset ℕ) : Prop :=
  r.length = S.card ∧ ∀ x ∈ S, (r.countP fun A => decide (A.Covers x)) = 1

instance (r : List (ReadAlignment α)) (S : Finset ℕ) : Decidable (AlignsOnceToEach r S) := by
  unfold AlignsOnceToEach; infer_instance


/-! ### Counts and depth -/

section Counts

variable [DecidableEq α]

/-- **Membership in the pileup.** An entry lies in the pileup at `x` exactly when some alignment of
some read has it as its entry at `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem mem_pileup {reads : List (List (ReadAlignment α))} {x : ℕ} {ν : List α} :
    ν ∈ pileup reads x ↔ ∃ r ∈ reads, ∃ A ∈ r, A.pileupEntry x = some ν := by
  simp [pileup, pileupList]

/-- **Positive counts.** The count of an entry at `x` is positive exactly when the entry lies in the
pileup at `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem count_pos_iff {reads : List (List (ReadAlignment α))} {x : ℕ} {ν : List α} :
    0 < count reads x ν ↔ ν ∈ pileup reads x := by
  simp [count, pileup, List.countP_pos_iff]

/-- **Counts of the pileup.** The counts of the distinct entries of the pileup at `x` add up to the
number of alignments that contribute an entry at `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem sum_count_pileup (reads : List (List (ReadAlignment α))) (x : ℕ) :
    ((pileup reads x).map (count reads x)).sum = (pileupList reads x).length :=
  List.sum_map_count_dedup_eq_length _

/-- **Size of the pileup.** The pileup at `x` holds, for each read, one entry for each of its
alignments that contributes an entry at `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem length_pileupList (reads : List (List (ReadAlignment α))) (x : ℕ) :
    (pileupList reads x).length =
      (reads.map fun r => r.countP fun A => (A.pileupEntry x).isSome).sum := by
  simp [pileupList, List.length_flatMap, List.length_filterMap_eq_countP]

/-- **Count as a sum over reads.** The count of `ν` at `x` is the sum over the reads of the number
of their alignments whose entry at `x` is `ν`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem count_eq_sum (reads : List (List (ReadAlignment α))) (x : ℕ) (ν : List α) :
    count reads x ν =
      (reads.map fun r => r.countP fun A => decide (A.pileupEntry x = some ν)).sum := by
  induction reads with
  | nil => rfl
  | cons r reads ih =>
    simp only [count, pileupList, List.flatMap_cons, List.countP_append] at ih ⊢
    rw [ih, List.map_cons, List.sum_cons, List.countP_filterMap]
    congr 1
    apply List.countP_congr
    intro A _
    cases A.pileupEntry x <;> simp

end Counts

/-- **Nonnegative read depth.** A read contributes a nonnegative depth at every position.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Supplementary Figure S3. -/
theorem readDepth_nonneg (r : List (ReadAlignment α)) (x : ℕ) : 0 ≤ readDepth r x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Nonnegative depth.** The fractional depth of every position is nonnegative.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Supplementary Figure S3. -/
theorem depth_nonneg (reads : List (List (ReadAlignment α))) (x : ℕ) : 0 ≤ depth reads x :=
  List.sum_nonneg (by simpa using fun r _ => readDepth_nonneg r x)

/-! ### Counts against depth -/

section Bounds

variable [DecidableEq α]

private theorem countP_isSome_le_readDepth {r : List (ReadAlignment α)} {x : ℕ}
    (h : (∃ A ∈ r, A.Covers x) → r.length = 1) :
    ((r.countP fun A => (A.pileupEntry x).isSome : ℕ) : ℚ) ≤ readDepth r x := by
  by_cases hc : ∃ A ∈ r, A.Covers x
  · unfold readDepth
    rw [h hc, Nat.cast_one, div_one]
    exact_mod_cast List.countP_mono_left fun A _ hA => by
      obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hA
      simpa using ReadAlignment.covers_of_pileupEntry_eq_some hν
  · simp only [not_exists, not_and] at hc
    have h0 : (r.countP fun A => (A.pileupEntry x).isSome) = 0 := by
      rw [List.countP_eq_zero]
      intro A hA hs
      obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hs
      exact hc A hA (ReadAlignment.covers_of_pileupEntry_eq_some hν)
    rw [h0, Nat.cast_zero]
    exact readDepth_nonneg r x

private theorem countP_isSome_eq_readDepth {r : List (ReadAlignment α)} {x : ℕ}
    (h : (∃ A ∈ r, A.Covers x) → r.length = 1)
    (ht : ∀ A ∈ r, A.Covers x → (A.pileupEntry x).isSome) :
    ((r.countP fun A => (A.pileupEntry x).isSome : ℕ) : ℚ) = readDepth r x := by
  have hcount : (r.countP fun A => (A.pileupEntry x).isSome) =
      r.countP fun A => decide (A.Covers x) := by
    apply List.countP_congr
    intro A hA
    constructor
    · intro hs
      obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hs
      simpa using ReadAlignment.covers_of_pileupEntry_eq_some hν
    · intro hc
      exact ht A hA (by simpa using hc)
  by_cases hc : ∃ A ∈ r, A.Covers x
  · unfold readDepth
    rw [h hc, Nat.cast_one, div_one, hcount]
  · simp only [not_exists, not_and] at hc
    have h0 : (r.countP fun A => decide (A.Covers x)) = 0 :=
      List.countP_eq_zero.mpr fun A hA => by simpa using hc A hA
    unfold readDepth
    rw [hcount, h0]
    simp

/-- **Pileup size against depth.** If every read with an alignment covering `x` has only that
alignment, the pileup at `x` holds at most `d_x` entries.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (reads
aligned to a single location contribute one unit of depth for each position they cover). -/
theorem length_pileupList_le_depth {reads : List (List (ReadAlignment α))} {x : ℕ}
    (hu : ∀ r ∈ reads, (∃ A ∈ r, A.Covers x) → r.length = 1) :
    ((pileupList reads x).length : ℚ) ≤ depth reads x := by
  rw [length_pileupList, Nat.cast_list_sum, List.map_map, depth]
  exact List.sum_le_sum fun r hr => countP_isSome_le_readDepth (hu r hr)

/-- **Counts against depth for uniquely aligned reads.** If every read with an alignment covering
`x` has only that alignment, the counts of the entries of the pileup at `x` add up to at most the
depth `d_x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem sum_count_le_depth {reads : List (List (ReadAlignment α))} {x : ℕ}
    (hu : ∀ r ∈ reads, (∃ A ∈ r, A.Covers x) → r.length = 1) :
    ((pileup reads x).map fun ν => (count reads x ν : ℚ)).sum ≤ depth reads x := by
  have h := sum_count_pileup reads x
  have hc : ((pileup reads x).map fun ν => (count reads x ν : ℚ)).sum =
      (((pileup reads x).map (count reads x)).sum : ℚ) := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [hc, h]
  exact length_pileupList_le_depth hu

/-- **Counts equal depth for uniquely aligned untrimmed reads.** If every read with an alignment
covering `x` has only that alignment, and every alignment covering `x` keeps its entry at `x` after
trimming, the counts of the entries of the pileup at `x` add up to the depth `d_x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem sum_count_eq_depth {reads : List (List (ReadAlignment α))} {x : ℕ}
    (hu : ∀ r ∈ reads, (∃ A ∈ r, A.Covers x) → r.length = 1)
    (ht : ∀ r ∈ reads, ∀ A ∈ r, A.Covers x → (A.pileupEntry x).isSome) :
    ((pileup reads x).map fun ν => (count reads x ν : ℚ)).sum = depth reads x := by
  have h := sum_count_pileup reads x
  have hc : ((pileup reads x).map fun ν => (count reads x ν : ℚ)).sum =
      (((pileup reads x).map (count reads x)).sum : ℚ) := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [hc, h, length_pileupList, Nat.cast_list_sum, List.map_map, depth]
  exact congrArg List.sum (List.map_congr_left fun r hr =>
    countP_isSome_eq_readDepth (hu r hr) (ht r hr))

private theorem countP_add_countP_le {β : Type*} [DecidableEq β] {a b : β} (hab : a ≠ b)
    (l : List β) :
    (l.countP fun c => decide (c = a)) + (l.countP fun c => decide (c = b)) ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases ha : c = a <;> by_cases hb : c = b <;> simp_all <;> omega

end Bounds

/-! ### Valid and invalid entries -/

section Thresholds

variable [DecidableEq α] {p : Params} {reads : List (List (ReadAlignment α))} {x : ℕ}

/-- **Valid entries lie in the pileup.** A valid entry has a positive count, so it is an entry of
the pileup.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem mem_pileup_of_isValid {ν : List α} (h : IsValid p reads x ν) : ν ∈ pileup reads x := by
  rw [← count_pos_iff]
  have : (0 : ℚ) < count reads x ν :=
    lt_of_le_of_lt (le_trans (Nat.cast_nonneg _) (le_max_right _ _)) h
  exact_mod_cast this

/-- **At most one valid entry.** If every read with an alignment covering `x` has only that
alignment and `φ_val ≥ 1 / 2`, two valid entries at `x` are equal.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (valid
threshold of 50% of the read depth). -/
theorem eq_of_isValid_of_isValid (hu : ∀ r ∈ reads, (∃ A ∈ r, A.Covers x) → r.length = 1)
    (hp : 1 / 2 ≤ p.fracValid) {ν μ : List α} (hν : IsValid p reads x ν)
    (hμ : IsValid p reads x μ) : ν = μ := by
  by_contra hne
  have hsum : count reads x ν + count reads x μ ≤ (pileupList reads x).length :=
    countP_add_countP_le hne (pileupList reads x)
  have hd := length_pileupList_le_depth hu
  have h0 := depth_nonneg reads x
  unfold IsValid at hν hμ
  have h1 : (count reads x ν : ℚ) + count reads x μ ≤ (pileupList reads x).length := by
    exact_mod_cast hsum
  have hν' := lt_of_le_of_lt (le_max_left _ _) hν
  have hμ' := lt_of_le_of_lt (le_max_left _ _) hμ
  nlinarith

/-- **Neither valid nor invalid.** An entry `ν` is neither valid nor invalid at `x` exactly when
`φ_inv d_x ≤ c_x(ν) ≤ max (φ_val d_x) n_min`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation"
(nucleotides between the two thresholds). -/
theorem not_isValid_and_not_isInvalid_iff {ν : List α} :
    ¬IsValid p reads x ν ∧ ¬IsInvalid p reads x ν ↔
      p.fracInvalid * depth reads x ≤ count reads x ν ∧
        (count reads x ν : ℚ) ≤ max (p.fracValid * depth reads x) p.minDepth := by
  unfold IsValid IsInvalid
  rw [not_lt, not_lt, and_comm]

/-- **Valid entries are not invalid.** For `φ_inv ≤ φ_val`, a valid entry is not invalid.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem not_isInvalid_of_isValid (hp : p.fracInvalid ≤ p.fracValid) {ν : List α}
    (h : IsValid p reads x ν) : ¬IsInvalid p reads x ν := by
  unfold IsValid at h
  unfold IsInvalid
  rw [not_lt]
  have := mul_le_mul_of_nonneg_right hp (depth_nonneg reads x)
  exact le_of_lt (lt_of_le_of_lt (this.trans (le_max_left _ _)) h)

end Thresholds

/-! ### The polished call -/

section Polish

variable [DecidableEq α] {p : Params} {reads : List (List (ReadAlignment α))} {x : ℕ}
  {cur : List α}

/-- **The rule without its uniqueness clause.** For `φ_inv ≤ φ_val`, the rule changes the call
`cur` at `x` to `ν` exactly when `ν` is valid, `ν ≠ cur`, and every other entry of the pileup is
invalid: no other entry can then be valid.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem changesTo_iff (hp : p.fracInvalid ≤ p.fracValid) {ν : List α} :
    ChangesTo p reads x cur ν ↔
      IsValid p reads x ν ∧ ν ≠ cur ∧ ∀ μ ∈ pileup reads x, μ ≠ ν → IsInvalid p reads x μ := by
  constructor
  · rintro ⟨hv, -, hne, hinv⟩
    exact ⟨hv, hne, hinv⟩
  · rintro ⟨hv, hne, hinv⟩
    refine ⟨hv, fun μ hμ hvμ => ?_, hne, hinv⟩
    by_contra h
    exact not_isInvalid_of_isValid hp hvμ (hinv μ hμ h)

/-- **The rule names at most one entry.** If the rule changes the call `cur` at `x` to `ν` and to
`μ`, then `ν = μ`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (one and
only one valid nucleotide). -/
theorem changesTo_unique {ν μ : List α} (hν : ChangesTo p reads x cur ν)
    (hμ : ChangesTo p reads x cur μ) : ν = μ :=
  hμ.2.1 ν (mem_pileup_of_isValid hν.1) hν.1

/-- **Polished call when the rule applies.** If the rule changes the call `cur` at `x` to `ν`, the
polished call is `ν`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (the
assembly base call is changed to the valid nucleotide). -/
theorem polishedCall_eq_of_changesTo {ν : List α} (h : ChangesTo p reads x cur ν) :
    polishedCall p reads x cur = ν := by
  unfold polishedCall
  have hmem : ν ∈ pileup reads x := mem_pileup_of_isValid h.1
  cases hf : (pileup reads x).find? (fun μ => decide (ChangesTo p reads x cur μ)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using h) (hf ν hmem)
  | some μ =>
    have hμ := List.find?_some hf
    simp only [decide_eq_true_eq] at hμ
    simpa using changesTo_unique hμ h

/-- **Polished call when the rule does not apply.** If the rule changes the call `cur` at `x` to no
entry, the polished call is `cur`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (in all
other cases the assembly base call is left unchanged). -/
theorem polishedCall_eq_of_forall_not_changesTo (h : ∀ ν, ¬ChangesTo p reads x cur ν) :
    polishedCall p reads x cur = cur := by
  unfold polishedCall
  rw [List.find?_eq_none.mpr (fun ν _ => by simpa using h ν)]
  rfl

/-- **An intermediate entry blocks every change.** If some entry of the pileup at `x` is neither
valid nor invalid, the polished call is the current call `cur`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation"
(nucleotides between the two thresholds leave the call unchanged). -/
theorem polishedCall_eq_of_not_isValid_of_not_isInvalid {μ : List α} (hμ : μ ∈ pileup reads x)
    (hv : ¬IsValid p reads x μ) (hi : ¬IsInvalid p reads x μ) :
    polishedCall p reads x cur = cur :=
  polishedCall_eq_of_forall_not_changesTo fun ν hν =>
    hi (hν.2.2.2 μ hμ fun h => hv (by rw [h]; exact hν.1))

/-- **Low counts leave the call.** If no entry of the pileup at `x` is counted more than `n_min`
times, the polished call is the current call `cur`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (a valid
count is greater than five, or the `--min_depth` option). -/
theorem polishedCall_eq_of_forall_count_le
    (h : ∀ ν ∈ pileup reads x, count reads x ν ≤ p.minDepth) :
    polishedCall p reads x cur = cur :=
  polishedCall_eq_of_forall_not_changesTo fun ν hν => by
    have hv := hν.1
    have hle := h ν (mem_pileup_of_isValid hv)
    unfold IsValid at hv
    have : (count reads x ν : ℚ) ≤ p.minDepth := by exact_mod_cast hle
    linarith [le_max_right (p.fracValid * depth reads x) (p.minDepth : ℚ)]

private theorem flatten_mapIdx_eq_self {β : Type*} :
    ∀ (l : List β) (f : ℕ → β → List β), (∀ i (hi : i < l.length), f i l[i] = [l[i]]) →
      (l.mapIdx f).flatten = l
  | [], _, _ => by simp
  | b :: l, f, h => by
    have h0 : f 0 b = [b] := h 0 (by simp)
    rw [List.mapIdx_cons, List.flatten_cons, h0]
    have := flatten_mapIdx_eq_self l (fun i => f (i + 1)) fun i hi =>
      h (i + 1) (by simp [hi])
    simp [this]

/-- **Unchanged assembly.** If the rule changes no call of the assembly `asm`, polishing returns
`asm`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem polish_eq_self {asm : List α}
    (h : ∀ i (hi : i < asm.length), ∀ ν, ¬ChangesTo p reads i [asm[i]] ν) :
    polish p reads asm = asm :=
  flatten_mapIdx_eq_self asm _ fun i hi => polishedCall_eq_of_forall_not_changesTo (h i hi)

end Polish


/-! ### Reads aligned to the copies of a repeat -/

section Copies

/-- **Read depth at a copy.** A read aligned once to each position of `S` adds `1 / |S|` to the
depth of each position of `S`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S3 (each alignment contributes `1 / n` depth). -/
theorem readDepth_eq_of_alignsOnceToEach {r : List (ReadAlignment α)} {S : Finset ℕ} {x : ℕ}
    (hr : AlignsOnceToEach r S) (hx : x ∈ S) : readDepth r x = 1 / S.card := by
  unfold readDepth
  rw [hr.2 x hx, hr.1, Nat.cast_one]

/-- **No depth away from the alignments.** A read none of whose alignments covers `x` adds nothing
to the depth of `x`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation". -/
theorem readDepth_eq_zero {r : List (ReadAlignment α)} {x : ℕ} (h : ∀ A ∈ r, ¬A.Covers x) :
    readDepth r x = 0 := by
  unfold readDepth
  rw [List.countP_eq_zero.mpr fun A hA => by simpa using h A hA]
  simp

/-- **A read adds depth one over its copies.** A read aligned once to each position of a nonempty
set `S` adds depths at the positions of `S` that sum to `1`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Supplementary Figure S3 (the mean
depth is the one obtained if each read had a single alignment). -/
theorem sum_readDepth_eq_one {r : List (ReadAlignment α)} {S : Finset ℕ}
    (hr : AlignsOnceToEach r S) (hS : S.Nonempty) : ∑ x ∈ S, readDepth r x = 1 := by
  rw [Finset.sum_congr rfl fun x hx => readDepth_eq_of_alignsOnceToEach hr hx, Finset.sum_const,
    nsmul_eq_mul]
  have : (S.card : ℚ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  exact mul_one_div_cancel this

/-- **Depth at the copies of a repeat.** Let every read either be aligned once to each position of
`S` or have no alignment covering a position of `S`. Then the depth at each position of `S` is
`N / |S|`, where `N` is the number of reads aligned once to each position of `S`.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S3 (reads aligned to multiple locations contribute fractional depth). -/
theorem depth_eq_of_copies {reads : List (List (ReadAlignment α))} {S : Finset ℕ}
    (hS : ∀ r ∈ reads, AlignsOnceToEach r S ∨ ∀ A ∈ r, ∀ y ∈ S, ¬A.Covers y) {x : ℕ}
    (hx : x ∈ S) :
    depth reads x = ((reads.countP fun r => decide (AlignsOnceToEach r S) : ℕ) : ℚ) / S.card := by
  induction reads with
  | nil => simp [depth]
  | cons r reads ih =>
    have ih' := ih fun r' hr' => hS r' (List.mem_cons_of_mem _ hr')
    simp only [depth, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', List.countP_cons]
    by_cases hr : AlignsOnceToEach r S
    · rw [readDepth_eq_of_alignsOnceToEach hr hx]
      simp only [hr, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · have hmiss := (hS r (by simp)).resolve_left hr
      rw [readDepth_eq_zero fun A hA => hmiss A hA x hx]
      simp [hr]

/-- **Depths at the copies add up to the reads.** Under the hypothesis of `depth_eq_of_copies`, for
nonempty `S` the depths at the positions of `S` add up to the number of reads aligned once to each
position of `S`: each such read adds depth `1` in all (`sum_readDepth_eq_one`).

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and
Supplementary Figure S3 (approximately the read depth of best-match alignment). -/
theorem sum_depth_eq_of_copies {reads : List (List (ReadAlignment α))} {S : Finset ℕ}
    (hS : ∀ r ∈ reads, AlignsOnceToEach r S ∨ ∀ A ∈ r, ∀ y ∈ S, ¬A.Covers y)
    (hne : S.Nonempty) :
    ∑ x ∈ S, depth reads x = ((reads.countP fun r => decide (AlignsOnceToEach r S) : ℕ) : ℚ) := by
  rw [Finset.sum_congr rfl fun x hx => depth_eq_of_copies hS hx, Finset.sum_const, nsmul_eq_mul]
  have : (S.card : ℚ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [mul_comm]
  exact div_mul_cancel₀ _ this

variable [DecidableEq α]

private theorem countP_pileupEntry_of_copies {r : List (ReadAlignment α)} {S : Finset ℕ} {x : ℕ}
    {ν : List α} {o : Option (List α)}
    (hS : AlignsOnceToEach r S ∨ ∀ A ∈ r, ∀ y ∈ S, ¬A.Covers y)
    (he : AlignsOnceToEach r S → ∀ A ∈ r, ∀ y ∈ S, A.Covers y → A.pileupEntry y = o)
    (hx : x ∈ S) :
    (r.countP fun A => decide (A.pileupEntry x = some ν)) =
      if AlignsOnceToEach r S ∧ o = some ν then 1 else 0 := by
  by_cases hr : AlignsOnceToEach r S
  · by_cases ho : o = some ν
    · simp only [hr, ho, and_self, ↓reduceIte]
      rw [← hr.2 x hx]
      apply List.countP_congr
      intro A hA
      simp only [decide_eq_true_eq]
      exact ⟨ReadAlignment.covers_of_pileupEntry_eq_some,
        fun hc => (he hr A hA x hx hc).trans ho⟩
    · simp only [hr, ho, and_false, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro A hA h
      simp only [decide_eq_true_eq] at h
      exact ho ((he hr A hA x hx (ReadAlignment.covers_of_pileupEntry_eq_some h)).symm.trans h)
  · simp only [hr, false_and, ↓reduceIte]
    rw [List.countP_eq_zero]
    intro A hA h
    simp only [decide_eq_true_eq] at h
    exact (hS.resolve_left hr) A hA x hx (ReadAlignment.covers_of_pileupEntry_eq_some h)

/-- **Every copy sees the full count.** Under the hypothesis of `depth_eq_of_copies`, let each read
`r` aligned once to each position of `S` have the same entry `e r` at every position of `S` that
its alignments cover, as at identical copies of a repeat. Then at each position of `S` the count of
`ν` is the number of reads aligned once to each position of `S` with `e r = some ν`, the same at
every copy.

Source: Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation"
(alignments over genomic repeats). -/
theorem count_eq_of_copies {reads : List (List (ReadAlignment α))} {S : Finset ℕ}
    (hS : ∀ r ∈ reads, AlignsOnceToEach r S ∨ ∀ A ∈ r, ∀ y ∈ S, ¬A.Covers y)
    (e : List (ReadAlignment α) → Option (List α))
    (he : ∀ r ∈ reads, AlignsOnceToEach r S → ∀ A ∈ r, ∀ y ∈ S, A.Covers y → A.pileupEntry y = e r)
    {x : ℕ} (hx : x ∈ S) (ν : List α) :
    count reads x ν = reads.countP fun r => decide (AlignsOnceToEach r S ∧ e r = some ν) := by
  rw [count_eq_sum]
  induction reads with
  | nil => rfl
  | cons r reads ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons,
      ih (fun r' hr' => hS r' (List.mem_cons_of_mem _ hr'))
        (fun r' hr' => he r' (List.mem_cons_of_mem _ hr')),
      countP_pileupEntry_of_copies (hS r (by simp)) (he r (by simp)) hx]
    by_cases h : AlignsOnceToEach r S ∧ e r = some ν
    · simp [h]
      omega
    · simp [h]

end Copies

end Cslib.Bioinformatics.Assembly.PileupPolishing
