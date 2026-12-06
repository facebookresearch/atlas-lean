/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment
public import MathlibExt.Probability.Distributions.BinomialEventCount

/-!
# Fragment-seeding sensitivity for long local alignments

Mashmap2 (Jain, Koren, Dilthey, Phillippy and Aluru 2018, Section 2.1.1) looks for the local
mappings `Q[i..j]` of length at least `l₀` between a query `Q` and a reference `R` by splitting `Q`
into consecutive non-overlapping fragments of length `l₀ / 2`, mapping every fragment end to end
and merging the hits of consecutive fragments. With fragment length `h`, the `t`-th fragment
(`fragment Q h t`) occupies the positions `t h, …, t h + h - 1` of `Q`, and the window of length
`L` that starts at position `a` contains the fragments `t` with `a ≤ t h` and `t h + h ≤ a + L`
(`containedFragments h a L`).

**Counting.** For `h > 0` the contained fragments are the indices `t` with
`⌈a / h⌉ ≤ t < ⌊(a + L) / h⌋` (`containedFragments_eq_Ico`), and their number `N` satisfies
`⌊(L + 1 - h) / h⌋ ≤ N ≤ ⌊(L + 1 - h) / h⌋ + 1` (`div_le_card_containedFragments`,
`card_containedFragments_le`), with `N = ⌊L / h⌋` for a window that starts at a fragment boundary
(`card_containedFragments_of_dvd`); subtraction is natural-number subtraction. For `h = l₀ / 2`
the lower bound is `m = ⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋` (`minContained l₀ L`), the source's
`⌊(|Q_sub| - l₀ / 2 + 1) / (l₀ / 2)⌋` for a window `Q_sub` of length `L ≥ l₀`, and `m ≥ 1` when
`2 ≤ l₀ ≤ L` (`one_le_minContained`).

**Alignment.** An alignment is a `Cslib.Algorithms.Lean.Alignment`, a list of columns, and it is
an alignment of two sequences when `Cslib.Algorithms.Lean.IsAlignment` holds. If an alignment `A`
aligns the window `Q_sub = Q[a..a + L - 1]` to a sequence `Y`, then every contained fragment is
aligned end to end, by a block of consecutive columns of `A`, to an infix of `Y`
(`exists_isAlignment_fragment`), which is a substring of `R` when `Y` is.

**Sensitivity.** If the contained fragments are reported independently, each with probability
`p` (independent measurable events `E t` of a measure `μ`), then the probability that at least
one of them is reported is `1 - (1 - p) ^ N` (`measureReal_biUnion_eq`), and since `N ≥ m` it is
at least `1 - (1 - p) ^ m` (`one_sub_pow_le_measureReal_biUnion`). The theorem
`fragment_seeding_sensitivity` collects these statements for a window of length `L ≥ l₀`. The
bound can be strict: for `l₀ = 4` and the window `Q[0..3]`, `m = 1` but `N = 2`, and for
`p = 1 / 2`, `1 - (1 - p) ^ N = 3 / 4` exceeds `1 - (1 - p) ^ m = 1 / 2`
(`minContained_four_four_lt_card_containedFragments`).

**Merging.** Hits of the consecutive fragments `i, …, j` at the reference begin positions
`pos i, …, pos j` are merged into one local alignment segment when these positions are
nondecreasing and consecutive positions differ by at most `l₀` (`IsMergeableRun`). The segment's
boundaries are its first and last hit, and its score (`segmentScore`) is the mean identity
estimate times the total fragment length `(j - i + 1) h`, which is `h` times the sum of the
identity estimates (`segmentScore_eq`). A run is mergeable exactly when its two parts at an
interior fragment are (`isMergeableRun_iff`), and the begin positions of a mergeable run of
`j - i + 1` fragments span at most `(j - i) l₀` (`IsMergeableRun.pos_le`).

## Main definitions

* `fragment Q h t`: the `t`-th fragment of length `h` of `Q`.
* `containedFragments h a L`: the fragments that lie inside the window of length `L` at `a`.
* `minContained l₀ L`: the guaranteed number `⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋` of fragments.
* `IsMergeableRun pos l₀ i j`: the hits of the fragments `i, …, j` are merged.
* `segmentScore ident h i j`: the score of the merged segment.

## Main results

* `div_le_card_containedFragments`, `card_containedFragments_le`: for `h > 0`, `N` is
  `⌊(L + 1 - h) / h⌋` or one more.
* `minContained_le_card_containedFragments`, `one_le_minContained`: `1 ≤ m ≤ N` for
  `2 ≤ l₀ ≤ L`.
* `exists_isAlignment_fragment`: each contained fragment aligns end to end within the alignment.
* `measureReal_biUnion_eq`, `one_sub_pow_le_measureReal_biUnion`: the probability that some
  contained fragment is reported is `1 - (1 - p) ^ N ≥ 1 - (1 - p) ^ m`.
* `fragment_seeding_sensitivity`: the statements together, for a window of length `L ≥ l₀`.
* `minContained_four_four_lt_card_containedFragments`: an example where `N > m`.
* `segmentScore_eq`, `isMergeableRun_iff`, `IsMergeableRun.pos_le`: merging.

## Implementation notes

The source takes `l₀` even, so that `l₀ / 2` is exact; the statements need only `2 ≤ l₀`, and for
odd `l₀` they use the fragment length `⌊l₀ / 2⌋`. The source computes `p` from the MinHash
read-mapping model of Jain et al. (2017) under its error model (independent, Poisson-distributed
substitutions and indels, independent `k`-mers); here `p` is a parameter and the reports are any
independent events of probability `p`. The error-rate threshold `ε_max` of the local mapping
plays no role in the counting and alignment statements, which hold for every alignment of the
window; it enters only through `p`. Positions are `0`-based, so `Q[a..a + L - 1]` is
`(Q.drop a).take L`.

## References

* C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for
  computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1
  ("Computing local alignment boundaries"), Section 2.1.1 ("Proposed algorithm") and Fig. 1,
  <https://doi.org/10.1093/bioinformatics/bty597>.
* C. Jain et al., "A fast approximate algorithm for mapping long reads to large reference
  databases", in: International Conference on Research in Computational Molecular Biology
  (RECOMB 2017), Springer (2017), 66–81, cited by the source for the probability `p`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FragmentSeedingSensitivity

open MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean (Alignment IsAlignment)

variable {α : Type*}

/-! ### Fragments and windows -/

/-- **Query fragment.** For a query `Q`, a fragment length `h` and an index `t`, the `t`-th
fragment of the split of `Q` into consecutive non-overlapping pieces of length `h` is the block
`Q[t h .. t h + h - 1]` of the letters at the positions `t h, …, t h + h - 1` (`0`-based); it is
shorter, possibly empty, when `Q` ends before position `t h + h - 1`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def fragment (Q : List α) (h t : ℕ) : List α :=
  (Q.drop (t * h)).take h

/-- **Fragments contained in a window.** For a fragment length `h`, a start `a` and a length `L`,
the set of indices `t` of the fragments that lie inside the window of the positions
`a, …, a + L - 1`: those with `a ≤ t h` and `t h + h ≤ a + L`. The indices are searched below
`a + L + 1`, which contains every such index when `h > 0`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def containedFragments (h a L : ℕ) : Finset ℕ :=
  (Finset.range (a + L + 1)).filter fun t => a ≤ t * h ∧ t * h + h ≤ a + L

/-- **Guaranteed number of contained fragments.** For a minimum length `l₀` and a window length
`L ≥ l₀`, the source guarantees `⌊(L - l₀ / 2 + 1) / (l₀ / 2)⌋` fragments of length `l₀ / 2` inside
every window of length `L`. The definition writes this number as `⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋`
with natural-number division and subtraction, so that it is `0` for every `L < l₀ / 2`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def minContained (l₀ L : ℕ) : ℕ :=
  (L + 1 - l₀ / 2) / (l₀ / 2)

/-- **Membership in the contained fragments.** For a fragment length `h > 0`, the `t`-th fragment
lies inside the window of length `L` at `a` exactly when `a ≤ t h` and `t h + h ≤ a + L`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem mem_containedFragments {h a L t : ℕ} (hh : 0 < h) :
    t ∈ containedFragments h a L ↔ a ≤ t * h ∧ t * h + h ≤ a + L := by
  simp only [containedFragments, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ht
  have : t ≤ t * h := Nat.le_mul_of_pos_right t hh
  omega

/-- **Contained fragments form an interval.** For a fragment length `h > 0`, the fragments inside
the window of length `L` at `a` are the indices `t` with `⌈a / h⌉ ≤ t < ⌊(a + L) / h⌋`, where
`⌈a / h⌉ = ⌊(a + h - 1) / h⌋`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem containedFragments_eq_Ico {h a L : ℕ} (hh : 0 < h) :
    containedFragments h a L = Finset.Ico ((a + h - 1) / h) ((a + L) / h) := by
  ext t
  rw [mem_containedFragments hh, Finset.mem_Ico, Nat.div_le_iff_le_mul_add_pred hh,
    Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hh, Nat.mul_comm h t, add_one_mul]
  omega

/-- **Number of contained fragments.** For a fragment length `h > 0`, the window of length `L` at
`a` contains `⌊(a + L) / h⌋ - ⌈a / h⌉` fragments (natural-number subtraction), where
`⌈a / h⌉ = ⌊(a + h - 1) / h⌋`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem card_containedFragments {h a L : ℕ} (hh : 0 < h) :
    (containedFragments h a L).card = (a + L) / h - (a + h - 1) / h := by
  rw [containedFragments_eq_Ico hh, Nat.card_Ico]

/-- **Lower bound on the number of contained fragments.** For a fragment length `h > 0`, every
window of length `L` contains at least `⌊(L + 1 - h) / h⌋` fragments (natural-number subtraction),
whatever its start `a`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, first statement, and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem div_le_card_containedFragments {h a L : ℕ} (hh : 0 < h) :
    (L + 1 - h) / h ≤ (containedFragments h a L).card := by
  rw [card_containedFragments hh]
  rcases Nat.lt_or_ge (L + 1) h with hL | hL
  · rw [Nat.sub_eq_zero_of_le hL.le, Nat.zero_div]
    exact Nat.zero_le _
  · have h3 : ((L + 1 - h) / h + (a + h - 1) / h) * h ≤ a + L := by
      rw [Nat.add_mul]
      calc (L + 1 - h) / h * h + (a + h - 1) / h * h ≤ (L + 1 - h) + (a + h - 1) :=
            Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = a + L := by omega
    have h4 := (Nat.le_div_iff_mul_le hh).2 h3
    generalize (L + 1 - h) / h = x at *
    generalize (a + h - 1) / h = y at *
    generalize (a + L) / h = z at *
    omega

/-- **Upper bound on the number of contained fragments.** For a fragment length `h > 0`, a
window of length `L` contains at most `⌊(L + 1 - h) / h⌋ + 1` fragments (natural-number
subtraction).

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem card_containedFragments_le {h a L : ℕ} (hh : 0 < h) :
    (containedFragments h a L).card ≤ (L + 1 - h) / h + 1 := by
  rw [card_containedFragments hh]
  have h1 := Nat.lt_mul_div_succ (a + h - 1) hh
  have h2 := Nat.lt_mul_div_succ (L + 1 - h) hh
  have h4 : (a + L) / h < (a + h - 1) / h + ((L + 1 - h) / h + 1) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hh, Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_comm _ h,
      Nat.mul_comm _ h]
    rw [Nat.mul_add, mul_one] at h1
    generalize h * ((a + h - 1) / h) = x at *
    generalize h * ((L + 1 - h) / h + 1) = y at *
    omega
  generalize (L + 1 - h) / h = x at *
  generalize (a + h - 1) / h = y at *
  generalize (a + L) / h = z at *
  omega

/-- **Windows that start at a fragment boundary.** For a fragment length `h > 0` dividing the
start `a`, the window of length `L` at `a` contains exactly `⌊L / h⌋` fragments.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem card_containedFragments_of_dvd {h a L : ℕ} (hh : 0 < h) (ha : h ∣ a) :
    (containedFragments h a L).card = L / h := by
  obtain ⟨c, rfl⟩ := ha
  rw [card_containedFragments hh, show h * c + h - 1 = h - 1 + h * c by omega,
    Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt (show h - 1 < h by omega),
    show h * c + L = L + h * c by ring, Nat.add_mul_div_left _ _ hh]
  generalize L / h = z
  omega

/-- **The guaranteed number of fragments is positive.** For `2 ≤ l₀ ≤ L`,
`⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋ ≥ 1`, where `l₀ / 2` is the integer division `⌊l₀ / 2⌋` and the
subtraction is natural-number subtraction.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, first statement, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem one_le_minContained {l₀ L : ℕ} (hl₀ : 2 ≤ l₀) (hL : l₀ ≤ L) : 1 ≤ minContained l₀ L := by
  rw [minContained, Nat.le_div_iff_mul_le (by omega)]
  omega

/-- **Every window contains the guaranteed number of fragments.** For `2 ≤ l₀`, every window of
length `L` contains at least `⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋` fragments of length `l₀ / 2`, whatever
its start `a`, where `l₀ / 2` is the integer division `⌊l₀ / 2⌋` and the subtraction is
natural-number subtraction.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, first statement, and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem minContained_le_card_containedFragments {l₀ a L : ℕ} (hl₀ : 2 ≤ l₀) :
    minContained l₀ L ≤ (containedFragments (l₀ / 2) a L).card :=
  div_le_card_containedFragments (by omega)

/-- **The guaranteed bound can be strict.** For `l₀ = 4` the window `Q[0..3]` of length `4`
contains the `2` fragments `Q[0..1]` and `Q[2..3]` while `⌊(4 + 1 - 2) / 2⌋ = 1`, and for
`p = 1 / 2`, `1 - (1 - p) ^ 2 = 3 / 4` exceeds `1 - (1 - p) ^ 1 = 1 / 2`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem minContained_four_four_lt_card_containedFragments :
    minContained 4 4 = 1 ∧ (containedFragments (4 / 2) 0 4).card = 2 ∧
      1 - (1 - 1 / 2 : ℝ) ^ (containedFragments (4 / 2) 0 4).card = 3 / 4 ∧
      1 - (1 - 1 / 2 : ℝ) ^ minContained 4 4 = 1 / 2 := by
  have h1 : minContained 4 4 = 1 := by decide
  have h2 : (containedFragments (4 / 2) 0 4).card = 2 := by decide
  rw [h1, h2]
  norm_num

/-! ### Fragments along an alignment -/

/-- **Length of a fragment inside the query.** If the `t`-th fragment of length `h` ends inside
`Q`, that is `t h + h ≤ |Q|`, then it has length `h`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem length_fragment {Q : List α} {h t : ℕ} (ht : t * h + h ≤ Q.length) :
    (fragment Q h t).length = h := by
  rw [fragment, List.length_take, List.length_drop]
  omega

/-- **A contained fragment is a block of the window.** If the `t`-th fragment of length `h` lies
inside the window of length `L` at `a`, then the window `W = Q[a..a + L - 1]` is the
concatenation of its first `t h - a` letters, the fragment and its letters from position
`t h - a + h` on.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem take_drop_eq_append_fragment {Q : List α} {h a L t : ℕ}
    (ht : t ∈ containedFragments h a L) :
    (Q.drop a).take L = ((Q.drop a).take L).take (t * h - a) ++ fragment Q h t ++
      ((Q.drop a).take L).drop (t * h - a + h) := by
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ht).2
  have hfrag : (((Q.drop a).take L).drop (t * h - a)).take h = fragment Q h t := by
    rw [List.drop_take, List.drop_drop, List.take_take, fragment,
      show a + (t * h - a) = t * h by omega, Nat.min_eq_left (by omega)]
  rw [← hfrag, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- **Splitting an alignment along its first sequence.** If `A` aligns `u ++ v ++ w` to `Y`, then
`A` is the concatenation of three blocks of columns, the middle block aligns `v` to the letters of
`Y` it contains, and these letters form an infix of `Y`. -/
private theorem exists_block {A : Alignment α} {u v w Y : List α}
    (hA : IsAlignment A (u ++ v ++ w) Y) :
    ∃ A₁ A₂ A₃ : Alignment α, A = A₁ ++ A₂ ++ A₃ ∧
      IsAlignment A₂ v (A₂.filterMap Prod.snd) ∧ A₂.filterMap Prod.snd <:+: Y := by
  obtain ⟨hne, hfst, hsnd⟩ := hA
  obtain ⟨B, A₃, rfl, hB, -⟩ := List.filterMap_eq_append_iff.1 hfst
  obtain ⟨A₁, A₂, rfl, -, h2⟩ := List.filterMap_eq_append_iff.1 hB
  refine ⟨A₁, A₂, A₃, rfl, ⟨fun c hc => hne c (by simp [hc]), h2, rfl⟩, ?_⟩
  rw [← hsnd, List.filterMap_append, List.filterMap_append]
  exact List.infix_append _ _ _

/-- **Each contained fragment aligns end to end within the alignment.** If an alignment `A`
aligns the window `Q[a..a + L - 1]` to a sequence `Y`, and the `t`-th fragment of length `h` lies
inside the window, then `A` is the concatenation of three blocks of consecutive columns whose
middle block aligns the whole fragment to the letters of `Y` it contains, and these letters form
an infix of `Y`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, first statement, and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem exists_isAlignment_fragment {Q Y : List α} {A : Alignment α} {h a L t : ℕ}
    (hA : IsAlignment A ((Q.drop a).take L) Y) (ht : t ∈ containedFragments h a L) :
    ∃ A₁ A₂ A₃ : Alignment α, A = A₁ ++ A₂ ++ A₃ ∧
      IsAlignment A₂ (fragment Q h t) (A₂.filterMap Prod.snd) ∧
      A₂.filterMap Prod.snd <:+: Y := by
  rw [take_drop_eq_append_fragment ht] at hA
  exact exists_block hA

/-! ### Sensitivity -/

/-- **Probability that some fragment is reported.** Let `S` be a finite set of fragments whose
reports are independent measurable events `E t` of a measure `μ`, each of probability `p`. Then
the probability that at least one fragment of `S` is reported is `1 - (1 - p) ^ |S|`
(independence makes `μ` a probability measure, `iIndepSet.isProbabilityMeasure`).

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem measureReal_biUnion_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {S : Finset ℕ} {E : ℕ → Set Ω} {p : ℝ} (hE : ∀ t ∈ S, MeasurableSet (E t))
    (hind : iIndepSet (fun t : S => E t) μ) (hp : ∀ t ∈ S, μ.real (E t) = p) :
    μ.real (⋃ t ∈ S, E t) = 1 - (1 - p) ^ S.card := by
  have := hind.isProbabilityMeasure
  have hF : iIndepSet ((fun t : S => E t) ∘ S.equivFin.symm) μ :=
    hind.precomp S.equivFin.symm.injective
  have h0 := hF.measureReal_ncard_eq (fun k => hE _ (S.equivFin.symm k).2)
    (fun k => hp _ (S.equivFin.symm k).2) 0
  have hset : {ω | {k : Fin S.card | ω ∈ E (S.equivFin.symm k)}.ncard = 0} =
      (⋃ t ∈ S, E t)ᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h t ht hω
      exact h (S.equivFin ⟨t, ht⟩) (by simpa using hω)
    · intro h k hω
      exact h _ (S.equivFin.symm k).2 hω
  rw [hset, probReal_compl_eq_one_sub (Finset.measurableSet_biUnion S hE)] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
    Nat.sub_zero] at h0
  linarith

/-- **Guaranteed sensitivity.** Let `S` be a finite set of at least `m` fragments whose reports
are independent measurable events `E t` of a measure `μ`, each of probability `p`. Then the
probability that at least one fragment of `S` is reported is at least `1 - (1 - p) ^ m`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem one_sub_pow_le_measureReal_biUnion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {S : Finset ℕ} {E : ℕ → Set Ω} {p : ℝ} {m : ℕ}
    (hE : ∀ t ∈ S, MeasurableSet (E t)) (hind : iIndepSet (fun t : S => E t) μ)
    (hp : ∀ t ∈ S, μ.real (E t) = p) (hm : m ≤ S.card) :
    1 - (1 - p) ^ m ≤ μ.real (⋃ t ∈ S, E t) := by
  have := hind.isProbabilityMeasure
  rw [measureReal_biUnion_eq hE hind hp]
  rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · rw [Finset.card_empty, Nat.le_zero.1 hm]
  · have h0 : 0 ≤ p := hp t ht ▸ measureReal_nonneg
    have h1 : p ≤ 1 := hp t ht ▸ measureReal_le_one
    have := pow_le_pow_of_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0) hm
    linarith

/-- **Fragment-seeding sensitivity.** Let `2 ≤ l₀ ≤ L`, let the window `Q[a..a + L - 1]` lie in
`Q` (`a + L ≤ |Q|`), let an alignment `A` align it to a substring `Y` of `R`, and let the
fragments of length `l₀ / 2` inside the window be reported independently, fragment `t` by the
measurable event `E t` of probability `p`. Then the number `N` of these fragments satisfies
`1 ≤ m ≤ N` for `m = ⌊(L - l₀ / 2 + 1) / (l₀ / 2)⌋`; each of them has length `l₀ / 2` and aligns
end to end, by a block of consecutive columns of `A`, to an infix of `Y`, hence to a substring of
`R`; and the probability that at least one of them is reported is
`1 - (1 - p) ^ N ≥ 1 - (1 - p) ^ m`. Here `l₀ / 2` is the integer division `⌊l₀ / 2⌋`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem fragment_seeding_sensitivity {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Q R Y : List α} {A : Alignment α} {l₀ a L : ℕ} {E : ℕ → Set Ω} {p : ℝ}
    (hl₀ : 2 ≤ l₀) (hL : l₀ ≤ L) (hQ : a + L ≤ Q.length)
    (hA : IsAlignment A ((Q.drop a).take L) Y) (hY : Y <:+: R)
    (hE : ∀ t ∈ containedFragments (l₀ / 2) a L, MeasurableSet (E t))
    (hind : iIndepSet (fun t : containedFragments (l₀ / 2) a L => E t) μ)
    (hp : ∀ t ∈ containedFragments (l₀ / 2) a L, μ.real (E t) = p) :
    1 ≤ minContained l₀ L ∧ minContained l₀ L ≤ (containedFragments (l₀ / 2) a L).card ∧
      (∀ t ∈ containedFragments (l₀ / 2) a L, (fragment Q (l₀ / 2) t).length = l₀ / 2 ∧
        ∃ A₁ A₂ A₃ : Alignment α, A = A₁ ++ A₂ ++ A₃ ∧
          IsAlignment A₂ (fragment Q (l₀ / 2) t) (A₂.filterMap Prod.snd) ∧
          A₂.filterMap Prod.snd <:+: Y ∧ A₂.filterMap Prod.snd <:+: R) ∧
      μ.real (⋃ t ∈ containedFragments (l₀ / 2) a L, E t) =
        1 - (1 - p) ^ (containedFragments (l₀ / 2) a L).card ∧
      1 - (1 - p) ^ minContained l₀ L ≤ μ.real (⋃ t ∈ containedFragments (l₀ / 2) a L, E t) := by
  refine ⟨one_le_minContained hl₀ hL, minContained_le_card_containedFragments hl₀,
    fun t ht => ⟨length_fragment ?_, ?_⟩, measureReal_biUnion_eq hE hind hp,
    one_sub_pow_le_measureReal_biUnion hE hind hp (minContained_le_card_containedFragments hl₀)⟩
  · have := (Finset.mem_filter.1 ht).2.2
    omega
  · obtain ⟨A₁, A₂, A₃, h1, h2, h3⟩ := exists_isAlignment_fragment hA ht
    exact ⟨A₁, A₂, A₃, h1, h2, h3, h3.trans hY⟩

/-! ### Merging consecutive fragment hits -/

/-- **Mergeable run of fragment hits.** Let fragment `k` be hit at the reference begin position
`pos k`. The hits of the consecutive fragments `i, …, j` are merged into one local alignment
segment, whose boundaries are the first and the last hit, when `pos i ≤ pos (i + 1) ≤ … ≤ pos j`
and consecutive begin positions differ by at most `l₀`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def IsMergeableRun (pos : ℕ → ℕ) (l₀ i j : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico i j, pos k ≤ pos (k + 1) ∧ pos (k + 1) ≤ pos k + l₀

/-- **Score of a merged segment.** For identity estimates `ident k` of the hits of the fragments
`k = i, …, j` of length `h`, the score of the merged segment is the mean identity estimate times
the total length `(j - i + 1) h` of these fragments.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
noncomputable def segmentScore (ident : ℕ → ℝ) (h i j : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc i j, ident k) / (Finset.Icc i j).card * ((Finset.Icc i j).card * h)

/-- **The score of a merged segment is a sum.** The mean identity estimate of the fragments
`i, …, j` times their total length `(j - i + 1) h` is `h` times the sum of their identity
estimates (both are `0` when `j < i`).

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem segmentScore_eq (ident : ℕ → ℝ) (h i j : ℕ) :
    segmentScore ident h i j = h * ∑ k ∈ Finset.Icc i j, ident k := by
  rw [segmentScore]
  rcases Nat.eq_zero_or_pos (Finset.Icc i j).card with hc | hc
  · rw [Finset.card_eq_zero.1 hc, Finset.sum_empty]
    simp
  · have : ((Finset.Icc i j).card : ℝ) ≠ 0 := by positivity
    field_simp

/-- **Mergeable runs split and join.** For `i ≤ j ≤ k`, the hits of the fragments `i, …, k` are
merged exactly when those of `i, …, j` and those of `j, …, k` are.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem isMergeableRun_iff {pos : ℕ → ℕ} {l₀ i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    IsMergeableRun pos l₀ i k ↔ IsMergeableRun pos l₀ i j ∧ IsMergeableRun pos l₀ j k := by
  simp only [IsMergeableRun, Finset.mem_Ico]
  constructor
  · intro h
    exact ⟨fun n hn => h n ⟨hn.1, by omega⟩, fun n hn => h n ⟨by omega, hn.2⟩⟩
  · rintro ⟨h1, h2⟩ n hn
    rcases Nat.lt_or_ge n j with hn' | hn'
    · exact h1 n ⟨hn.1, hn'⟩
    · exact h2 n ⟨hn', hn.2⟩

/-- **Span of a mergeable run.** If the hits of the fragments `i ≤ j` are merged, then
`pos i ≤ pos j ≤ pos i + (j - i) l₀`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem IsMergeableRun.pos_le {pos : ℕ → ℕ} {l₀ i j : ℕ} (hr : IsMergeableRun pos l₀ i j)
    (hij : i ≤ j) : pos i ≤ pos j ∧ pos j ≤ pos i + (j - i) * l₀ := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hin ih =>
    have hr' := ((isMergeableRun_iff hin (Nat.le_succ n)).1 hr)
    obtain ⟨h1, h2⟩ := ih hr'.1
    obtain ⟨h3, h4⟩ := hr'.2 n (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self n⟩)
    refine ⟨h1.trans h3, ?_⟩
    rw [show n + 1 - i = (n - i) + 1 by omega, Nat.add_mul, one_mul]
    omega

end Domains.Biology.ComputationalBiology.FragmentSeedingSensitivity
