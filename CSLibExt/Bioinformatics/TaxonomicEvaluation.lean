/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lowest-common-ancestor truncation of expected taxonomy

A `Vector Taxon R` records the ranks from the root to a full label. Its list prefixes are
clades, with `[]` the root. Distinct database records may have identical labels. The expected
taxonomy retains the longest prefix shared with **some** training record, not a prefix shared
with **all** of them. Sequences themselves play no part once their record labels are known.
The operations below assume decidable equality on taxa, records, or group labels wherever they
compare them. Fold assignments take values in `Fin K`; scoring ranks take values in `Fin R`,
with index zero denoting the first rank.

Source: M. S. Robeson II et al., *RESCRIPt: Reproducible sequence taxonomy reference database
management*, PLoS Computational Biology 17 (2021), e1009581, Methods, “Reference database
benchmarks”. <https://doi.org/10.1371/journal.pcbi.1009581>.
-/

@[expose] public section

namespace CSLibExt.Bioinformatics.TaxonomicEvaluation

variable {Taxon Record : Type*} {R : ℕ}

open Cslib.Algorithms.Lean.SuffixArray (lcp le_lcp_iff lcp_le_left take_eq_of_le_lcp)

/-- The maximum length of a common prefix of `query` and any one training label, or zero if
`training` is empty. -/
def supportedDepth [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (training : Finset Record) (query : Vector Taxon R) : ℕ :=
  training.sup fun s ↦ lcp query.toList (label s).toList

/-- The first `supportedDepth label training query` ranks of `query`, in order from the root. -/
def expectedTaxonomy [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (training : Finset Record) (query : Vector Taxon R) : List Taxon :=
  query.toList.take (supportedDepth label training query)

/-- For `0 < n`, the supported depth is at least `n` if and only if `n ≤ R` and some training
label agrees with the query on its first `n` ranks. -/
theorem le_supportedDepth_iff [DecidableEq Taxon] {label : Record → Vector Taxon R}
    {training : Finset Record} {query : Vector Taxon R} {n : ℕ} (hn : 0 < n) :
    n ≤ supportedDepth label training query ↔
      n ≤ R ∧ ∃ s ∈ training, query.toList.take n = (label s).toList.take n := by
  unfold supportedDepth
  rw [Finset.le_sup_iff hn]
  simp only [le_lcp_iff, Vector.length_toList, min_self]
  constructor
  · rintro ⟨s, hs, h, he⟩
    exact ⟨h, s, hs, he⟩
  · rintro ⟨h, s, hs, he⟩
    exact ⟨s, hs, h, he⟩

section Truncation

variable [DecidableEq Taxon] {label : Record → Vector Taxon R} {A B : Finset Record}
  {q : Vector Taxon R}

/-- The depth supported by `A` for query `q` is at most the full label length `R`. -/
theorem supportedDepth_le : supportedDepth label A q ≤ R :=
  Finset.sup_le fun s _ ↦ by
    simpa using lcp_le_left q.toList (label s).toList

/-- The computed depth is the length of the returned path. -/
@[simp] theorem length_expectedTaxonomy :
    (expectedTaxonomy label A q).length = supportedDepth label A q := by
  simp [expectedTaxonomy, Nat.min_eq_left supportedDepth_le]

/-- The expected taxonomy of `q` is a prefix of its full label `q.toList`. -/
theorem expectedTaxonomy_prefix : expectedTaxonomy label A q <+: q.toList := List.take_prefix _ _

/-- If `A ⊆ B`, the depth supported by `A` for `q` is at most the depth supported by `B`. -/
theorem supportedDepth_mono (h : A ⊆ B) : supportedDepth label A q ≤ supportedDepth label B q :=
  Finset.sup_mono h

/-- If `A ⊆ B`, the expected taxonomy of `q` with training set `A` is a prefix of its
expected taxonomy with training set `B`. -/
theorem expectedTaxonomy_prefix_of_subset (h : A ⊆ B) :
    expectedTaxonomy label A q <+: expectedTaxonomy label B q :=
  List.take_prefix_take_left (supportedDepth_mono h)

/-- With a nonempty training set, a single training path witnesses the entire returned prefix.
In particular the construction does not assemble a label from ranks of different records. -/
theorem exists_training_prefix (h : A.Nonempty) :
    ∃ s ∈ A, expectedTaxonomy label A q <+: (label s).toList := by
  obtain ⟨s, hs, hd⟩ := A.exists_mem_eq_sup h (fun t ↦ lcp q.toList (label t).toList)
  have he := take_eq_of_le_lcp hd.le
  refine ⟨s, hs, ?_⟩
  unfold expectedTaxonomy supportedDepth
  rw [he]
  exact List.take_prefix _ _

/-- A full label is returned exactly when a training record carries it, except at depth zero:
there the only possible label is the root, even if training is empty. -/
theorem expectedTaxonomy_eq_full_iff :
    expectedTaxonomy label A q = q.toList ↔ R = 0 ∨ ∃ s ∈ A, label s = q := by
  rw [expectedTaxonomy, List.take_eq_self_iff, Vector.length_toList]
  by_cases h : R = 0
  · simp [h]
  · rw [le_supportedDepth_iff (Nat.pos_of_ne_zero h)]
    have take_full (v : Vector Taxon R) : v.toList.take R = v.toList :=
      List.take_of_length_le v.length_toList.le
    simp [h, take_full, Vector.toList_inj, eq_comm (a := q)]

/-- For `s ∈ A`, the expected taxonomy of `label s` with training set `A` is the full
`(label s).toList`. This bounds the available resolution, not classifier accuracy. -/
theorem expectedTaxonomy_of_mem {s : Record} (hs : s ∈ A) :
    expectedTaxonomy label A (label s) = (label s).toList :=
  expectedTaxonomy_eq_full_iff.mpr (.inr ⟨s, hs, rfl⟩)

/-- If `0 < R`, the expected taxonomy is `[]` if and only if every training label differs
from `q` at the first rank. -/
theorem expectedTaxonomy_eq_nil_iff (hR : 0 < R) : expectedTaxonomy label A q = [] ↔
    ∀ s ∈ A, q.toList.take 1 ≠ (label s).toList.take 1 := by
  rw [← List.length_eq_zero_iff, length_expectedTaxonomy,
    show supportedDepth label A q = 0 ↔ ¬ 1 ≤ supportedDepth label A q by omega,
    le_supportedDepth_iff (by decide : 0 < 1)]
  simp [show 1 ≤ R from hR]

end Truncation

section Folds

variable {K : ℕ}

/-- The records `s ∈ db` for which `fold s = k`. -/
def heldOut (db : Finset Record) (fold : Record → Fin K) (k : Fin K) : Finset Record :=
  db.filter fun s ↦ fold s = k

/-- The set difference `db \ heldOut db fold k`; exclusion is by record, not by label. -/
def trainingFold [DecidableEq Record] (db : Finset Record) (fold : Record → Fin K)
    (k : Fin K) : Finset Record := db \ heldOut db fold k

/-- Every database record belongs to exactly one test fold. -/
theorem existsUnique_heldOut {db : Finset Record} (fold : Record → Fin K) {s : Record}
    (hs : s ∈ db) : ∃! k, s ∈ heldOut db fold k := by
  refine ⟨fold s, Finset.mem_filter.mpr ⟨hs, rfl⟩, ?_⟩
  exact fun _ hk ↦ (Finset.mem_filter.mp hk).2.symm

/-- Distinct folds cannot hold out the same record. -/
theorem disjoint_heldOut (db : Finset Record) (fold : Record → Fin K) {j k : Fin K}
    (h : j ≠ k) : Disjoint (heldOut db fold j) (heldOut db fold k) :=
  Finset.disjoint_filter.mpr fun _ _ hj hk ↦ h (hj.symm.trans hk)

/-- Balanced stratification of a supplied grouping: within each group, fold sizes differ by
at most one. This is a property of the split, not a prerequisite for computing truncations. -/
def Stratified {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (group : Record → Group) (fold : Record → Fin K) : Prop :=
  ∀ g j k, ((heldOut db fold j).filter fun s ↦ group s = g).card ≤
    ((heldOut db fold k).filter fun s ↦ group s = g).card + 1

variable [DecidableEq Record] {db : Finset Record} {fold : Record → Fin K} {k : Fin K}

/-- Training consists of exactly the database records assigned to another fold. -/
@[simp] theorem mem_trainingFold {s : Record} : s ∈ trainingFold db fold k ↔
    s ∈ db ∧ fold s ≠ k := by
  simp only [trainingFold, Finset.mem_sdiff, heldOut, Finset.mem_filter]
  tauto

/-- The held-out and training records form a disjoint cover of the database. -/
theorem heldOut_partition : Disjoint (heldOut db fold k) (trainingFold db fold k) ∧
    heldOut db fold k ∪ trainingFold db fold k = db :=
  ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)⟩

/-- The expected taxonomy of `label s` with training set `trainingFold db fold (fold s)`: the
longest prefix of that label represented outside the fold of `s`, or `[]` if none is represented. -/
def foldExpectedTaxonomy [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (db : Finset Record) (fold : Record → Fin K) (s : Record) : List Taxon :=
  expectedTaxonomy label (trainingFold db fold (fold s)) (label s)

/-- If `0 < R`, the target for `s` is its full label if and only if some `t ∈ db` satisfies
`fold t ≠ fold s` and `label t = label s`. No membership assumption on `s` is needed. -/
theorem foldExpectedTaxonomy_eq_full_iff [DecidableEq Taxon] (hR : 0 < R)
    (label : Record → Vector Taxon R) (s : Record) :
    foldExpectedTaxonomy label db fold s = (label s).toList ↔
      ∃ t ∈ db, fold t ≠ fold s ∧ label t = label s := by
  simp only [foldExpectedTaxonomy, expectedTaxonomy_eq_full_iff, hR.ne', false_or,
    mem_trainingFold]
  grind

/-- If the held-out set for `s` under `fold` is contained in its held-out set under `coarse`,
the target under `coarse` is a prefix of the target under `fold`. Fold count alone is not enough. -/
theorem foldExpectedTaxonomy_prefix_of_heldOut_subset [DecidableEq Taxon] {J : ℕ}
    (label : Record → Vector Taxon R) (coarse : Record → Fin J) (s : Record)
    (h : heldOut db fold (fold s) ⊆ heldOut db coarse (coarse s)) :
    foldExpectedTaxonomy label db coarse s <+: foldExpectedTaxonomy label db fold s :=
  expectedTaxonomy_prefix_of_subset (Finset.sdiff_subset_sdiff (by rfl) h)

/-- The records `s ∈ db ∩ held` whose full label occurs on no record in `db \ held`. Distinct
records with the same label can all qualify when they are held out together. -/
def singletonQueries [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (db held : Finset Record) : Finset Record :=
  (db ∩ held).filter fun s ↦ ∀ t ∈ db \ held, label t ≠ label s

/-- If `small ⊆ large`, every training-relative singleton for `small` is also a singleton
for `large` in the same database. -/
theorem singletonQueries_mono [DecidableEq Taxon] (label : Record → Vector Taxon R)
    {small large : Finset Record} (h : small ⊆ large) :
    singletonQueries label db small ⊆ singletonQueries label db large := by
  intro s hs
  obtain ⟨hs, habs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hdb, ha⟩ := Finset.mem_inter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hdb, h ha⟩,
    fun t ht ↦ habs t (Finset.sdiff_subset_sdiff (by rfl) h ht)⟩

/-- If `0 < R` and `s ∈ db ∩ held`, then `s` is a training-relative singleton if and only
if its expected taxonomy with training set `db \ held` differs from its full label. -/
theorem mem_singletonQueries_iff [DecidableEq Taxon] (hR : 0 < R)
    (label : Record → Vector Taxon R) {held : Finset Record} {s : Record} (hs : s ∈ db ∩ held) :
    s ∈ singletonQueries label db held ↔ expectedTaxonomy label (db \ held) (label s) ≠
      (label s).toList := by
  simp [singletonQueries, hs, expectedTaxonomy_eq_full_iff, hR.ne']

end Folds

/-! ### Scoring predictions against the held-out targets -/

/-- Possible relations of a predicted lineage to the expected one after both are cut at a rank. -/
inductive RankOutcome where
  /-- Exact agreement with the expected lineage, including where it stops. -/
  | correct
  /-- The prediction stops on a proper ancestor of the expected lineage. -/
  | underclassified
  /-- The prediction descends strictly below the expected lineage. -/
  | overclassified
  /-- The prediction and the expected lineage lie on different branches. -/
  | misclassified
  deriving DecidableEq

/-- For `rank : Fin R`, compare both paths after taking their first `rank.val + 1` entries.
An empty expected path gives `none` for every prediction. Otherwise the outcome is `correct`
for equal prefixes, `underclassified` for a predicted proper prefix of the expected one,
`overclassified` for the reverse proper prefix, and `misclassified` for incomparable prefixes. -/
def outcomeAtRank [DecidableEq Taxon] (rank : Fin R) (expected predicted : List Taxon) :
    Option RankOutcome :=
  if expected.isEmpty then none else
    let e := expected.take (rank.val + 1)
    let p := predicted.take (rank.val + 1)
    some <| if p = e then .correct
      else if p <+: e then .underclassified
      else if e <+: p then .overclassified
      else .misclassified

/-- At any `rank : Fin R` and for any prediction, the outcome is `none` if and only if the
expected path is `[]`. -/
@[simp] theorem outcomeAtRank_eq_none_iff [DecidableEq Taxon] (rank : Fin R)
    (expected predicted : List Taxon) : outcomeAtRank rank expected predicted = none ↔
    expected = [] := by
  cases expected <;> simp [outcomeAtRank]

/-- Pooled true positives, false positives and false negatives for one rank. -/
structure RankCounts where
  /-- Number of exactly correct lineages. -/
  tp : ℕ
  /-- Number of overclassifications and wrong-branch predictions. -/
  fp : ℕ
  /-- Number of missed expected lineages (including wrong-branch and too-deep predictions). -/
  fn : ℕ
  deriving DecidableEq

/-- Pool counts at `rank` over the records of `db`, comparing each prediction with that
record's `foldExpectedTaxonomy`. An exact match contributes one TP; an early stop on the correct
branch contributes one FN; an overclassification or wrong-branch call contributes one FP and one
FN. A root-only target contributes nothing to any count. In contrast, RESCRIPt 2024.10.0 raises
`RuntimeError` before scoring when no training label shares the query's first rank; see
`_relabel_stratified_taxonomy` in the tagged implementation:
<https://github.com/bokulich-lab/RESCRIPt/blob/2024.10.0/rescript/cross_validate.py>.

Source: Bokulich et al., *Microbiome* 6 (2018), 90, Methods, “Novel taxon” simulation analysis
and “Performance analyses using simulated reads” (<https://doi.org/10.1186/s40168-018-0470-z>). -/
def rankCounts [DecidableEq Taxon] [DecidableEq Record] {K : ℕ} (label : Record → Vector Taxon R)
    (db : Finset Record) (fold : Record → Fin K) (predicted : Record → List Taxon) (rank : Fin R) :
    RankCounts :=
  let outcome s := outcomeAtRank rank (foldExpectedTaxonomy label db fold s) (predicted s)
  ⟨(db.filter fun s ↦ outcome s = some .correct).card,
   (db.filter fun s ↦ outcome s = some .overclassified ∨ outcome s = some .misclassified).card,
   (db.filter fun s ↦ outcome s ≠ none ∧ outcome s ≠ some .correct).card⟩

/-- Rankwise precision, `TP / (TP + FP)`, with a zero denominator scored as zero. -/
def RankCounts.precision (c : RankCounts) : ℚ := (c.tp : ℚ) / (c.tp + c.fp : ℕ)

/-- Rankwise recall, `TP / (TP + FN)`, with a zero denominator scored as zero. -/
def RankCounts.recall (c : RankCounts) : ℚ := (c.tp : ℚ) / (c.tp + c.fn : ℕ)

/-- Rankwise F-measure, `2 * precision * recall / (precision + recall)`, zero when both vanish. -/
def RankCounts.fMeasure (c : RankCounts) : ℚ :=
  2 * c.precision * c.recall / (c.precision + c.recall)

/-! ### Companion database summary -/

/-- The number of records `s ∈ db` with `group s = g`, divided by `db.card`; the value is
zero for an empty database. For rankwise frequencies, group records by `(label s).toList.take n`. -/
noncomputable def groupFrequency {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (group : Record → Group) (g : Group) : ℝ :=
  ((db.filter fun s ↦ group s = g).card : ℝ) / db.card

/-- If `db` is nonempty, the sum of `groupFrequency db group g` over `g ∈ db.image group`
is one. -/
theorem sum_groupFrequency {Group : Type*} [DecidableEq Group] {db : Finset Record}
    (h : db.Nonempty) (group : Record → Group) :
    ∑ g ∈ db.image group, groupFrequency db group g = 1 := by
  simp only [groupFrequency, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_image]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.card_pos.ne')

/-- Empirical Shannon entropy in nats: the negative sum of `p * Real.log p` over the distinct
observed groups, with `p = groupFrequency db group g`. The empty database gives zero by the
empty-sum convention, not an empirical probability law. -/
noncomputable def empiricalEntropy {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (group : Record → Group) : ℝ :=
  -∑ g ∈ db.image group, groupFrequency db group g * Real.log (groupFrequency db group g)

/-- For a constant grouping `fun _ ↦ g`, empirical entropy is zero, even if `db` is empty. -/
@[simp] theorem empiricalEntropy_const {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (g : Group) : empiricalEntropy db (fun _ ↦ g) = 0 := by
  rcases db.eq_empty_or_nonempty with rfl | h
  · simp [empiricalEntropy]
  · have hcard : (db.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
    simp [empiricalEntropy, Finset.image_const h, groupFrequency, div_self hcard]

end CSLibExt.Bioinformatics.TaxonomicEvaluation
