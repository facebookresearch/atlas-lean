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

Source: M. S. Robeson II et al., *RESCRIPt: Reproducible sequence taxonomy reference database
management*, PLoS Computational Biology 17 (2021), e1009581, Methods, “Reference database
benchmarks”. <https://doi.org/10.1371/journal.pcbi.1009581>.
-/

@[expose] public section

namespace CSLibExt.Bioinformatics.TaxonomicEvaluation

variable {Taxon Record : Type*} {R : ℕ}

open Cslib.Algorithms.Lean.SuffixArray (lcp le_lcp_iff lcp_le_left take_eq_of_le_lcp)

/-- Number of consecutive equal ranks, using the library's longest-common-prefix length. -/
abbrev sharedPrefixLen [DecidableEq Taxon] (xs ys : List Taxon) : ℕ := lcp xs ys

/-- Greatest depth shared by the query with any one training label; zero on empty training. -/
def supportedDepth [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (training : Finset Record) (query : Vector Taxon R) : ℕ :=
  training.sup fun s ↦ sharedPrefixLen query.toList (label s).toList

/-- The expected taxonomy is the path from the root to the deepest represented clade. -/
def expectedTaxonomy [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (training : Finset Record) (query : Vector Taxon R) : List Taxon :=
  query.toList.take (supportedDepth label training query)

/-- A positive rank is supported exactly when a training record agrees through that rank. -/
theorem le_supportedDepth_iff [DecidableEq Taxon] {label : Record → Vector Taxon R}
    {training : Finset Record} {query : Vector Taxon R} {n : ℕ} (hn : 0 < n) :
    n ≤ supportedDepth label training query ↔
      n ≤ R ∧ ∃ s ∈ training, query.toList.take n = (label s).toList.take n := by
  unfold supportedDepth
  rw [Finset.le_sup_iff hn]
  simp only [sharedPrefixLen, le_lcp_iff, Vector.length_toList, min_self]
  constructor
  · rintro ⟨s, hs, h, he⟩
    exact ⟨h, s, hs, he⟩
  · rintro ⟨h, s, hs, he⟩
    exact ⟨s, hs, h, he⟩

section Truncation

variable [DecidableEq Taxon] {label : Record → Vector Taxon R} {A B : Finset Record}
  {q : Vector Taxon R}

/-- Training support cannot extend beyond the last rank. -/
theorem supportedDepth_le : supportedDepth label A q ≤ R :=
  Finset.sup_le fun s _ ↦ by
    simpa using lcp_le_left q.toList (label s).toList

/-- The computed depth is the length of the returned path. -/
@[simp] theorem length_expectedTaxonomy :
    (expectedTaxonomy label A q).length = supportedDepth label A q := by
  simp [expectedTaxonomy, Nat.min_eq_left supportedDepth_le]

/-- Truncation never changes an ancestor or switches to a neighboring branch. -/
theorem expectedTaxonomy_prefix : expectedTaxonomy label A q <+: q.toList := List.take_prefix _ _

/-- Retaining more training records cannot reduce the depth of the expected taxonomy. -/
theorem supportedDepth_mono (h : A ⊆ B) : supportedDepth label A q ≤ supportedDepth label B q :=
  Finset.sup_mono h

/-- With more training records the expected path extends the old one. -/
theorem expectedTaxonomy_prefix_of_subset (h : A ⊆ B) :
    expectedTaxonomy label A q <+: expectedTaxonomy label B q :=
  List.take_prefix_take_left (supportedDepth_mono h)

/-- With a nonempty training set, a single training path witnesses the entire returned prefix.
In particular the construction does not assemble a label from ranks of different records. -/
theorem exists_training_prefix (h : A.Nonempty) :
    ∃ s ∈ A, expectedTaxonomy label A q <+: (label s).toList := by
  obtain ⟨s, hs, hd⟩ := A.exists_mem_eq_sup h (fun t ↦ sharedPrefixLen q.toList (label t).toList)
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

/-- Fitting and testing on the whole database supplies the full target for every member.
This is a bound on available resolution, not a guarantee about a classifier's prediction. -/
theorem expectedTaxonomy_of_mem {s : Record} (hs : s ∈ A) :
    expectedTaxonomy label A (label s) = (label s).toList :=
  expectedTaxonomy_eq_full_iff.mpr (.inr ⟨s, hs, rfl⟩)

/-- No training label shares rank one exactly when the query truncates to the root. -/
theorem expectedTaxonomy_eq_nil_iff (hR : 0 < R) : expectedTaxonomy label A q = [] ↔
    ∀ s ∈ A, q.toList.take 1 ≠ (label s).toList.take 1 := by
  rw [← List.length_eq_zero_iff, length_expectedTaxonomy,
    show supportedDepth label A q = 0 ↔ ¬ 1 ≤ supportedDepth label A q by omega,
    le_supportedDepth_iff (by decide : 0 < 1)]
  simp [show 1 ≤ R from hR]

end Truncation

section Folds

variable {K : ℕ}

/-- The test set of fold `k` is the fiber of the fold assignment in the database. -/
def heldOut (db : Finset Record) (fold : Record → Fin K) (k : Fin K) : Finset Record :=
  db.filter fun s ↦ fold s = k

/-- The complementary training records; exclusion is by record, not by label. -/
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

/-- The cross-validated target of a record uses the complement of its own fold. -/
def foldExpectedTaxonomy [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (db : Finset Record) (fold : Record → Fin K) (s : Record) : List Taxon :=
  expectedTaxonomy label (trainingFold db fold (fold s)) (label s)

/-- At positive depth, full resolution on a held-out query is equivalent to an identical
label on a record *outside* its fold; a duplicate in the same fold does not suffice. -/
theorem foldExpectedTaxonomy_eq_full_iff [DecidableEq Taxon] (hR : 0 < R)
    (label : Record → Vector Taxon R) (s : Record) :
    foldExpectedTaxonomy label db fold s = (label s).toList ↔
      ∃ t ∈ db, fold t ≠ fold s ∧ label t = label s := by
  simp only [foldExpectedTaxonomy, expectedTaxonomy_eq_full_iff, hR.ne', false_or,
    mem_trainingFold]
  grind

/-- Coarsening the split can only shorten the supported path **when the new held-out set
contains the old one**. The numbers of folds alone do not imply this containment. -/
theorem foldExpectedTaxonomy_prefix_of_heldOut_subset [DecidableEq Taxon] {J : ℕ}
    (label : Record → Vector Taxon R) (coarse : Record → Fin J) (s : Record)
    (h : heldOut db fold (fold s) ⊆ heldOut db coarse (coarse s)) :
    foldExpectedTaxonomy label db coarse s <+: foldExpectedTaxonomy label db fold s :=
  expectedTaxonomy_prefix_of_subset (Finset.sdiff_subset_sdiff (by rfl) h)

/-- Held-out records whose full label is absent from training. Several records with the same
label can all be singletons *relative to training* when they are all held out together. -/
def singletonQueries [DecidableEq Taxon] (label : Record → Vector Taxon R)
    (db held : Finset Record) : Finset Record :=
  (db ∩ held).filter fun s ↦ ∀ t ∈ db \ held, label t ≠ label s

/-- Enlarging a held-out set preserves every existing training-relative singleton; its
cardinality therefore cannot decrease. No strict increase is guaranteed. -/
theorem singletonQueries_mono [DecidableEq Taxon] (label : Record → Vector Taxon R)
    {small large : Finset Record} (h : small ⊆ large) :
    singletonQueries label db small ⊆ singletonQueries label db large := by
  intro s hs
  obtain ⟨hs, habs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hdb, ha⟩ := Finset.mem_inter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hdb, h ha⟩,
    fun t ht ↦ habs t (Finset.sdiff_subset_sdiff (by rfl) h ht)⟩

/-- At positive depth the singletons are exactly the held-out queries that lose a rank. -/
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

/-- Compare whole prefixes through the requested rank (`0 : Fin R` is rank one). A root-only
expected path has no represented first rank, so the query has no benchmark outcome (`none`),
regardless of the prediction. A nonempty expected path remains scorable even at deeper ranks:
stopping exactly at that clade is correct. -/
def outcomeAtRank [DecidableEq Taxon] (rank : Fin R) (expected predicted : List Taxon) :
    Option RankOutcome :=
  if expected.isEmpty then none else
    let e := expected.take (rank.val + 1)
    let p := predicted.take (rank.val + 1)
    some <| if p = e then .correct
      else if p <+: e then .underclassified
      else if e <+: p then .overclassified
      else .misclassified

/-- Exactly the mathematical root target is outside the benchmark's scoring domain. -/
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

/-- Count each scorable record once, against the target computed without its own fold. Root-only
queries are excluded from all three counts, not counted as correct abstentions or errors. This
reports scores on the supported subset; RESCRIPt's cross-validation rejects an unknown kingdom.
For a scorable query, a wrong-branch or too-deep call contributes both a false positive and a
false negative; stopping early on the right branch contributes only a false negative.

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

/-- Rankwise F-measure is the harmonic mean of precision and recall (zero if both vanish). -/
def RankCounts.fMeasure (c : RankCounts) : ℚ :=
  2 * c.precision * c.recall / (c.precision + c.recall)

/-! ### Companion database summary -/

/-- Relative frequency of an observed group among the records, not among the distinct labels.
For rankwise label frequencies use `group s = (label s).toList.take n`. -/
noncomputable def groupFrequency {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (group : Record → Group) (g : Group) : ℝ :=
  ((db.filter fun s ↦ group s = g).card : ℝ) / db.card

/-- The empirical frequencies on a nonempty database sum to one. -/
theorem sum_groupFrequency {Group : Type*} [DecidableEq Group] {db : Finset Record}
    (h : db.Nonempty) (group : Record → Group) :
    ∑ g ∈ db.image group, groupFrequency db group g = 1 := by
  simp only [groupFrequency, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_image]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.card_pos.ne')

/-- Empirical Shannon entropy in nats, using the natural logarithm as in RESCRIPt. The sum is
over observed groups, so zero-frequency categories do not contribute. On no observations the
empty sum returns zero by convention; there is no empirical probability law in that case. -/
noncomputable def empiricalEntropy {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (group : Record → Group) : ℝ :=
  -∑ g ∈ db.image group, groupFrequency db group g * Real.log (groupFrequency db group g)

/-- All records in a single group carry zero empirical entropy. -/
@[simp] theorem empiricalEntropy_const {Group : Type*} [DecidableEq Group] (db : Finset Record)
    (g : Group) : empiricalEntropy db (fun _ ↦ g) = 0 := by
  rcases db.eq_empty_or_nonempty with rfl | h
  · simp [empiricalEntropy]
  · have hcard : (db.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
    simp [empiricalEntropy, Finset.image_const h, groupFrequency, div_self hcard]

end CSLibExt.Bioinformatics.TaxonomicEvaluation
