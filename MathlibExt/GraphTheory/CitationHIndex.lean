/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import MathlibExt.Combinatorics.SimpleGraph.HIndexCoreness
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sensitivity of the h-index of a citation corpus

Pairs run from the citing work to the cited work. Distinct observations of the same pair
count only once. Once records have been resolved, uncertainty about missing links can be
specified by a finite set of possible pairs, without changing the target corpus.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ReferenceRowsCitationCountsWanted

/-- The set of observed citing-to-cited work pairs supported by admitted rows, with sources in
`S`, targets in `P`, and self-links excluded. `resolve` gives the source and target work keys. -/
noncomputable def citationPairs {Work Row : Type*} (P S : Finset Work) (rows : Set Row)
    (resolve : Row → Work × Work) : Finset (Work × Work) := by
  classical
  exact (S.product P).filter fun e => e.1 ≠ e.2 ∧ ∃ r ∈ rows, resolve r = e

/-- The observed work-level citation count assigns every target in the finite corpus `P` the
number of distinct eligible sources in `S` with an incoming pair in `citationPairs`. Multiple
supporting rows give one unit-weight pair. Sources may lie outside `P`; distinct works by the same
creator remain eligible. A target with no observed eligible incoming pair has count zero.

When reporting `P`, `S`, and the admitted rows, specify database coverage, document types,
snapshot, and citing-publication window. Zero describes absence of observed eligible citations
under that policy, without asserting absence of citations elsewhere or complete database coverage.
Finiteness of `P` and `S` and exclusion of self-links are the counting policy of this definition.

Source: *The OpenCitations Index: description of a database providing open citation data*,
[“Representing citation data,” Fig. 1 and the citing/cited entity descriptions; “Provenance,
change tracking, and dataset metadata”](https://doi.org/10.1007/s11192-024-05160-7). -/
noncomputable def observedCitationCount {Work Row : Type*} [DecidableEq Work]
    (P S : Finset Work) (rows : Set Row) (resolve : Row → Work × Work) :
    { c : ↥P → ℕ // ∀ p : ↥P,
      c p = (S.filter fun s => (s, (p : Work)) ∈ citationPairs P S rows resolve).card } :=
  ⟨fun p ↦ (S.filter fun s ↦ (s, (p : Work)) ∈ citationPairs P S rows resolve).card,
    fun _ ↦ rfl⟩

end MathlibExt.GraphTheory.ReferenceRowsCitationCountsWanted

namespace MathlibExt.GraphTheory.Bibliometrics

open Finset ReferenceRowsCitationCountsWanted

private theorem eligiblePairs {W Row : Type*} (P S : Finset W) (rows : Set Row)
    (resolve : Row → W × W) : citationPairs P S rows resolve ⊆ S.product P := by
  classical
  exact Finset.filter_subset ..

variable {W : Type*} [DecidableEq W]

local notation "fiber(" E "," v ")" => Finset.filter (fun e ↦ Prod.snd e = v) E
local notation "cnt(" E "," v ")" => Finset.card (fiber(E, v))

/-- **H-index of a fixed corpus of works.** For a finite corpus $P$ and a finite set $E$ of
distinct directed citing-to-cited work pairs, take the largest $h$ for which at least $h$
targets in $P$ have at least $h$ incoming pairs. Targets with no observations remain in $P$.

Source: J. E. Hirsch, *An index to quantify an individual's scientific research output*,
[definition before Eq. (1), p. 16569](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/),
for the threshold on an individual's papers. Here the targets can be any fixed corpus, and
counts come from distinct admitted pairs rather than from an assumed complete citation record. -/
noncomputable def corpusHIndex (P : Finset W) (E : Finset (W × W)) : ℕ :=
  P.hIndex (fun v ↦ (cnt(E, v) : ℝ))

private theorem threshold (P : Finset W) (E : Finset (W × W)) (k : ℕ) :
    k ≤ corpusHIndex P E ↔ k ≤ (P.filter fun v ↦ k ≤ cnt(E, v)).card := by
  simp only [corpusHIndex, le_hIndex_iff, Nat.cast_le]

/-- **H-index threshold on resolved reference rows.** For finite sets of targets and eligible
sources, the corpus index is at least $k$ exactly when $k$ or more targets each have $k$ or
more distinct observed citing works. Rows resolving to the same pair count once, and self-links
are excluded. The criterion includes $k=0$ and an empty corpus.

Sources:
- J. E. Hirsch, *An index to quantify an individual's scientific research output*,
  [p. 16569, definition before Eq. (1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/), for the individual threshold.
- *The OpenCitations Index: description of a database providing open citation data*,
  [“Representing citation data,” Fig. 1](https://doi.org/10.1007/s11192-024-05160-7), for directed, deduplicated citation links.
  Neither source specifies the fixed eligibility and self-link policies used here. -/
theorem corpusHIndex_rows_iff {Row : Type*} (P S : Finset W) (rows : Set Row)
    (resolve : Row → W × W) (k : ℕ) :
    k ≤ corpusHIndex P (citationPairs P S rows resolve) ↔
      k ≤ (P.attach.filter fun p ↦ k ≤ (observedCitationCount P S rows resolve).val p).card := by
  let E := citationPairs P S rows resolve
  have count (v : P) : (observedCitationCount P S rows resolve).val v = cnt(E, v.val) := by
    rw [(observedCitationCount P S rows resolve).property]
    refine card_bij (fun s _ ↦ (s, v.val)) ?_ (fun _ _ _ _ e ↦ congrArg Prod.fst e) ?_
    · intro s hs; exact mem_filter.mpr ⟨(mem_filter.mp hs).2, rfl⟩
    · rintro ⟨s, p⟩ hp; obtain ⟨he, rfl⟩ := mem_filter.mp hp
      have prod := mem_product.mp (eligiblePairs P S rows resolve he)
      exact ⟨s, mem_filter.mpr ⟨prod.1, he⟩, rfl⟩
  rw [threshold]; simp_rw [count]
  have equal : (P.attach.filter fun p ↦ k ≤ cnt(E, p.val)).card =
      (P.filter fun v ↦ k ≤ cnt(E, v)).card := by
    apply card_bij (fun a _ ↦ a.val)
    · intro a ha; exact mem_filter.mpr ⟨a.property, (mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ h ↦ Subtype.ext h
    · intro v hv
      exact ⟨⟨v, (mem_filter.mp hv).1⟩, mem_filter.mpr ⟨mem_attach .., (mem_filter.mp hv).2⟩, rfl⟩
  rw [equal]

private theorem count_mono {E F : Finset (W × W)} (h : E ⊆ F) (v : W) : cnt(E, v) ≤ cnt(F, v) :=
  card_le_card (filter_subset_filter _ h)

private theorem more {E F : Finset (W × W)} (P : Finset W) (h : E ⊆ F) :
    corpusHIndex P E ≤ corpusHIndex P F :=
  hIndex_mono (fun v _ ↦ by exact_mod_cast count_mono h v)

private theorem count_insert (E : Finset (W × W)) (e : W × W) (v : W) :
    cnt(insert e E, v) = cnt(E, v) + if e ∉ E ∧ e.2 = v then 1 else 0 := by
  by_cases present : e ∈ E
  · simp [present]
  · by_cases hit : e.2 = v <;> simp [filter_insert, present, hit]

/-- **Exact effect of one distinct citation link.** In a fixed finite corpus with index $h$,
inserting a pair never decreases the index and raises it by at most one. It raises it exactly
when the pair is new, its target is in the corpus with old count $h$, and exactly $h$ targets
already had at least $h+1$ incoming links. A repeated pair therefore cannot change the index.

Source: A. Quesada, *Monotonicity and the Hirsch index*,
[§2, A2 and §3, Remark 3.1, p. 3 of the 2008 author version](https://gandalf.fee.urv.cat/professors/AntonioQuesada/152.2.pdf#page=3),
for monotonicity on citation vectors. The sharp single-pair change criterion is not stated in
the source and is proved here. -/
theorem corpusHIndex_insert (P : Finset W) (E : Finset (W × W)) (e : W × W) :
    let h := corpusHIndex P E
    let J := P.filter fun v ↦ h + 1 ≤ cnt(E, v)
    h ≤ corpusHIndex P (insert e E) ∧ corpusHIndex P (insert e E) ≤ h + 1 ∧
    (corpusHIndex P (insert e E) = h + 1 ↔ e ∉ E ∧ e.2 ∈ P ∧ cnt(E, e.2) = h ∧ J.card = h) := by
  intro h J
  let next := corpusHIndex P (insert e E)
  have less : J.card ≤ h := by
    by_contra! high
    exact (Nat.not_succ_le_self h) ((threshold P E (h + 1)).mpr high)
  have ceiling : next ≤ h + 1 := by
    by_contra! high
    have many := (threshold P (insert e E) (h + 2)).mp high
    have sub : (P.filter fun v ↦ h + 2 ≤ cnt(insert e E, v)) ⊆ J := by
      intro v hv; obtain ⟨hin, good⟩ := mem_filter.mp hv; rw [count_insert] at good
      exact mem_filter.mpr ⟨hin, by split at good <;> omega⟩
    have := card_le_card sub; omega
  refine ⟨more P (subset_insert ..), ceiling, ?_⟩
  have jump : next = h + 1 ↔ h + 1 ≤ (P.filter fun v ↦ h + 1 ≤ cnt(insert e E, v)).card := by
    rw [← threshold]; exact ⟨fun he ↦ he.ge, fun le ↦ ceiling.antisymm le⟩
  rw [show corpusHIndex P (insert e E) = next from rfl, jump]
  by_cases crit : e ∉ E ∧ e.2 ∈ P ∧ cnt(E, e.2) = h
  · have eq : (P.filter fun v ↦ h + 1 ≤ cnt(insert e E, v)) = insert e.2 J := by
      ext v; by_cases he : e.2 = v
      · subst v; simp [count_insert, crit.1, crit.2.1, crit.2.2, J]
      · simp [count_insert, he, Ne.symm he, J]
    have out : e.2 ∉ J := by simp [J, crit.2.2]
    rw [eq, card_insert_of_notMem out]; simp [crit.1, crit.2.1, crit.2.2]; omega
  · have eq : (P.filter fun v ↦ h + 1 ≤ cnt(insert e E, v)) = J := by
      ext v; simp only [J, mem_filter, count_insert]; by_cases he : e.2 = v
      · subst v; by_cases inE : e ∈ E <;> by_cases inP : e.2 ∈ P <;> simp_all; omega
      · simp [he]
    rw [eq]; constructor
    · omega
    · rintro ⟨a, b, c, _⟩; exact (crit ⟨a, b, c⟩).elim

private theorem witnesses (P : Finset W) (E : Finset (W × W)) (k : ℕ) :
    k ≤ corpusHIndex P E ↔ ∃ T ⊆ P, T.card = k ∧ ∀ v ∈ T, k ≤ cnt(E, v) := by
  rw [threshold]; constructor
  · intro h; obtain ⟨T, sub, card⟩ := exists_subset_card_eq h
    exact ⟨T, sub.trans (filter_subset ..), card, fun v hv ↦ (mem_filter.mp (sub hv)).2⟩
  · rintro ⟨T, sub, rfl, good⟩; exact card_le_card (fun v hv ↦ mem_filter.mpr ⟨sub hv, good v hv⟩)

private theorem fiber_union (E F : Finset (W × W)) (v : W) :
    fiber(E ∪ F, v) = fiber(E, v) ∪ fiber(F, v) := by ext; simp [or_and_right]

private theorem fiber_diff (E F : Finset (W × W)) (v : W) :
    fiber(E \ F, v) = fiber(E, v) \ fiber(F, v) := by ext; simp; tauto

/-- **Exact link budget for reaching a corpus h-index threshold.** Let $E\subseteq U$ be
finite sets of observed and possible citation pairs on a fixed target corpus $P$. At most $b$
new pairs suffice to reach index at least $k$ exactly when one can choose $k$ distinct targets
that can each reach count $k$ in $U$ and whose current deficits sum to at most $b$. Each
deficit is $\max(0,k-c_E(v))$. A source may cite several different targets; the same pair
cannot be counted twice. The test includes the empty corpus and unattainable thresholds.

Source: J. E. Hirsch, *An index to quantify an individual's scientific research output*,
[definition before Eq. (1), p. 16569](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/),
for the index threshold. The necessary and sufficient finite-pair budget criterion is not
stated in that source and is proved here. -/
theorem corpusHIndex_completion_iff (P : Finset W) (E U : Finset (W × W)) (obs : E ⊆ U)
    (k b : ℕ) :
    (∃ A ⊆ U \ E, A.card ≤ b ∧ k ≤ corpusHIndex P (E ∪ A)) ↔
    ∃ T ⊆ P, T.card = k ∧ (∀ v ∈ T, k ≤ cnt(U, v)) ∧ (∑ v ∈ T, (k - cnt(E, v))) ≤ b := by
  constructor
  · rintro ⟨A, opts, budget, reached⟩
    obtain ⟨T, sub, size, good⟩ := (witnesses P _ k).mp reached
    have all : E ∪ A ⊆ U := union_subset obs (opts.trans sdiff_subset)
    refine ⟨T, sub, size, fun v hv ↦ (good v hv).trans (count_mono all v), ?_⟩
    calc
      _ ≤ ∑ v ∈ T, cnt(A, v) := by
        apply sum_le_sum; intro v hv; have h := good v hv; rw [fiber_union] at h
        have le := card_union_le (fiber(E, v)) (fiber(A, v)); omega
      _ = (A.filter fun e ↦ e.2 ∈ T).card := sum_card_fiberwise_eq_card_filter ..
      _ ≤ b := (card_filter_le ..).trans budget
  · rintro ⟨T, sub, size, room, budget⟩
    have select (v : T) : ∃ L ⊆ fiber(U \ E, v.val), L.card = k - cnt(E, v.val) := by
      apply exists_subset_card_eq
      rw [fiber_diff, card_sdiff_of_subset (filter_subset_filter _ obs)]
      exact Nat.sub_le_sub_right (room v v.property) _
    choose L allow number using select
    let A := T.attach.biUnion L
    have opts : A ⊆ U \ E := by
      intro e he; obtain ⟨v, _, h⟩ := mem_biUnion.mp he; exact (mem_filter.mp (allow v h)).1
    refine ⟨A, opts, ?_, (witnesses P _ k).mpr ⟨T, sub, size, ?_⟩⟩
    · calc
        A.card ≤ ∑ v ∈ T.attach, (L v).card := card_biUnion_le
        _ = ∑ v ∈ T, (k - cnt(E, v)) := by
          simp only [number]; exact sum_attach T (fun v ↦ k - cnt(E, v))
        _ ≤ _ := budget
    · intro v hv
      let w : T := ⟨v, hv⟩
      have dis : Disjoint (fiber(E, v)) (L w) := by
        apply Finset.disjoint_left.mpr; intro e he he'
        exact (mem_sdiff.mp (mem_filter.mp (allow w he')).1).2 (mem_filter.mp he).1
      have keep : (fiber(E, v)) ∪ L w ⊆ fiber(E ∪ A, v) := by
        rw [fiber_union]; apply union_subset_union_right
        intro e he; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨w, mem_attach .., he⟩,
          (mem_filter.mp (allow w he)).2⟩
      have cmp := card_le_card keep; rw [card_union_of_disjoint dis, number] at cmp
      change cnt(E, v) + (k - cnt(E, v)) ≤ _ at cmp; omega

/-- **Exact link budget for losing a corpus h-index threshold.** For $k>0$, an audit may
retract at most $b$ distinct observed pairs. It can reduce the index below $k$ exactly when
one can select enough of the currently qualifying targets to leave fewer than $k$ others,
with total retraction cost at most $b$. A qualifying target of count $c$ costs $c-k+1$ links
to bring below the threshold. This counts distinct pairs, not supporting database rows.

Source: J. E. Hirsch, *An index to quantify an individual's scientific research output*,
[definition before Eq. (1), p. 16569](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/),
for the threshold on counts. The exact retraction criterion for a finite corpus is not stated
in the source and is proved here. -/
theorem corpusHIndex_retraction_iff (P : Finset W) (E : Finset (W × W)) (k b : ℕ) (pos : 0 < k) :
    let Q := P.filter (fun v ↦ k ≤ cnt(E, v))
    (∃ R ⊆ E, R.card ≤ b ∧ corpusHIndex P (E \ R) < k) ↔
      ∃ T ⊆ Q, (Q \ T).card < k ∧ (∑ v ∈ T, (cnt(E, v) + 1 - k)) ≤ b := by
  intro Q
  have diff (R : Finset (W × W)) (inside : R ⊆ E) (v : W) :
      cnt(E \ R, v) = cnt(E, v) - cnt(R, v) := by
    rw [fiber_diff, card_sdiff_of_subset (filter_subset_filter _ inside)]
  constructor
  · rintro ⟨R, inside, budget, low⟩
    let Q' := P.filter (fun v ↦ k ≤ cnt(E \ R, v))
    have below : Q' ⊆ Q := by
      intro v hv; obtain ⟨hp, h⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hp, h.trans (count_mono sdiff_subset v)⟩
    have small : Q'.card < k := lt_of_not_ge fun h ↦ low.not_ge ((threshold P _ k).mpr h)
    refine ⟨Q \ Q', sdiff_subset, ?_, ?_⟩
    · have eq : Q \ (Q \ Q') = Q' := by ext v; simp only [mem_sdiff]; constructor <;> grind
      simpa only [eq] using small
    · calc
        _ ≤ ∑ v ∈ Q \ Q', cnt(R, v) := by
          apply sum_le_sum; intro v hv; obtain ⟨old, fail⟩ := mem_sdiff.mp hv
          have h : ¬ k ≤ cnt(E \ R, v) := fun le ↦ fail (mem_filter.mpr ⟨(mem_filter.mp old).1, le⟩)
          rw [diff R inside] at h; omega
        _ = _ := sum_card_fiberwise_eq_card_filter ..
        _ ≤ _ := (card_filter_le ..).trans budget
  · rintro ⟨T, sub, small, budget⟩
    have select (v : T) : ∃ L ⊆ fiber(E, v.val), L.card = cnt(E, v.val) + 1 - k :=
      exists_subset_card_eq (by omega)
    choose L allow number using select
    let R := T.attach.biUnion L
    have inside : R ⊆ E := by
      intro e he; obtain ⟨v, _, h⟩ := mem_biUnion.mp he; exact (mem_filter.mp (allow v h)).1
    refine ⟨R, inside, ?_, lt_of_not_ge (fun h ↦ ?_)⟩
    · calc
        R.card ≤ ∑ v ∈ T.attach, (L v).card := card_biUnion_le
        _ = _ := by simp only [number]; exact sum_attach T (fun v ↦ cnt(E, v) + 1 - k)
        _ ≤ _ := budget
    · have many := (threshold P _ k).mp h
      have remain : (P.filter fun v ↦ k ≤ cnt(E \ R, v)) ⊆ Q \ T := by
        intro v hv; obtain ⟨hp, hcount⟩ := mem_filter.mp hv
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp, hcount.trans (count_mono sdiff_subset v)⟩,
          fun hit ↦ ?_⟩
        let w : T := ⟨v, hit⟩
        have used : L w ⊆ fiber(R, v) := fun e he ↦ mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨w, mem_attach .., he⟩, (mem_filter.mp (allow w he)).2⟩
        have cmp := card_le_card used; rw [number] at cmp
        change cnt(E, v) + 1 - k ≤ cnt(R, v) at cmp
        rw [diff R inside] at hcount; omega
      exact small.not_ge (many.trans (card_le_card remain))

/-- **Rank test for the corpus h-index.** List all targets of a finite corpus in nonincreasing
order of their distinct incoming counts, breaking ties arbitrarily. The corpus index is at
least the one-based rank $i+1$ exactly when the work at that rank has at least $i+1$ incoming
pairs. The empty corpus has index zero.

Source: A. Quesada, *Monotonicity and the Hirsch index*,
[§2, Definition 2.2, p. 2 of the 2008 author version](https://gandalf.fee.urv.cat/professors/AntonioQuesada/152.2.pdf#page=2),
for sorted citation vectors and the empty vector. The targets here need not share an author. -/
theorem corpusHIndex_rank_iff (P : Finset W) (E : Finset (W × W)) (order : Fin P.card ≃ P)
    (sorted : Antitone (fun i ↦ cnt(E,(order i).val))) :
    corpusHIndex (∅ : Finset W) E = 0 ∧ ∀ i : Fin P.card,
      i.val + 1 ≤ corpusHIndex P E ↔ i.val + 1 ≤ cnt(E,(order i).val) := by
  refine ⟨hIndex_empty, fun i ↦ ?_⟩
  let work := fun j ↦ (order j).val
  have inj : Function.Injective work := Subtype.val_injective.comp order.injective
  rw [threshold]; constructor
  · intro many; by_contra! few
    have before : (P.filter fun v ↦ i.val + 1 ≤ cnt(E, v)) ⊆ (Finset.Iio i).image work := by
      intro v hv; obtain ⟨hp, count⟩ := mem_filter.mp hv
      obtain ⟨j, eq⟩ := order.surjective ⟨v, hp⟩
      have hj : work j = v := congrArg Subtype.val eq
      refine mem_image.mpr ⟨j, mem_Iio.mpr (lt_of_not_ge (fun late ↦ ?_)), hj⟩
      have h := sorted late; change cnt(E, work j) ≤ cnt(E,(order i).val) at h
      rw [hj] at h; omega
    have le := card_le_card before; rw [card_image_of_injective _ inj, Fin.card_Iio] at le; omega
  · intro plenty
    have all : (Finset.Iic i).image work ⊆ P.filter (fun v ↦ i.val + 1 ≤ cnt(E, v)) := by
      rintro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨(order j).property, plenty.trans (sorted (mem_Iic.mp hj))⟩
    have le := card_le_card all; simpa only [card_image_of_injective _ inj, Fin.card_Iic] using le

private theorem row_update {Row : Type*} (P S : Finset W) (rows : Set Row)
    (resolve : Row → W × W) (r : Row) :
    citationPairs P S (insert r rows) resolve =
      if (resolve r).1 ∈ S ∧ (resolve r).2 ∈ P ∧ (resolve r).1 ≠ (resolve r).2 then
        insert (resolve r) (citationPairs P S rows resolve)
      else citationPairs P S rows resolve := by
  classical
  by_cases h : (resolve r).1 ∈ S ∧ (resolve r).2 ∈ P ∧ (resolve r).1 ≠ (resolve r).2
  · rw [ite_eq_left h]; ext e
    simp only [citationPairs, mem_filter, Set.mem_insert_iff, mem_insert]
    constructor
    · rintro ⟨prod, different, row, (rfl | old), eq⟩
      · exact Or.inl eq.symm
      · exact Or.inr ⟨prod, different, row, old, eq⟩
    · rintro (rfl | ⟨prod, different, row, old, eq⟩)
      · exact ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, r, Or.inl rfl, rfl⟩
      · exact ⟨prod, different, row, Or.inr old, eq⟩
  · rw [ite_eq_right h]; ext e
    simp only [citationPairs, mem_filter, Set.mem_insert_iff]
    constructor
    · rintro ⟨prod, different, row, (rfl | old), eq⟩
      · subst e; exact (h ⟨(mem_product.mp prod).1, (mem_product.mp prod).2, different⟩).elim
      · exact ⟨prod, different, row, old, eq⟩
    · rintro ⟨prod, different, row, old, eq⟩; exact ⟨prod, different, row, Or.inr old, eq⟩

/-- **Effect of one additional reference row.** For fixed target and eligible-source sets,
resolving one more row either leaves the corpus index unchanged or increases it by one.
Rows outside the eligibility sets, self-links and additional evidence for a pair already
recorded leave even the observed pair set unchanged.

Sources:
- *The OpenCitations Index: description of a database providing open citation data*,
  [“Representing citation data,” Fig. 1](https://doi.org/10.1007/s11192-024-05160-7), for deduplication of directional links, not for the self-link policy.
- A. Quesada, *Monotonicity and the Hirsch index*,
  [§2, A2 and §3, Remark 3.1, p. 3](https://gandalf.fee.urv.cat/professors/AntonioQuesada/152.2.pdf#page=3),
  for count-vector monotonicity. The row-level conclusions and upper bound are proved here. -/
theorem corpusHIndex_add_row {Row : Type*} (P S : Finset W) (rows : Set Row)
    (resolve : Row → W × W) (r : Row) :
    let E := citationPairs P S rows resolve
    let F := citationPairs P S (insert r rows) resolve
    let e := resolve r
    (corpusHIndex P E ≤ corpusHIndex P F ∧ corpusHIndex P F ≤ corpusHIndex P E + 1) ∧
      (F = E ↔ e ∈ E ∨ e.1 ∉ S ∨ e.2 ∉ P ∨ e.1 = e.2) := by
  intro E F e
  change _ ∧ (citationPairs P S (insert r rows) resolve = E ↔ _)
  dsimp only [F]; rw [row_update]
  by_cases h : e.1 ∈ S ∧ e.2 ∈ P ∧ e.1 ≠ e.2
  · rw [ite_eq_left h]; have ans := corpusHIndex_insert P E e
    exact ⟨⟨ans.1, ans.2.1⟩, by simp [h.1, h.2.1, h.2.2, e, E]⟩
  · rw [ite_eq_right h]; refine ⟨⟨le_rfl, Nat.le_succ _⟩, ?_⟩
    constructor
    · intro _; tauto
    · intro _; rfl

end MathlibExt.GraphTheory.Bibliometrics
