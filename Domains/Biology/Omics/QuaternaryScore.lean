/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.Distributions.Hypergeometric

import Mathlib.Tactic.FinCases

/-!
# Quaternary scores and fixed-margin tables

The definitions `WantedExt.Biology.QuaternaryScoreWanted.HasMargins`,
`WantedExt.Biology.QuaternaryScoreWanted.contingencyTable`,
`WantedExt.Biology.QuaternaryScoreWanted.labelings`,
`WantedExt.Biology.QuaternaryScoreWanted.labelingLaw`,
`WantedExt.Biology.QuaternaryScoreWanted.tableMass`,
`WantedExt.Biology.QuaternaryScoreWanted.enrichmentScore`,
`WantedExt.Biology.QuaternaryScoreWanted.correctnessScore`,
`WantedExt.Biology.QuaternaryScoreWanted.quaternaryScore`,
`WantedExt.Biology.QuaternaryScoreWanted.pooledTable`,
`WantedExt.Biology.QuaternaryScoreWanted.completeTable`,
`WantedExt.Biology.QuaternaryScoreWanted.freeBlocks`,
`WantedExt.Biology.QuaternaryScoreWanted.enumerateTables`, and
`WantedExt.Biology.QuaternaryScoreWanted.EnumerationSpec` describe the fixed-margin null model.

## Main results

* `WantedExt.Biology.QuaternaryScoreWanted.quaternary_null`: the quaternary null statement.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Approach", Eqs. (1)–(6) and Table 1, https://doi.org/10.1186/s12859-016-1181-8.
-/

@[expose] public section

namespace WantedExt.Biology.QuaternaryScoreWanted

open Finset MeasureTheory ProbabilityTheory

/-- A natural-number contingency table with its prescribed row and column margins. -/
def HasMargins (r c : ℕ) (t : Matrix (Fin r) (Fin c) ℕ)
    (q : Fin r → ℕ) (n : Fin c → ℕ) : Prop :=
  (∀ a, ∑ b, t a b = q a) ∧ (∀ b, ∑ a, t a b = n b)

/-- The table of gene counts by prediction and observation: entry `(a, b)` is the number of
genes `g` with `prediction g = a` and `observation g = b`. -/
def contingencyTable (N r c : ℕ) (prediction : Fin N → Fin r)
    (observation : Fin N → Fin c) : Matrix (Fin r) (Fin c) ℕ :=
  fun a b => (univ.filter fun g => prediction g = a ∧ observation g = b).card

/-- All observation labelings with the prescribed up, down, and unchanged counts. -/
def labelings (N : ℕ) (n : Fin 3 → ℕ) : Finset (Fin N → Fin 3) :=
  univ.filter fun observation =>
    ∀ b, (univ.filter fun g => observation g = b).card = n b

/-- The uniform law on the observation labelings with the prescribed counts, as a measure on
all subsets of `Fin N → Fin 3`. -/
noncomputable def labelingLaw (N : ℕ) (n : Fin 3 → ℕ) :
    @Measure (Fin N → Fin 3) ⊤ :=
  @Measure.uniformOfFinset (Fin N → Fin 3) ⊤ (labelings N n)

/-- The generalized hypergeometric mass of a quaternary table `t`: the product over its rows
of the multinomial coefficient of the row's entries, divided by the multinomial coefficient of
the column counts `n`. -/
noncomputable def tableMass (n : Fin 3 → ℕ) (t : Matrix (Fin 4) (Fin 3) ℕ) : ℝ :=
  (∏ a, Nat.multinomial univ (t a) : ℕ) / (Nat.multinomial univ n : ℝ)

/-- The enrichment score `t 2 0 + t 2 1`: with row `2` read as the unsigned prediction group and
columns `0`, `1` as up and down, the changed genes in the unsigned group. -/
def enrichmentScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℕ :=
  t 2 0 + t 2 1

/-- The correctness score `t 0 0 + t 1 1 - (t 0 1 + t 1 0)`, in `ℤ`: with rows and columns `0`
and `1` read as up and down, concordant minus discordant signed predictions. -/
def correctnessScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 - ((t 0 1 : ℤ) + t 1 0)

/-- The quaternary score `t 0 0 + t 1 1 + t 2 0 + t 2 1 - (t 0 1 + t 1 0)`, in `ℤ`: with rows
`0`, `1`, `2` read as up, down and unsigned predictions and columns `0`, `1` as up and down,
concordant signed predictions and changed unsigned predictions, minus discordant signed
predictions. -/
def quaternaryScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 + t 2 0 + t 2 1 - ((t 0 1 : ℤ) + t 1 0)

/-- The `2 × 2` table pooling rows `2` and `3` (unsigned and unregulated) against the changed
columns `0`, `1` (summed) and the unchanged column `2`. -/
def pooledTable (t : Matrix (Fin 4) (Fin 3) ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  fun a b => if a = 0 then
    if b = 0 then t 2 0 + t 2 1 else t 2 2
  else if b = 0 then t 3 0 + t 3 1 else t 3 2

/-- Complete a table from its upper-left block and margins: the last column and the last row
are filled from the row margins `q` and the column margins `n` by natural subtraction, which
reads a negative difference as `0`. -/
def completeTable (r c : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ)
    (block : Matrix (Fin r) (Fin c) ℕ) : Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ :=
  fun a b => if ha : a.val < r then
    if hb : b.val < c then block ⟨a.val, ha⟩ ⟨b.val, hb⟩
    else q a - ∑ j, block ⟨a.val, ha⟩ j
  else if hb : b.val < c then n b - ∑ i, block i ⟨b.val, hb⟩
  else q a - ∑ j, (n j.castSucc - ∑ i, block i j)

/-- All `r` by `c` blocks with entries in `0, …, N`. -/
def freeBlocks (N r c : ℕ) : Finset (Matrix (Fin r) (Fin c) (Fin (N + 1))) :=
  univ

/-- Complete all bounded free-cell candidates and retain precisely the compatible tables. -/
noncomputable def enumerateTables (N r c : ℕ) (q : Fin (r + 1) → ℕ)
    (n : Fin (c + 1) → ℕ) : Finset (Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ) := by
  classical
  exact ((freeBlocks N r c).image fun block =>
    completeTable r c q n (fun a b => block a b)).filter fun t => HasMargins (r + 1) (c + 1) t q n

/-- Correctness of the fixed-margin enumeration: for margins `q` and `n` that each sum to `N`,
the tables with those margins are exactly those `enumerateTables N r c q n` returns, and each is
the completion of its own upper-left block. -/
def EnumerationSpec (r c : ℕ) : Prop :=
  ∀ (N : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ),
    (∑ a, q a = N) → (∑ b, n b = N) →
    (∀ t, HasMargins (r + 1) (c + 1) t q n ↔ t ∈ enumerateTables N r c q n) ∧
    (∀ t, HasMargins (r + 1) (c + 1) t q n →
      completeTable r c q n (fun a b => t a.castSucc b.castSucc) = t)

private lemma count_labelings {α : Type*} [Fintype α] [DecidableEq α] (n : Fin 3 → ℕ)
    (hn : ∑ b, n b = Fintype.card α) :
    (univ.filter fun o : α → Fin 3 =>
      ∀ b, (univ.filter fun g => o g = b).card = n b).card =
      Nat.multinomial univ n := by
  classical
  let candidates := ((univ : Finset α).powersetCard (n 0)).sigma fun s =>
    ((univ : Finset α) \ s).powersetCard (n 1)
  have bij : (univ.filter fun o : α → Fin 3 =>
      ∀ b, (univ.filter fun g => o g = b).card = n b).card = candidates.card := by
    refine card_bij (fun o _ =>
      ⟨univ.filter fun g => o g = 0, univ.filter fun g => o g = 1⟩) ?_ ?_ ?_
    · intro o ho
      have h := (mem_filter.mp ho).2
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h 0⟩,
        mem_powersetCard.mpr ⟨?_, h 1⟩⟩
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      simp [hg]
    · intro o ho o' ho' he
      have h0 := congrArg Sigma.fst he
      have h1 := congrArg Sigma.snd he
      funext g
      have hz : o g = 0 ↔ o' g = 0 := by
        simpa using congrArg (fun s : Finset α => g ∈ s) h0
      have hu : o g = 1 ↔ o' g = 1 := by
        simpa using congrArg (fun s : Finset α => g ∈ s) h1
      generalize hx : o g = x at hz hu ⊢
      generalize hy : o' g = y at hz hu ⊢
      fin_cases x <;> fin_cases y <;> simp_all
    · intro pair hpair
      obtain ⟨s, t⟩ := pair
      obtain ⟨hs, ht⟩ := mem_sigma.mp hpair
      obtain ⟨_, hs⟩ := mem_powersetCard.mp hs
      obtain ⟨hts, ht⟩ := mem_powersetCard.mp ht
      let o : α → Fin 3 := fun g => if g ∈ s then 0 else if g ∈ t then 1 else 2
      have hd (g : α) (hg : g ∈ t) : g ∉ s := (mem_sdiff.mp (hts hg)).2
      have hzero : (univ.filter fun g => o g = 0) = s := by
        ext g
        simp only [mem_filter, mem_univ, true_and, o]
        split_ifs <;> simp_all
      have hone : (univ.filter fun g => o g = 1) = t := by
        ext g
        by_cases hg : g ∈ t
        · simp [o, hg, hd g hg]
        · simp only [mem_filter, mem_univ, true_and, o, ite_eq_right hg]
          split_ifs <;> simp_all
      have htwo : (univ.filter fun g => o g = 2).card = n 2 := by
        have hsum := card_eq_sum_card_fiberwise
          (s := (univ : Finset α)) (t := univ) (f := o) (fun _ _ => mem_univ _)
        rw [Fin.sum_univ_three, hzero, hone, hs, ht, card_univ] at hsum
        rw [Fin.sum_univ_three] at hn
        omega
      refine ⟨o, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro b
        fin_cases b
        · simpa [hzero] using hs
        · simpa [hone] using ht
        · exact htwo
      · simp only [hzero, hone]
  have hsum : n 0 + n 1 + n 2 = Fintype.card α := by
    simpa [Fin.sum_univ_three] using hn
  have hcard : candidates.card =
      (Fintype.card α).choose (n 0) * (n 1 + n 2).choose (n 1) := by
    dsimp only [candidates]
    rw [card_sigma]
    calc
      ∑ s ∈ (univ : Finset α).powersetCard (n 0),
          (((univ : Finset α) \ s).powersetCard (n 1)).card =
          ∑ _s ∈ (univ : Finset α).powersetCard (n 0),
            (n 1 + n 2).choose (n 1) := by
        refine sum_congr rfl fun s hs => ?_
        rw [card_powersetCard, card_sdiff, inter_univ, card_univ,
          (mem_powersetCard.mp hs).2]
        congr 1
        omega
      _ = (Fintype.card α).choose (n 0) * (n 1 + n 2).choose (n 1) := by
        simp [card_powersetCard]
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [bij, hcard, hu, Nat.multinomial_insert (by decide),
    Nat.binomial_eq_choose (by decide)]
  have hsum' : n 0 + (n 1 + n 2) = Fintype.card α := by omega
  simp [hsum']

private lemma overlap_count {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (m k : ℕ) (hk : k ≤ m) :
    (((univ : Finset α).powersetCard m).filter fun a => (a ∩ s).card = k).card =
      s.card.choose k * (Fintype.card α - s.card).choose (m - k) := by
  classical
  have hb : (((univ : Finset α).powersetCard m).filter fun a => (a ∩ s).card = k).card =
      ((s.powersetCard k).product ((univ \ s).powersetCard (m - k))).card := by
    refine card_bij (fun a _ => (a ∩ s, a \ s)) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, hi⟩ := mem_filter.mp ha
      obtain ⟨_, ha⟩ := mem_powersetCard.mp ha
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hi⟩,
        mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro g hg
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hg).2⟩
      · rw [card_sdiff, inter_comm s a, hi, ha]
    · intro a _ b _ hab
      have h0 := congrArg Prod.fst hab
      have h1 := congrArg Prod.snd hab
      ext g
      have hi := congrArg (fun t : Finset α => g ∈ t) h0
      have hs := congrArg (fun t : Finset α => g ∈ t) h1
      simp only [mem_inter, mem_sdiff] at hi hs
      by_cases hg : g ∈ s <;> simp_all
    · intro pair hpair
      obtain ⟨a, b⟩ := pair
      obtain ⟨ha, hb⟩ := mem_product.mp hpair
      obtain ⟨has, hac⟩ := mem_powersetCard.mp ha
      obtain ⟨hbs, hbc⟩ := mem_powersetCard.mp hb
      have hd : Disjoint a b := disjoint_left.mpr fun g hga hgb =>
        (mem_sdiff.mp (hbs hgb)).2 (has hga)
      have hi : (a ∪ b) ∩ s = a := by
        ext g
        simp only [mem_inter, mem_union]
        exact ⟨fun h => h.1.elim id (fun hgb => False.elim
          ((mem_sdiff.mp (hbs hgb)).2 h.2)), fun h => ⟨Or.inl h, has h⟩⟩
      have hs : (a ∪ b) \ s = b := by
        ext g
        simp only [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.elim (fun hga => False.elim (h.2 (has hga))) id,
          fun h => ⟨Or.inr h, (mem_sdiff.mp (hbs h)).2⟩⟩
      refine ⟨a ∪ b, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        by simpa only [hi] using hac⟩, by simp only [hi, hs]⟩
      rw [card_union_of_disjoint hd, hac, hbc]
      omega
  rw [hb]
  simp [card_product, card_powersetCard, card_sdiff]

private lemma changed_score (N : ℕ) (p : Fin N → Fin 4) (o : Fin N → Fin 3) :
    enrichmentScore (contingencyTable N 4 3 p o) =
      (univ.filter fun g => p g = 2 ∧ o g ≠ 2).card := by
  classical
  have he : (univ.filter fun g => p g = 2 ∧ o g ≠ 2) =
      (univ.filter fun g => p g = 2 ∧ o g = 0) ∪
        (univ.filter fun g => p g = 2 ∧ o g = 1) := by
    ext g
    simp only [mem_filter, mem_union, mem_univ, true_and]
    generalize h : o g = b
    fin_cases b <;> simp
  have hd : Disjoint (univ.filter fun g => p g = 2 ∧ o g = 0)
      (univ.filter fun g => p g = 2 ∧ o g = 1) := by
    apply disjoint_left.mpr
    intro g hg hh
    have h0 := (mem_filter.mp hg).2.2
    have h1 := (mem_filter.mp hh).2.2
    omega
  rw [he, card_union_of_disjoint hd]
  rfl

private lemma enrichment_count (N : ℕ) (p : Fin N → Fin 4) (n : Fin 3 → ℕ)
    (hn : ∑ b, n b = N) (k : ℕ) (hk : k ≤ n 0 + n 1) :
    ((labelings N n).filter fun o =>
      enrichmentScore (contingencyTable N 4 3 p o) = k).card =
      (univ.filter fun g => p g = 2).card.choose k *
        (N - (univ.filter fun g => p g = 2).card).choose (n 0 + n 1 - k) *
          (n 0 + n 1).choose (n 0) := by
  classical
  let sPred := univ.filter fun g => p g = 2
  let base := ((univ : Finset (Fin N)).powersetCard (n 0 + n 1)).filter
    fun s => (s ∩ sPred).card = k
  let candidates := base.sigma fun s => s.powersetCard (n 0)
  have hs (o : Fin N → Fin 3) :
      (univ.filter fun g => p g = 2 ∧ o g ≠ 2) =
        (univ.filter fun g => o g ≠ 2) ∩ sPred := by
    ext g
    simp [sPred, and_comm]
  have hb : ((labelings N n).filter fun o =>
      enrichmentScore (contingencyTable N 4 3 p o) = k).card = candidates.card := by
    refine card_bij (fun o _ =>
      ⟨univ.filter fun g => o g ≠ 2, univ.filter fun g => o g = 0⟩) ?_ ?_ ?_
    · intro o ho
      obtain ⟨ho, hscore⟩ := mem_filter.mp ho
      have hcounts := (mem_filter.mp ho).2
      have hchanged := changed_score N (fun _ => 2) o
      simp only [enrichmentScore, contingencyTable, true_and] at hchanged
      rw [hcounts 0, hcounts 1] at hchanged
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, hchanged.symm⟩, ?_⟩,
        mem_powersetCard.mpr ⟨?_, hcounts 0⟩⟩
      · simpa only [← hs o, ← changed_score] using hscore
      · intro g hg
        have h := (mem_filter.mp hg).2
        simp [h]
    · intro o _ o' _ he
      have h0 := congrArg Sigma.fst he
      have h1 := congrArg Sigma.snd he
      funext g
      have hz : o g = 2 ↔ o' g = 2 := by
        have h := congrArg (fun s : Finset (Fin N) => g ∈ s) h0
        simpa using not_iff_not.mp (by simpa using h)
      have hu : o g = 0 ↔ o' g = 0 := by
        simpa using congrArg (fun s : Finset (Fin N) => g ∈ s) h1
      generalize hx : o g = x at hz hu ⊢
      generalize hy : o' g = y at hz hu ⊢
      fin_cases x <;> fin_cases y <;> simp_all
    · intro pair hpair
      obtain ⟨s, t⟩ := pair
      obtain ⟨hbase, ht⟩ := mem_sigma.mp hpair
      obtain ⟨hsize, hoverlap⟩ := mem_filter.mp hbase
      obtain ⟨_, hsize⟩ := mem_powersetCard.mp hsize
      obtain ⟨hts, htsize⟩ := mem_powersetCard.mp ht
      let o : Fin N → Fin 3 := fun g => if g ∈ t then 0 else if g ∈ s then 1 else 2
      have hzero : (univ.filter fun g => o g = 0) = t := by
        ext g
        simp only [mem_filter, mem_univ, true_and, o]
        split_ifs <;> simp_all
      have hone : (univ.filter fun g => o g = 1) = s \ t := by
        ext g
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, o]
        split_ifs <;> simp_all
      have htwo : (univ.filter fun g => o g = 2) = univ \ s := by
        ext g
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, o]
        by_cases hg : g ∈ t
        · simp [hg, hts hg]
        · simp [hg]
      have hchanged : (univ.filter fun g => o g ≠ 2) = s := by
        ext g
        simp only [mem_filter, mem_univ, true_and, o]
        by_cases hg : g ∈ t
        · simp [hg, hts hg]
        · simp [hg]
      refine ⟨o, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · intro b
        rw [Fin.sum_univ_three] at hn
        fin_cases b
        · change (univ.filter fun g => o g = 0).card = n 0
          rw [hzero]
          exact htsize
        · change (univ.filter fun g => o g = 1).card = n 1
          rw [hone, card_sdiff, inter_eq_left.mpr hts, hsize, htsize]
          omega
        · change (univ.filter fun g => o g = 2).card = n 2
          rw [htwo, card_sdiff, inter_univ, card_univ, hsize]
          simp only [Fintype.card_fin]
          omega
      · simpa only [changed_score, hs o, hchanged] using hoverlap
      · simp only [hchanged, hzero]
  rw [hb]
  dsimp only [candidates]
  rw [card_sigma]
  calc
    ∑ s ∈ base, (s.powersetCard (n 0)).card =
        base.card * (n 0 + n 1).choose (n 0) := by
      have h (s : Finset (Fin N)) (hs : s ∈ base) :
          (s.powersetCard (n 0)).card = (n 0 + n 1).choose (n 0) := by
        rw [card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hs).1).2]
      rw [sum_congr rfl h]
      simp
    _ = _ := by
      rw [overlap_count sPred (n 0 + n 1) k hk]
      simp only [sPred, Fintype.card_fin]

private lemma reconstruct (r c : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ)
    (t : Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ)
    (ht : HasMargins (r + 1) (c + 1) t q n) :
    completeTable r c q n (fun a b => t a.castSucc b.castSucc) = t := by
  have hr (a : Fin (r + 1)) :
      q a - ∑ b : Fin c, t a b.castSucc = t a (Fin.last c) := by
    have h := ht.1 a
    rw [Fin.sum_univ_castSucc] at h
    omega
  have hc (b : Fin (c + 1)) :
      n b - ∑ a : Fin r, t a.castSucc b = t (Fin.last r) b := by
    have h := ht.2 b
    rw [Fin.sum_univ_castSucc] at h
    omega
  funext a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;>
    refine Fin.lastCases ?_ (fun b => ?_) b
  · simpa [completeTable, hc] using hr (Fin.last r)
  · simpa [completeTable] using hc b.castSucc
  · simpa [completeTable] using hr a.castSucc
  · simp [completeTable]

private lemma enumeration (r c : ℕ) : EnumerationSpec r c := by
  classical
  intro N q n hq _
  refine ⟨fun t => ⟨fun ht => ?_, fun ht => (mem_filter.mp ht).2⟩,
    fun t ht => reconstruct r c q n t ht⟩
  have hb (a : Fin (r + 1)) (b : Fin (c + 1)) : t a b < N + 1 := by
    have he := single_le_sum (fun j _ => Nat.zero_le (t a j)) (mem_univ b)
    have ha := single_le_sum (fun i _ => Nat.zero_le (q i)) (mem_univ a)
    rw [ht.1 a] at he
    omega
  refine mem_filter.mpr ⟨mem_image.mpr ?_, ht⟩
  exact ⟨fun a b => ⟨t a.castSucc b.castSucc, hb a.castSucc b.castSucc⟩,
    mem_univ _, reconstruct r c q n t ht⟩

private lemma prediction_sum (N r : ℕ) (p : Fin N → Fin r) (q : Fin r → ℕ)
    (hp : ∀ a, (univ.filter fun g => p g = a).card = q a) : ∑ a, q a = N := by
  classical
  calc
    ∑ a, q a = ∑ a, (univ.filter fun g => p g = a).card := by simp_rw [hp]
    _ = (univ : Finset (Fin N)).card := by
      simpa using (card_eq_sum_card_fiberwise
        (s := (univ : Finset (Fin N))) (t := univ) (f := p) (fun _ _ => mem_univ _)).symm
    _ = N := by simp

private lemma labeling_margins (N : ℕ) (p : Fin N → Fin 4) (q : Fin 4 → ℕ)
    (n : Fin 3 → ℕ) (hp : ∀ a, (univ.filter fun g => p g = a).card = q a)
    (o : Fin N → Fin 3) (ho : o ∈ labelings N n) :
    HasMargins 4 3 (contingencyTable N 4 3 p o) q n := by
  classical
  have hn := (mem_filter.mp ho).2
  constructor
  · intro a
    rw [← hp a]
    simpa [contingencyTable, filter_filter] using
      (card_eq_sum_card_fiberwise (s := univ.filter fun g => p g = a)
        (t := univ) (f := o) (fun _ _ => mem_univ _)).symm
  · intro b
    rw [← hn b]
    simpa [contingencyTable, filter_filter, and_comm] using
      (card_eq_sum_card_fiberwise (s := univ.filter fun g => o g = b)
        (t := univ) (f := p) (fun _ _ => mem_univ _)).symm

private lemma restriction_count {α : Type*} [Fintype α]
    (p : α → Fin 4) (o : α → Fin 3) (a : Fin 4) (b : Fin 3) :
    (univ.filter fun g : {g // p g = a} => o g.val = b).card =
      (univ.filter fun g => p g = a ∧ o g = b).card := by
  classical
  refine card_bij (fun g _ => g.val) ?_ ?_ ?_
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _, g.property, (mem_filter.mp hg).2⟩
  · intro g _ h _ he
    exact Subtype.ext he
  · intro g hg
    have h := (mem_filter.mp hg).2
    exact ⟨⟨g, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩

private lemma fiber_count (N : ℕ) (p : Fin N → Fin 4) (q : Fin 4 → ℕ)
    (n : Fin 3 → ℕ) (hp : ∀ a, (univ.filter fun g => p g = a).card = q a)
    (t : Matrix (Fin 4) (Fin 3) ℕ) (ht : HasMargins 4 3 t q n) :
    ((labelings N n).filter fun o => contingencyTable N 4 3 p o = t).card =
      ∏ a, Nat.multinomial univ (t a) := by
  classical
  let e : (Fin N → Fin 3) ≃ (∀ a, {g // p g = a} → Fin 3) :=
    { toFun := fun o a g => o g.val
      invFun := fun f g => f (p g) ⟨g, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext a g
        rcases g with ⟨g, hg⟩
        cases hg
        rfl }
  have he (o : Fin N → Fin 3) : contingencyTable N 4 3 p o = t ↔
      ∀ a b, (univ.filter fun g : {g // p g = a} => e o a g = b).card = t a b := by
    change (fun a b => (univ.filter fun g => p g = a ∧ o g = b).card) = t ↔
      ∀ a b, (univ.filter fun g : {g // p g = a} => o g.val = b).card = t a b
    simp only [restriction_count]
    exact ⟨fun h a b => congrFun (congrFun h a) b, fun h => funext fun a => funext (h a)⟩
  have ha (o : Fin N → Fin 3) (ho : contingencyTable N 4 3 p o = t) :
      o ∈ labelings N n := by
    refine mem_filter.mpr ⟨mem_univ _, fun b => ?_⟩
    calc
      (univ.filter fun g => o g = b).card =
          ∑ a, (univ.filter fun g => p g = a ∧ o g = b).card := by
        simpa [filter_filter, and_comm] using
          card_eq_sum_card_fiberwise (s := univ.filter fun g => o g = b)
            (t := univ) (f := p) (fun _ _ => mem_univ _)
      _ = ∑ a, t a b := by rw [← ho]; rfl
      _ = n b := ht.2 b
  have hf : ((labelings N n).filter fun o => contingencyTable N 4 3 p o = t) =
      univ.filter fun o => contingencyTable N 4 3 p o = t := by
    ext o
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ha o h, h⟩⟩
  rw [hf, ← Fintype.card_subtype]
  calc
    Fintype.card {o // contingencyTable N 4 3 p o = t} =
        Fintype.card (∀ a, {o : {g // p g = a} → Fin 3 //
          ∀ b, (univ.filter fun g => o g = b).card = t a b}) :=
      Fintype.card_congr ((e.subtypeEquiv he).trans Equiv.subtypePiEquivPi)
    _ = ∏ a, Nat.multinomial univ (t a) := by
      rw [Fintype.card_pi]
      refine prod_congr rfl fun a _ => ?_
      rw [Fintype.card_subtype]
      apply count_labelings
      rw [ht.1 a, Fintype.card_subtype, hp a]

open scoped Classical in
private lemma uniform_real {α : Type*}
    (s : Finset α) (u : Set α) :
    (@Measure.uniformOfFinset α ⊤ s).real u =
      ((s.filter fun x => x ∈ u).card : ℝ) / s.card := by
  classical
  let : MeasurableSpace α := ⊤
  rw [Measure.real, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp

private lemma zero_row (r c : ℕ) (t : Matrix (Fin r) (Fin c) ℕ)
    (q : Fin r → ℕ) (n : Fin c → ℕ) (ht : HasMargins r c t q n)
    (a : Fin r) (ha : q a = 0) (b : Fin c) : t a b = 0 := by
  have h := single_le_sum (fun j _ => Nat.zero_le (t a j)) (mem_univ b)
  rw [ht.1 a, ha] at h
  omega

private lemma unsigned_score (t : Matrix (Fin 4) (Fin 3) ℕ)
    (q : Fin 4 → ℕ) (n : Fin 3 → ℕ) (ht : HasMargins 4 3 t q n)
    (h0 : q 0 = 0) (h1 : q 1 = 0) : quaternaryScore t = (enrichmentScore t : ℤ) := by
  simp [quaternaryScore, enrichmentScore, zero_row 4 3 t q n ht 0 h0,
    zero_row 4 3 t q n ht 1 h1]

private lemma signed_score (t : Matrix (Fin 4) (Fin 3) ℕ)
    (q : Fin 4 → ℕ) (n : Fin 3 → ℕ) (ht : HasMargins 4 3 t q n)
    (h2 : q 2 = 0) : quaternaryScore t = correctnessScore t := by
  simp [quaternaryScore, correctnessScore, zero_row 4 3 t q n ht 2 h2]

private lemma pooled_margins (t : Matrix (Fin 4) (Fin 3) ℕ)
    (q : Fin 4 → ℕ) (n : Fin 3 → ℕ) (ht : HasMargins 4 3 t q n)
    (h0 : q 0 = 0) (h1 : q 1 = 0) :
    HasMargins 2 2 (pooledTable t) ![q 2, q 3] ![n 0 + n 1, n 2] := by
  have hr := ht.1
  have hc := ht.2
  simp only [Fin.sum_univ_three] at hr
  simp only [Fin.sum_univ_four, zero_row 4 3 t q n ht 0 h0,
    zero_row 4 3 t q n ht 1 h1, zero_add] at hc
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  constructor
  · intro a
    fin_cases a <;> simp [pooledTable, Fin.sum_univ_two, hr]
  · intro b
    fin_cases b <;> simp [pooledTable, Fin.sum_univ_two] <;> omega

/-- **Quaternary score and its generalized hypergeometric null.** For a fixed regulator with
putative positive direction, predictions partition `N` genes into up, down, unsigned, and
unregulated groups (rows `0`–`3`) of sizes `q`. Observations have fixed counts `n` of up, down, and
unchanged genes (columns `0`–`2`). Uniform observation labelings induce the
product-of-row-multinomials table mass divided by the multinomial count of all labelings. These
masses normalize, and the inclusive upper tail gives the significance of any table score.

The integer quaternary score specializes to enrichment when both signed groups are empty
and to correctness when the unsigned group is empty. In the unsigned-only case enrichment
has the hypergeometric law `hypergeometricReal N (q 2) (n 0 + n 1)`, with zero mass outside
its support, and for `k ≤ n 0 + n 1` its mass at `k` is
`C(q 2, k) C(q 3, n 0 + n 1 - k) / C(N, n 0 + n 1)`. Pooling gives the two-by-two table
used by Fisher's exact test, with margins `(q 2, q 3)` and `(n 0 + n 1, n 2)`.

For the `2 × 2`, `2 × 3`, `3 × 3` and `4 × 3` tables of the pooled enrichment, unpooled
unsigned, correctness and quaternary cases, the tables with given margins are exactly the
margin-compatible completions of their upper-left blocks, and each is the completion of its
own block. Fixed counts must sum to `N`; this also ensures that the uniform-labeling space
is nonempty, including the empty-population case.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Approach", Eqs. (1)–(6) and Table 1, https://doi.org/10.1186/s12859-016-1181-8. -/
public theorem quaternary_null (N : ℕ) (prediction : Fin N → Fin 4)
    (q : Fin 4 → ℕ) (n : Fin 3 → ℕ)
    (hprediction : ∀ a, (univ.filter fun g => prediction g = a).card = q a)
    (hobservations : ∑ b, n b = N) :
    (∑ a, q a = N) ∧
    (labelings N n).card = Nat.multinomial univ n ∧
    IsProbabilityMeasure (labelingLaw N n) ∧
    (∀ observation ∈ labelings N n,
      HasMargins 4 3 (contingencyTable N 4 3 prediction observation) q n) ∧
    (∀ t ∈ enumerateTables N 3 2 q n,
      ((labelings N n).filter fun observation =>
        contingencyTable N 4 3 prediction observation = t).card =
          ∏ a, Nat.multinomial univ (t a)) ∧
    (∀ t, HasMargins 4 3 t q n →
      (labelingLaw N n).real {observation |
        contingencyTable N 4 3 prediction observation = t} = tableMass n t) ∧
    (∑ t ∈ enumerateTables N 3 2 q n, tableMass n t) = 1 ∧
    (∀ (score : Matrix (Fin 4) (Fin 3) ℕ → ℤ) (s : ℤ),
      (labelingLaw N n).real {observation |
        s ≤ score (contingencyTable N 4 3 prediction observation)} =
          ∑ t ∈ (enumerateTables N 3 2 q n).filter (fun t => s ≤ score t), tableMass n t) ∧
    (q 0 = 0 → q 1 = 0 →
      (∀ t, HasMargins 4 3 t q n → quaternaryScore t = (enrichmentScore t : ℤ)) ∧
      (∀ k : ℕ, (labelingLaw N n).real {observation |
        enrichmentScore (contingencyTable N 4 3 prediction observation) = k} =
          hypergeometricReal N (q 2) (n 0 + n 1) k) ∧
      (∀ k : ℕ, k ≤ n 0 + n 1 →
        (labelingLaw N n).real {observation |
          enrichmentScore (contingencyTable N 4 3 prediction observation) = k} =
            ((q 2).choose k * (q 3).choose (n 0 + n 1 - k) : ℝ) /
              N.choose (n 0 + n 1)) ∧
      (∀ t, HasMargins 4 3 t q n →
        HasMargins 2 2 (pooledTable t) ![q 2, q 3] ![n 0 + n 1, n 2])) ∧
    (q 2 = 0 → ∀ t, HasMargins 4 3 t q n → quaternaryScore t = correctnessScore t) ∧
    EnumerationSpec 1 1 ∧ EnumerationSpec 1 2 ∧ EnumerationSpec 2 2 ∧ EnumerationSpec 3 2
    := by
  classical
  have hq := prediction_sum N 4 prediction q hprediction
  have hc : (labelings N n).card = Nat.multinomial univ n :=
    count_labelings n (by simpa using hobservations)
  have hm := labeling_margins N prediction q n hprediction
  have he := (enumeration 3 2) N q n hq hobservations
  have hf := fiber_count N prediction q n hprediction
  have hp : IsProbabilityMeasure (labelingLaw N n) := by
    apply isProbabilityMeasure_iff.mpr
    have hn : (Nat.multinomial univ n : ENNReal) ≠ 0 := by
      exact_mod_cast (Nat.multinomial_pos univ n).ne'
    simp only [labelingLaw, Measure.uniformOfFinset_apply, Set.mem_univ, filter_true, hc]
    exact ENNReal.div_self hn (by simp)
  have hmass (t : Matrix (Fin 4) (Fin 3) ℕ) (ht : HasMargins 4 3 t q n) :
      tableMass n t =
        (((labelings N n).filter fun o => contingencyTable N 4 3 prediction o = t).card : ℝ) /
          Nat.multinomial univ n := by rw [tableMass, hf t ht]
  have hsum (s : Finset (Matrix (Fin 4) (Fin 3) ℕ))
      (hs : ∀ t ∈ s, HasMargins 4 3 t q n) :
      (∑ t ∈ s, tableMass n t) =
        (((labelings N n).filter fun o => contingencyTable N 4 3 prediction o ∈ s).card : ℝ) /
          Nat.multinomial univ n := by
    calc
      (∑ t ∈ s, tableMass n t) =
          ∑ t ∈ s,
            (((labelings N n).filter fun o => contingencyTable N 4 3 prediction o = t).card : ℝ) /
              Nat.multinomial univ n := sum_congr rfl fun t ht => hmass t (hs t ht)
      _ = _ := by
        rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  have hnorm : (∑ t ∈ enumerateTables N 3 2 q n, tableMass n t) = 1 := by
    rw [hsum _ (fun t ht => (he.1 t).mpr ht)]
    have hfilter : (labelings N n).filter
        (fun o => contingencyTable N 4 3 prediction o ∈ enumerateTables N 3 2 q n) =
        labelings N n := filter_eq_self.mpr fun o ho => (he.1 _).mp (hm o ho)
    rw [hfilter, hc, div_self]
    exact_mod_cast (Nat.multinomial_pos univ n).ne'
  have htail (score : Matrix (Fin 4) (Fin 3) ℕ → ℤ) (s : ℤ) :
      (labelingLaw N n).real {o | s ≤ score (contingencyTable N 4 3 prediction o)} =
        ∑ t ∈ (enumerateTables N 3 2 q n).filter (fun t => s ≤ score t), tableMass n t := by
    rw [hsum _ (fun t ht => (he.1 t).mpr (mem_filter.mp ht).1)]
    have hfilter : (labelings N n).filter (fun o =>
        contingencyTable N 4 3 prediction o ∈
          (enumerateTables N 3 2 q n).filter (fun t => s ≤ score t)) =
        (labelings N n).filter (fun o => s ≤ score (contingencyTable N 4 3 prediction o)) := by
      ext o
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (he.1 _).mp (hm o h.1), h.2⟩⟩
    rw [hfilter]
    simp only [labelingLaw, uniform_real, hc, Set.mem_ofPred_eq]
  refine ⟨hq, hc, hp, hm, fun t ht => hf t ((he.1 t).mpr ht),
    fun t ht => ?_, hnorm, htail, ?_, fun h2 t ht => signed_score t q n ht h2,
    enumeration 1 1, enumeration 1 2, enumeration 2 2, enumeration 3 2⟩
  · simpa only [labelingLaw, uniform_real, Set.mem_ofPred_eq, hc] using (hmass t ht).symm
  · intro h0 h1
    have hh (k : ℕ) : (labelingLaw N n).real {o |
        enrichmentScore (contingencyTable N 4 3 prediction o) = k} =
        hypergeometricReal N (q 2) (n 0 + n 1) k := by
      by_cases hk : k ≤ n 0 + n 1
      · have hnum := enrichment_count N prediction n hobservations k hk
        rw [hprediction 2] at hnum
        have hden : Nat.multinomial univ n =
            N.choose (n 0 + n 1) * (n 0 + n 1).choose (n 0) := by
          have hu : (univ : Finset (Fin 3)) = {2, 0, 1} := by decide
          rw [hu, Nat.multinomial_insert (by decide), Nat.binomial_eq_choose (by decide)]
          simp only [sum_pair (by decide : (0 : Fin 3) ≠ 1)]
          have hn : N = n 2 + (n 0 + n 1) := by
            rw [Fin.sum_univ_three] at hobservations
            omega
          rw [← hn, Nat.choose_symm_of_eq_add hn]
        have hchoose : ((n 0 + n 1).choose (n 0) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (Nat.le_add_right (n 0) (n 1))).ne'
        simp only [labelingLaw, uniform_real, Set.mem_ofPred_eq, hc, hnum, hden,
          Nat.cast_mul, hypergeometricReal_of_le hk]
        exact mul_div_mul_right _ _ hchoose
      · have hzero : ((labelings N n).filter fun o =>
            enrichmentScore (contingencyTable N 4 3 prediction o) = k) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro o ho hscore
          have ht := hm o ho
          have h0 := single_le_sum
            (fun a _ => Nat.zero_le (contingencyTable N 4 3 prediction o a 0)) (mem_univ 2)
          have h1 := single_le_sum
            (fun a _ => Nat.zero_le (contingencyTable N 4 3 prediction o a 1)) (mem_univ 2)
          rw [ht.2 0] at h0
          rw [ht.2 1] at h1
          unfold enrichmentScore at hscore
          omega
        simp [labelingLaw, uniform_real, hzero, hypergeometricReal, hk]
    refine ⟨fun t ht => unsigned_score t q n ht h0 h1, hh,
      fun k hk => ?_, fun t ht => pooled_margins t q n ht h0 h1⟩
    rw [hh k, hypergeometricReal_of_le hk]
    have hsub : N - q 2 = q 3 := by
      rw [Fin.sum_univ_four, h0, h1] at hq
      omega
    rw [hsub]

end WantedExt.Biology.QuaternaryScoreWanted
