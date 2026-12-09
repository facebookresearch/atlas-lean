/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.FounderSampling
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected richness lost under size-based rarefaction

For a finite nonempty community with strictly positive species probabilities summing to
one, average richness loss over independent species draws and an independent uniform
choice of retained positions. Factor absence weights on fixed positions, sum species
presence indicators, and average over retained subsets of equal cardinality.

## Main results

* `WantedExt.Biology.ExpectedRichnessLossWanted.retainedSubsets`: position subsets
  retaining exactly `n - m` individuals.
* `WantedExt.Biology.ExpectedRichnessLossWanted.expectedRichnessLoss`: joint expected
  richness loss when `m` individuals are removed from a sample of size `n`.
* `WantedExt.Biology.ExpectedRichnessLossWanted.expectedRichnessLoss_eq`: the closed
  formula, the difference of expected richnesses, and the zero and full removal cases.

## References

* H. Shimadzu, "On species richness and rarefaction: size- and coverage-based
  techniques quantify different characteristics of richness change in biodiversity",
  Journal of Mathematical Biology 77 (2018), 1363–1381, Section 4, Proposition 1,
  equation (10), https://doi.org/10.1007/s00285-018-1255-5.
-/

@[expose] public section

namespace WantedExt.Biology.ExpectedRichnessLossWanted

open MathlibExt.Biology.PopulationGenetics.FounderSampling
open scoped BigOperators

/-- Subsets of the individual positions retaining exactly `n - m` individuals. -/
def retainedSubsets (n m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard (n - m)

/-- Joint expected richness loss when `n` individuals have independent species labels drawn
from `p`, and `n - m` positions are retained uniformly without replacement, independently of
the labels. For `m ≤ n` and admissible probabilities (`0 ≤ p`, `∑ i, p i = 1`), the inner
average is over a nonempty family of equally likely retained subsets, and `sampleWeight`
gives the probability of each original tuple. Each position is one individual observed at
one survey occasion. -/
noncomputable def expectedRichnessLoss {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (n m : ℕ) : ℝ :=
  ∑ s : Fin n → A, sampleWeight p s *
    ((∑ t ∈ retainedSubsets n m,
      (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ))) /
      ((retainedSubsets n m).card : ℝ))

private theorem sum_weight_absent_subset {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (hsum : ∑ a, p a = 1) (n : ℕ) (t : Finset (Fin n)) (i : A) :
    ∑ s ∈ (Finset.univ : Finset (Fin n → A)).filter
      (fun s => i ∉ Finset.image s t), sampleWeight p s = (1 - p i) ^ t.card := by
  have hset : (Finset.univ : Finset (Fin n → A)).filter
        (fun s => i ∉ Finset.image s t)
      = Fintype.piFinset (fun j : Fin n =>
          if j ∈ t then (Finset.univ.erase i : Finset A) else Finset.univ) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ t
      · simp only [hj, ite_true, Finset.mem_erase, Finset.mem_univ, and_true]
        intro heq
        exact h (Finset.mem_image.mpr ⟨j, hj, heq⟩)
      · simp [hj]
    · intro h hcon
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hcon
      have hsj := h j
      simp only [hj, ite_true, Finset.mem_erase, Finset.mem_univ, and_true] at hsj
      exact hsj heq
  have hsumprod : (∑ s ∈ Fintype.piFinset (fun j : Fin n =>
          if j ∈ t then (Finset.univ.erase i : Finset A) else Finset.univ),
        ∏ j, p (s j))
      = ∏ j : Fin n, ∑ a ∈ (if j ∈ t then (Finset.univ.erase i : Finset A)
          else Finset.univ), p a :=
    (Finset.prod_univ_sum
      (fun j : Fin n => if j ∈ t then (Finset.univ.erase i : Finset A)
        else Finset.univ) (fun _ a => p a)).symm
  have hfac : ∀ j : Fin n, (∑ a ∈ (if j ∈ t then (Finset.univ.erase i : Finset A)
        else Finset.univ), p a) = (if j ∈ t then (1 - p i) else 1) := by
    intro j
    by_cases hj : j ∈ t <;> simp only [hj, ite_true, ite_false]
    · have hadd :=
        Finset.add_sum_erase (Finset.univ : Finset A) p (Finset.mem_univ i)
      rw [hsum] at hadd
      linarith
    · exact hsum
  have hprod : (∏ j : Fin n, (if j ∈ t then (1 - p i) else 1))
      = (1 - p i) ^ t.card := by
    have hfilter : (Finset.univ : Finset (Fin n)).filter (fun j => j ∈ t) = t := by
      ext j
      simp
    have heq : (∏ j : Fin n, (if j ∈ t then (1 - p i) else 1))
        = ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ∈ t), (1 - p i) := by
      rw [Finset.prod_filter]
    rw [heq, hfilter, Finset.prod_const]
  unfold sampleWeight
  rw [hset, hsumprod]
  simp_rw [hfac]
  exact hprod

private theorem sum_weight_present_subset {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (hsum : ∑ a, p a = 1) (n : ℕ) (t : Finset (Fin n)) (i : A) :
    (∑ s : Fin n → A, sampleWeight p s * (if i ∈ Finset.image s t then (1 : ℝ) else 0))
      = 1 - (1 - p i) ^ t.card := by
  have hfilt : (∑ s : Fin n → A,
        sampleWeight p s * (if i ∈ Finset.image s t then (1 : ℝ) else 0))
      = ∑ s ∈ (Finset.univ : Finset (Fin n → A)).filter
        (fun s => i ∈ Finset.image s t), sampleWeight p s := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : i ∈ Finset.image s t <;> simp [h]
  rw [hfilt]
  have htot := sum_sampleWeight p hsum n
  have habs := sum_weight_absent_subset p hsum n t i
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n → A))
    (fun s => i ∈ Finset.image s t) (fun s => sampleWeight p s)
  linarith

private theorem sum_weight_image_card {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (hsum : ∑ a, p a = 1) (n : ℕ) (t : Finset (Fin n)) :
    (∑ s : Fin n → A, sampleWeight p s * ((Finset.image s t).card : ℝ))
      = ∑ i, (1 - (1 - p i) ^ t.card) := by
  have hcard : ∀ s : Fin n → A, ((Finset.image s t).card : ℝ)
      = ∑ i, (if i ∈ Finset.image s t then (1 : ℝ) else 0) := by
    intro s
    have h1 : ((Finset.univ : Finset A).filter (fun i => i ∈ Finset.image s t))
        = Finset.image s t := by
      ext i
      simp
    have h2 : (∑ i, (if i ∈ Finset.image s t then (1 : ℝ) else 0))
        = ∑ i ∈ (Finset.univ : Finset A).filter
          (fun i => i ∈ Finset.image s t), 1 := by
      rw [Finset.sum_filter]
    rw [h2, h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc (∑ s : Fin n → A, sampleWeight p s * ((Finset.image s t).card : ℝ))
      = ∑ s : Fin n → A, ∑ i : A,
          sampleWeight p s * (if i ∈ Finset.image s t then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [hcard s, Finset.mul_sum]
    _ = ∑ i : A, ∑ s : Fin n → A,
          sampleWeight p s * (if i ∈ Finset.image s t then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ i, (1 - (1 - p i) ^ t.card) := by
        apply Finset.sum_congr rfl
        intro i _
        exact sum_weight_present_subset p hsum n t i

/-- For a finite nonempty community with strictly positive species probabilities summing to
one, reducing an independent sample of `n` individuals by `m ≤ n` through an independent
uniform choice of retained positions loses, in joint expectation,
`∑ i, (1 - (1 - p i) ^ m) * (1 - p i) ^ (n - m)` species. This is also the difference
of the existing independent-draw expected richnesses at sizes `n` and `n - m`.
The loss and the sum vanish when `m = 0`. When `m = n`, only the empty subset is retained
and the expected loss is the original expected richness. Zeroth powers equal one even
for a species of probability one.

Source: H. Shimadzu, "On species richness and rarefaction: size- and coverage-based
techniques quantify different characteristics of richness change in biodiversity",
Journal of Mathematical Biology 77 (2018), 1363–1381, Section 4, Proposition 1,
equation (10), https://doi.org/10.1007/s00285-018-1255-5. -/
public theorem expectedRichnessLoss_eq
    (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    (p : A → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (n m : ℕ) (hm : m ≤ n) :
    expectedRichnessLoss p n m =
        ∑ i, (1 - (1 - p i) ^ m) * (1 - p i) ^ (n - m) ∧
      expectedRichnessLoss p n m = expectedRichness p n - expectedRichness p (n - m) ∧
      (expectedRichnessLoss p n 0 = 0 ∧
        (∑ i, (1 - (1 - p i) ^ (0 : ℕ)) * (1 - p i) ^ (n - 0)) = 0) ∧
      (retainedSubsets n n = {∅} ∧ expectedRichnessLoss p n n = expectedRichness p n) ∧
      ∀ i : A, (1 - p i) ^ (0 : ℕ) = 1
    := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_of_lt (hp i)
  have hmain : ∀ m' : ℕ, m' ≤ n →
      expectedRichnessLoss p n m' = expectedRichness p n - expectedRichness p (n - m') ∧
      expectedRichnessLoss p n m' = ∑ i, (1 - (1 - p i) ^ m') * (1 - p i) ^ (n - m') := by
    intro m' hm'
    have hcard_eq : (retainedSubsets n m').card = n.choose (n - m') := by
      unfold retainedSubsets
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < (retainedSubsets n m').card := by
      rw [hcard_eq]
      exact Nat.choose_pos (Nat.sub_le n m')
    have hne : ((retainedSubsets n m').card : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast hpos)
    have hmem : ∀ t ∈ retainedSubsets n m', t.card = n - m' := by
      intro t ht
      unfold retainedSubsets at ht
      exact (Finset.mem_powersetCard.mp ht).2
    have hEfull : expectedRichness p n = ∑ i, (1 - (1 - p i) ^ n) :=
      expectedRichness_eq p hsum n
    have hEsub : expectedRichness p (n - m') = ∑ i, (1 - (1 - p i) ^ (n - m')) :=
      expectedRichness_eq p hsum (n - m')
    have hpush : ∀ s : Fin n → A, sampleWeight p s *
          ((∑ t ∈ retainedSubsets n m',
            (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ))) /
            ((retainedSubsets n m').card : ℝ))
          = (∑ t ∈ retainedSubsets n m', sampleWeight p s *
            (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ))) /
            ((retainedSubsets n m').card : ℝ) := by
      intro s
      rw [← mul_div_assoc, Finset.mul_sum]
    have hexpand : expectedRichnessLoss p n m' =
        (∑ t ∈ retainedSubsets n m', ∑ s : Fin n → A, sampleWeight p s *
          (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ))) /
        ((retainedSubsets n m').card : ℝ) := by
      unfold expectedRichnessLoss
      simp_rw [hpush]
      rw [← Finset.sum_div, Finset.sum_comm]
    have hsub : ∀ t : Finset (Fin n),
        (∑ s : Fin n → A, sampleWeight p s *
          (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ)))
        = (∑ s : Fin n → A, sampleWeight p s * ((retainedAlleles s).card : ℝ))
          - (∑ s : Fin n → A, sampleWeight p s * ((Finset.image s t).card : ℝ)) := by
      intro t
      simp_rw [mul_sub]
      exact Finset.sum_sub_distrib _ _
    have hfull : (∑ s : Fin n → A, sampleWeight p s * ((retainedAlleles s).card : ℝ))
        = expectedRichness p n := rfl
    have hper : ∀ t ∈ retainedSubsets n m',
        (∑ s : Fin n → A, sampleWeight p s *
          (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ)))
        = expectedRichness p n - (∑ i, (1 - (1 - p i) ^ (n - m'))) := by
      intro t ht
      rw [hsub, hfull]
      have hrest := sum_weight_image_card p hsum n t
      rw [hmem t ht] at hrest
      rw [hrest]
    have hsumconst : (∑ t ∈ retainedSubsets n m',
          (expectedRichness p n - (∑ i, (1 - (1 - p i) ^ (n - m')))))
        = ((retainedSubsets n m').card : ℝ) *
          (expectedRichness p n - (∑ i, (1 - (1 - p i) ^ (n - m')))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff : expectedRichnessLoss p n m'
        = expectedRichness p n - (∑ i, (1 - (1 - p i) ^ (n - m'))) := by
      rw [hexpand]
      have hcongr : (∑ t ∈ retainedSubsets n m', ∑ s : Fin n → A, sampleWeight p s *
            (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ)))
          = ∑ t ∈ retainedSubsets n m',
            (expectedRichness p n - (∑ i, (1 - (1 - p i) ^ (n - m')))) :=
        Finset.sum_congr rfl hper
      rw [hcongr, hsumconst]
      exact mul_div_cancel_left₀ _ hne
    have hpart2 : expectedRichnessLoss p n m'
        = expectedRichness p n - expectedRichness p (n - m') := by
      rw [hdiff, ← hEsub]
    have hpart1 : expectedRichnessLoss p n m'
        = ∑ i, (1 - (1 - p i) ^ m') * (1 - p i) ^ (n - m') := by
      rw [hdiff, hEfull, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hn : n = (n - m') + m' := (Nat.sub_add_cancel hm').symm
      have hpow : (1 - p i) ^ n = (1 - p i) ^ (n - m') * (1 - p i) ^ m' := by
        conv_lhs => rw [hn]
        rw [pow_add]
      rw [hpow]
      ring
    exact ⟨hpart2, hpart1⟩
  obtain ⟨h2, h1⟩ := hmain m hm
  have h0 := (hmain 0 (Nat.zero_le n)).1
  rw [Nat.sub_zero] at h0
  have h3a : expectedRichnessLoss p n 0 = 0 := by
    rw [h0, sub_self]
  have h3b : (∑ i, (1 - (1 - p i) ^ (0 : ℕ)) * (1 - p i) ^ (n - 0)) = 0 := by
    simp
  have h4a : retainedSubsets n n = {∅} := by
    unfold retainedSubsets
    rw [Nat.sub_self]
    ext t
    simp
  have hnn := (hmain n le_rfl).1
  rw [Nat.sub_self] at hnn
  have h4b : expectedRichnessLoss p n n = expectedRichness p n := by
    rw [hnn, expectedRichness_zero, sub_zero]
  have h5 : ∀ i : A, (1 - p i) ^ (0 : ℕ) = 1 := fun i => pow_zero _
  exact ⟨h1, h2, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, h5⟩

end WantedExt.Biology.ExpectedRichnessLossWanted
