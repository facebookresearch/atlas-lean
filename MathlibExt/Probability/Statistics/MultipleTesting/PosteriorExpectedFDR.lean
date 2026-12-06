/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Posterior expected false discovery rate and its largest controlled call set

A Bayesian caller reports, for each of `m` calls `i : Fin m`, the posterior probability `p i` that
the call is a true discovery. For a call set `R`, the *posterior expected false discovery rate* is

  `posteriorExpectedFDR p R = (∑ i ∈ R, (1 - p i)) / |R|`,

which is `0` for `R = ∅` (Lean's `x / 0 = 0`, matching the convention that an empty call set has
no false discoveries).

* `integral_falseDiscoveryProportion`: under any probability law `μ` of the set `H0 ω` of false
  calls, with only the events `{i ∈ H0 ω}` assumed measurable and no independence, the expectation
  of the false discovery proportion `falseDiscoveryProportion (H0 ω) R` equals
  `posteriorExpectedFDR p R` with `p i = μ {i ∉ H0}`.
* `posteriorExpectedFDR_firstCalls_mono`: when the calls are indexed in decreasing order of `p`
  (`Antitone p`), the running mean over the first `k` calls is nondecreasing in `k ≥ 1`.
* `sum_firstCalls_le_sum`: the first `|R|` calls have the smallest total `∑ (1 - p i)` among all
  call sets of size `|R|`.
* `bayesFDRCount_spec`: the longest prefix `firstCalls m k` with posterior expected FDR at most
  `γ ≥ 0` (its length is `bayesFDRCount p γ`) controls the rate at `γ`; every prefix that is no
  longer controls it too and every longer one does not, so stopping at the first prefix whose
  running mean exceeds `γ` gives the same set; and no call set of larger size controls it.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory Finset

variable {m : ℕ}

/-- The posterior expected false discovery rate `(∑ i ∈ R, (1 - p i)) / |R|` of a call set `R`,
where `p i` is the posterior probability that call `i` is a true discovery; it is `0` for
`R = ∅`. -/
noncomputable def posteriorExpectedFDR (p : Fin m → ℝ) (R : Finset (Fin m)) : ℝ :=
  (∑ i ∈ R, (1 - p i)) / R.card

/-- The first `k` calls `{i : Fin m | i < k}` (all `m` calls when `m ≤ k`). -/
def firstCalls (m k : ℕ) : Finset (Fin m) := univ.filter fun i => (i : ℕ) < k

/-- The number of calls in the longest prefix whose posterior expected false discovery rate is at
most `γ`: the largest `k ≤ m` with `posteriorExpectedFDR p (firstCalls m k) ≤ γ` (`0` if there is
none). -/
noncomputable def bayesFDRCount (p : Fin m → ℝ) (γ : ℝ) : ℕ :=
  Nat.findGreatest (fun k => posteriorExpectedFDR p (firstCalls m k) ≤ γ) m

/-- **Posterior expectation of the false discovery proportion.** Let `μ` be a probability measure
(the posterior law of the unknown truth) and `H0 ω` the set of calls that are false discoveries,
with every event `{ω | i ∈ H0 ω}` measurable; no independence between calls is assumed. For every
call set `R`, the expected false discovery proportion `|R ∩ H0| / max |R| 1` equals
`(∑ i ∈ R, (1 - p i)) / |R|` with `p i = μ {ω | i ∉ H0 ω}` the posterior probability that call `i`
is a true discovery (both sides are `0` for `R = ∅`).

Source: J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, *Varlociraptor: enhancing
sensitivity and controlling false discovery rate in somatic indel discovery*, Genome Biology 21
(2020), 98, section "False discovery rate control" (the expected FDR of a call set annotated with
posterior probabilities). -/
theorem integral_falseDiscoveryProportion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H0 : Ω → Finset (Fin m))
    (hH0 : ∀ i, MeasurableSet {ω | i ∈ H0 ω}) (R : Finset (Fin m)) :
    ∫ ω, falseDiscoveryProportion (H0 ω) R ∂μ =
      posteriorExpectedFDR (fun i => μ.real {ω | i ∉ H0 ω}) R := by
  classical
  have hpt : ∀ ω, falseDiscoveryProportion (H0 ω) R =
      (∑ i ∈ R, {ω' | i ∈ H0 ω'}.indicator (fun _ => (1 : ℝ)) ω) / max (R.card : ℝ) 1 := by
    intro ω
    rw [falseDiscoveryProportion, ← filter_mem_eq_inter, ← sum_boole]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  simp_rw [hpt]
  rw [integral_div, integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hH0 i)]
  simp_rw [integral_indicator (hH0 _), setIntegral_const, smul_eq_mul, mul_one]
  have hcompl : ∀ i, μ.real {ω | i ∉ H0 ω} = 1 - μ.real {ω | i ∈ H0 ω} := fun i => by
    rw [show {ω | i ∉ H0 ω} = {ω | i ∈ H0 ω}ᶜ from rfl, probReal_compl_eq_one_sub (hH0 i)]
  simp_rw [posteriorExpectedFDR, hcompl, sub_sub_cancel]
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp
  · rw [max_eq_left (by exact_mod_cast hR.card_pos)]

/-- The first `k` calls number `k` when `k ≤ m`. -/
theorem card_firstCalls {k : ℕ} (hk : k ≤ m) : (firstCalls m k).card = k := by
  have : (firstCalls m k).map Fin.valEmbedding = range k := by
    ext x
    simp only [firstCalls, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_range]
    exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  calc (firstCalls m k).card = ((firstCalls m k).map Fin.valEmbedding).card := (card_map _).symm
    _ = k := by rw [this, card_range]

/-- Two sums against a common threshold: if every term on `A` is at most `c`, every term on `B` is
at least `c`, and `|A| = |B|`, then the sum over `A` is at most the sum over `B`. -/
private theorem sum_le_sum_of_le_threshold {A B : Finset (Fin m)} {q : Fin m → ℝ} {c : ℝ}
    (hA : ∀ a ∈ A, q a ≤ c) (hB : ∀ b ∈ B, c ≤ q b) (hcard : A.card = B.card) :
    ∑ a ∈ A, q a ≤ ∑ b ∈ B, q b := by
  have h1 := sum_le_card_nsmul A q c hA
  have h2 := card_nsmul_le_sum B q c hB
  rw [hcard] at h1
  exact h1.trans h2

/-- **The first calls have the smallest total.** If the calls are indexed in decreasing order of
the posterior probabilities `p` (`Antitone p`), then for every call set `R` the first `|R|` calls
have total `∑ (1 - p i)` at most that of `R`. -/
theorem sum_firstCalls_le_sum {p : Fin m → ℝ} (hp : Antitone p) (R : Finset (Fin m)) :
    ∑ i ∈ firstCalls m R.card, (1 - p i) ≤ ∑ i ∈ R, (1 - p i) := by
  classical
  set n := R.card with hn
  have hnm : n ≤ m := by simpa using card_le_univ R
  set P := firstCalls m n
  have hcard : (P \ R).card = (R \ P).card := by
    rw [card_sdiff, card_sdiff, card_firstCalls hnm, inter_comm]
  have key : ∑ i ∈ P \ R, (1 - p i) ≤ ∑ i ∈ R \ P, (1 - p i) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hP : P \ R = ∅ := by
        ext i
        simp [P, firstCalls, h0]
      have hR : R \ P = ∅ := card_eq_zero.1 (by rw [← hcard, hP, card_empty])
      simp [hP, hR]
    · set j : Fin m := ⟨n - 1, by omega⟩
      refine sum_le_sum_of_le_threshold (c := 1 - p j) (fun a ha => ?_) (fun b hb => ?_) hcard
      · have : (a : ℕ) < n := by simpa [P, firstCalls] using (mem_sdiff.1 ha).1
        have : a ≤ j := by simp only [Fin.le_def, j]; omega
        linarith [hp this]
      · have : ¬ (b : ℕ) < n := by simpa [P, firstCalls] using (mem_sdiff.1 hb).2
        have : j ≤ b := by simp only [Fin.le_def, j]; omega
        linarith [hp this]
  calc ∑ i ∈ P, (1 - p i) = ∑ i ∈ P ∩ R, (1 - p i) + ∑ i ∈ P \ R, (1 - p i) :=
        (sum_inter_add_sum_sdiff P R _).symm
    _ ≤ ∑ i ∈ P ∩ R, (1 - p i) + ∑ i ∈ R \ P, (1 - p i) := by linarith
    _ = ∑ i ∈ R, (1 - p i) := by rw [inter_comm]; exact sum_inter_add_sum_sdiff R P _

/-- **Running means of sorted error probabilities are nondecreasing.** If the calls are indexed in
decreasing order of `p` (`Antitone p`), then for `1 ≤ j ≤ k ≤ m` the posterior expected false
discovery rate of the first `j` calls is at most that of the first `k` calls. -/
theorem posteriorExpectedFDR_firstCalls_mono {p : Fin m → ℝ} (hp : Antitone p) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ m) :
    posteriorExpectedFDR p (firstCalls m j) ≤ posteriorExpectedFDR p (firstCalls m k) := by
  classical
  have hsub : firstCalls m j ⊆ firstCalls m k := fun i hi => by
    simp only [firstCalls, mem_filter, mem_univ, true_and] at hi ⊢
    omega
  set c := 1 - p ⟨j - 1, by omega⟩
  have hA : ∑ i ∈ firstCalls m j, (1 - p i) ≤ j * c := by
    have := sum_le_card_nsmul (firstCalls m j) (fun i => 1 - p i) c fun i hi => by
      have : (i : ℕ) < j := by simpa [firstCalls] using hi
      have : i ≤ (⟨j - 1, by omega⟩ : Fin m) := by simp only [Fin.le_def]; omega
      linarith [hp this]
    simpa [card_firstCalls (hjk.trans hk)] using this
  have hB : (k - j : ℝ) * c ≤ ∑ i ∈ firstCalls m k \ firstCalls m j, (1 - p i) := by
    have := card_nsmul_le_sum (firstCalls m k \ firstCalls m j) (fun i => 1 - p i) c fun i hi => by
      have : ¬ (i : ℕ) < j := by simpa [firstCalls] using (mem_sdiff.1 hi).2
      have : (⟨j - 1, by omega⟩ : Fin m) ≤ i := by simp only [Fin.le_def]; omega
      linarith [hp this]
    rw [card_sdiff_of_subset hsub, card_firstCalls hk, card_firstCalls (hjk.trans hk)] at this
    simpa [Nat.cast_sub hjk] using this
  have hsplit := sum_sdiff hsub (f := fun i => 1 - p i)
  unfold posteriorExpectedFDR
  rw [card_firstCalls (hjk.trans hk), card_firstCalls hk, ← hsplit,
    div_le_div_iff₀ (by exact_mod_cast hj) (by exact_mod_cast hj.trans hjk)]
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hkj : (0 : ℝ) ≤ k - j := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hA hkj, mul_le_mul_of_nonneg_left hB hj0]

/-- **The largest call set with controlled posterior expected FDR.** Let the calls be indexed in
decreasing order of their posterior probabilities `p` (`Antitone p`; ties in any order), let
`γ ≥ 0`, and let `k = bayesFDRCount p γ`, the length of the longest prefix whose posterior expected
false discovery rate is at most `γ`. Then

1. the first `k` calls have posterior expected FDR at most `γ`;
2. every call set `R` with posterior expected FDR at most `γ` has at most `k` calls;
3. every prefix of length `j ≤ k` has posterior expected FDR at most `γ`, and every prefix of
   length `k < j ≤ m` exceeds `γ`, so summing `1 - p i` in this order and stopping before the
   running mean first exceeds `γ` selects the same `k` calls.

Source: J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, *Varlociraptor: enhancing
sensitivity and controlling false discovery rate in somatic indel discovery*, Genome Biology 21
(2020), 98, section "False discovery rate control" (the largest call set with expected FDR at most
`γ`, obtained by sorting the calls by `1 - p i` in ascending order). -/
theorem bayesFDRCount_spec {p : Fin m → ℝ} (hp : Antitone p) {γ : ℝ} (hγ : 0 ≤ γ) :
    posteriorExpectedFDR p (firstCalls m (bayesFDRCount p γ)) ≤ γ ∧
      (∀ R : Finset (Fin m), posteriorExpectedFDR p R ≤ γ → R.card ≤ bayesFDRCount p γ) ∧
      (∀ j ≤ bayesFDRCount p γ, posteriorExpectedFDR p (firstCalls m j) ≤ γ) ∧
      (∀ j, bayesFDRCount p γ < j → j ≤ m → γ < posteriorExpectedFDR p (firstCalls m j)) := by
  have h0 : posteriorExpectedFDR p (firstCalls m 0) ≤ γ := by
    simpa [posteriorExpectedFDR, firstCalls] using hγ
  have hspec : posteriorExpectedFDR p (firstCalls m (bayesFDRCount p γ)) ≤ γ :=
    Nat.findGreatest_spec (P := fun k => posteriorExpectedFDR p (firstCalls m k) ≤ γ)
      (Nat.zero_le m) h0
  have hle : bayesFDRCount p γ ≤ m := Nat.findGreatest_le m
  refine ⟨hspec, fun R hR => ?_, fun j hj => ?_, fun j hj hjm => ?_⟩
  · have hRm : R.card ≤ m := by simpa using card_le_univ R
    refine Nat.le_findGreatest (P := fun k => posteriorExpectedFDR p (firstCalls m k) ≤ γ) hRm ?_
    rcases Nat.eq_zero_or_pos R.card with h | hpos
    · simpa [h] using h0
    · refine le_trans ?_ hR
      unfold posteriorExpectedFDR
      rw [card_firstCalls hRm]
      exact div_le_div_of_nonneg_right (sum_firstCalls_le_sum hp R) (by positivity)
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact h0
    · exact (posteriorExpectedFDR_firstCalls_mono hp hpos hj hle).trans hspec
  · exact not_le.1
      (Nat.findGreatest_is_greatest (P := fun k => posteriorExpectedFDR p (firstCalls m k) ≤ γ)
        hj hjm)

end MathlibExt.Probability.Statistics.MultipleTesting
