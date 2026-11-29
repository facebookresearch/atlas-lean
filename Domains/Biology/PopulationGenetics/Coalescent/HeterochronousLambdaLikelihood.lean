/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.HazardMarkedPointProcess
public import Domains.Biology.PopulationGenetics.Coalescent.BetaCoalescent

/-!
# The heterochronous Λ-coalescent likelihood with variable effective population size

Let `Λ` be a finite measure on `[0, 1]`, with Pitman's merger rates `λ_{b,k}` and total merger
rates `λ_b = ∑_{k=2}^b C(b, k) λ_{b,k}` (`LambdaCoalescent`). Haploid samples are collected at
times `s ℓ ≥ 0` (`c ℓ` of them at `s ℓ`), and time runs backwards from `0`. In the heterochronous
Λ-coalescent with effective population size `Ne(t)` (Hoscheit–Pybus 2019; Zhang–Palacios 2025,
§2(a)), while `b` lineages are extant at time `u` each set of `k` of them merges into one at
rate `λ_{b,k} / Ne(u)`, and samples join the genealogy at their collection times. This file builds
that process with `HazardProcess` (rates `labelledRate`, the extant lineages being numbered by
their positions `0, …, b - 1`) and proves that the block sizes `m` and times `t` of its coalescent
events have the density (Zhang–Palacios 2025, Eq. (2.3))

`p(m, t) = exp (-∫_0^∞ λ_{A(u)} / Ne(u) du) ∏_k C(A(t_k), m_k) λ_{A(t_k),m_k} / Ne(t_k)`

on `0 < t₀ < ⋯ < t_{K-1}`, where `A(u)` is the number of extant lineages (`lineageCount`). The
density factors into the density of the event times of the point process with total rate
`λ_{A(t)} / Ne(t)` and the block-size probability `∏_k C(A(t_k), m_k) λ_{A(t_k),m_k} / λ_{A(t_k)}`,
which does not involve `Ne` (Eq. (2.4)); given the block sizes and times the merging sets are
uniform, which makes the block sizes and times sufficient for `(Ne, Λ)`; and for the
Beta(2 - α, α)-coalescent the block-size probability is the pseudo-likelihood (3.1) in Beta
functions.

## Main definitions

* `sampledBefore`, `lineageCount`: the samples collected before `u` and the extant lineages
  `A(u)`.
* `likelihood`, `pointProcessLikelihood`, `blockSizeProb`, `labelledLikelihood`: the likelihood
  (2.3), its two factors (2.4), and the likelihood of a labelled genealogy.
* `labelledRate`, `labelledNext`: the heterochronous Λ-coalescent as a `HazardProcess`.
* `forcedRate`, `forcedNext`: the point process of coalescent events with prescribed block sizes.
* `labelledEventSet`, `sizeEventSet`, `forcedEventSet`: the events whose probabilities are
  computed.

## Main results

* `heterochronous_lambda_likelihood`: the densities, the factorisation, sufficiency and the
  Beta-coalescent block-size probability.

## Implementation notes

The likelihoods are `ℝ≥0∞`-valued, with `exp (-∫ …)` the `EReal` exponential of a lower integral,
so that an infinite integral gives `0`. Lineage counts are natural numbers, with truncated
subtraction, which is exact on genealogies. A density is stated for each number `K` of events as
the probability of a measurable set of event times `B ⊆ ℝ^K`. The sampling times need not be
distinct or ordered, and the first need not be `0`.

## References

* J. Zhang and J. A. Palacios, *Multiple merger coalescent inference of effective population
  size*, Philos. Trans. R. Soc. B 380 (2025), 20230306, §2, Eqs. (2.1)–(2.4), and §3, Eq. (3.1).
* P. Hoscheit and O. G. Pybus, *The multifurcating skyline plot*, Virus Evol. 5 (2019), vez031.
* J. Pitman, *Coalescents with multiple collisions*, Ann. Probab. 27 (1999), 1870–1902.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.BetaCoalescent

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.HeterochronousLambda

/-! ### Sampling and lineage counts -/

section Counts

variable {L : ℕ} (s : Fin L → ℝ) (c : Fin L → ℕ)

/-- The number `∑_ℓ n_ℓ 1(s_ℓ < u)` of samples collected strictly before time `u` (backwards),
when `c ℓ` samples are collected at time `s ℓ`. -/
def sampledBefore (u : ℝ) : ℕ := ∑ ℓ, if s ℓ < u then c ℓ else 0

/-- The number of lineages `A(u) = ∑_ℓ n_ℓ 1(s_ℓ < u) - ∑_k (m_k - 1) 1(t_k < u)` extant at
time `u`, for coalescent events at times `t k` merging `m k` lineages each (Zhang–Palacios 2025,
§2(a)). It is read in `ℕ`, with truncated subtraction, which is exact on genealogies. -/
def lineageCount {K : ℕ} (m : Fin K → ℕ) (t : Fin K → ℝ) (u : ℝ) : ℕ :=
  sampledBefore s c u - ∑ k, if t k < u then m k - 1 else 0

/-- The positions `0, …, b - 1` among `n`, which label the `b` lineages extant at a time. -/
def positions (n b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < b

lemma sampledBefore_le (u : ℝ) : sampledBefore s c u ≤ ∑ ℓ, c ℓ :=
  Finset.sum_le_sum fun ℓ _ => by split_ifs <;> omega

lemma sampledBefore_eq_zero (hs : ∀ ℓ, 0 ≤ s ℓ) {u : ℝ} (hu : u ≤ 0) : sampledBefore s c u = 0 :=
  Finset.sum_eq_zero fun ℓ _ => by
    rw [ite_eq_right (not_lt.2 (hu.trans (hs ℓ)))]

lemma monotone_sampledBefore : Monotone (sampledBefore s c) := fun u v huv =>
  Finset.sum_le_sum fun ℓ _ => by
    by_cases h : s ℓ < u
    · rw [ite_eq_left h, ite_eq_left (h.trans_le huv)]
    · rw [ite_eq_right h]; exact Nat.zero_le _

lemma measurable_sampledBefore : Measurable (sampledBefore s c) :=
  (monotone_sampledBefore s c).measurable

lemma card_positions {n b : ℕ} (hb : b ≤ n) : (positions n b).card = b := by
  rw [positions, Fin.card_filter_val_lt, min_eq_right hb]

end Counts

/-! ### The likelihood and its factors -/

section Likelihood

variable {L : ℕ} (s : Fin L → ℝ) (c : Fin L → ℕ) (Λ : Measure I) [IsFiniteMeasure Λ]
  (Ne : ℝ → ℝ)

/-- **The heterochronous Λ-coalescent likelihood** (Zhang–Palacios 2025, Eq. (2.3)): for
coalescent times `t k` with block sizes `m k`, extant lineage counts `A(u)` (`lineageCount`) and
an effective population size `Ne`,
`1{0 < t₀ < ⋯ < t_{K-1}} exp (-∫_0^∞ ∑_{j=2}^{A(u)} C(A(u), j) λ_{A(u),j} / Ne(u) du)
∏_k C(A(t_k), m_k) λ_{A(t_k),m_k} / Ne(t_k)`, with `λ_{b,j}` Pitman's merger rate and the inner
sum the total merger rate `totalMergerRate Λ (A u)`. The exponential of an infinite integral is
`0`. Under the hypotheses of `heterochronous_lambda_likelihood` (sampling times `≥ 0`, `Ne`
measurable and positive on `(0, ∞)` with `1 / Ne` integrable on every `[0, t]`), it is the
density of the block sizes and times of the heterochronous Λ-coalescent. -/
def likelihood {K : ℕ} (m : Fin K → ℕ) (t : Fin K → ℝ) : ℝ≥0∞ :=
  (if (∀ k, 0 < t k) ∧ StrictMono t then 1 else 0) *
    EReal.exp (-((∫⁻ u in Ioi 0, ENNReal.ofReal
      (totalMergerRate Λ (lineageCount s c m t u) / Ne u) : ℝ≥0∞) : EReal)) *
    ∏ k, ENNReal.ofReal (((lineageCount s c m t (t k)).choose (m k) : ℝ) *
      mergerRate Λ (lineageCount s c m t (t k)) (m k) / Ne (t k))

/-- The likelihood `1{0 < t₀ < ⋯ < t_{K-1}} exp (-∫_0^∞ λ_{A(u)} / Ne(u) du)
∏_k λ_{A(t_k)} / Ne(t_k)` of the coalescent event times as a point process with total rate
`λ_{A(t)} / Ne(t)` (`λ_b` the total merger rate), the lineage counts `A` being those of the
block sizes `m`. Under the hypotheses of `heterochronous_lambda_likelihood`, it is the density
of the event times of the point process with that rate in which the `k`-th event merges `m k`
lineages. -/
def pointProcessLikelihood {K : ℕ} (m : Fin K → ℕ) (t : Fin K → ℝ) : ℝ≥0∞ :=
  (if (∀ k, 0 < t k) ∧ StrictMono t then 1 else 0) *
    EReal.exp (-((∫⁻ u in Ioi 0, ENNReal.ofReal
      (totalMergerRate Λ (lineageCount s c m t u) / Ne u) : ℝ≥0∞) : EReal)) *
    ∏ k, ENNReal.ofReal (totalMergerRate Λ (lineageCount s c m t (t k)) / Ne (t k))

/-- **The block-size probability** (Zhang–Palacios 2025, Eqs. (2.4) and (3.1)):
`∏_k C(A(t_k), m_k) λ_{A(t_k),m_k} / λ_{A(t_k)}`. Each factor `C(b, m) λ_{b,m} / λ_b`, with
`b = A(t_k)`, is the probability (2.1) that a merger among `b` lineages has size `m`; over
`2 ≤ m ≤ b` these add up to `1` when `λ_b ≠ 0` (`heterochronous_lambda_likelihood`). It does not
involve the effective population size. A factor with total rate `λ_b = 0` is `0`. -/
def blockSizeProb {K : ℕ} (m : Fin K → ℕ) (t : Fin K → ℝ) : ℝ :=
  ∏ k, ((lineageCount s c m t (t k)).choose (m k) : ℝ) *
    mergerRate Λ (lineageCount s c m t (t k)) (m k) /
      totalMergerRate Λ (lineageCount s c m t (t k))

/-- The likelihood of a labelled genealogy: as `likelihood`, with the factor of the `k`-th event
the rate `λ_{A(t_k),|S_k|} / Ne(t_k)` at which the given set `S k` of the extant lineages (by
their positions `0, …, A(t_k) - 1`) merges, and `0` if `S k` is not a set of extant lineages. -/
def labelledLikelihood {K : ℕ} (S : Fin K → Finset (Fin (∑ ℓ, c ℓ))) (t : Fin K → ℝ) :
    ℝ≥0∞ :=
  (if (∀ k, 0 < t k) ∧ StrictMono t then 1 else 0) *
    EReal.exp (-((∫⁻ u in Ioi 0, ENNReal.ofReal
      (totalMergerRate Λ (lineageCount s c (fun k => (S k).card) t u) / Ne u) : ℝ≥0∞) :
        EReal)) *
    ∏ k, ENNReal.ofReal
      (if S k ⊆ positions (∑ ℓ, c ℓ) (lineageCount s c (fun k => (S k).card) t (t k)) then
        mergerRate Λ (lineageCount s c (fun k => (S k).card) t (t k)) (S k).card / Ne (t k)
      else 0)

end Likelihood

/-! ### The processes -/

section Process

variable {L : ℕ} (s : Fin L → ℝ) (c : Fin L → ℕ) (Λ : Measure I) [IsFiniteMeasure Λ]
  (Ne : ℝ → ℝ)

/-- The merger rates of the heterochronous Λ-coalescent with effective population size `Ne`:
after mergers have removed `r` lineages, at time `u` the lineages extant are those at positions
`0, …, b - 1` with `b = ∑_ℓ n_ℓ 1(s_ℓ < u) - r` (numbered by a fixed rule from the past of the
genealogy), and the set `S` of them merges at rate `λ_{b,|S|} / Ne(u)`; other sets do not
merge. -/
def labelledRate (r : ℕ) (u : ℝ) (S : Finset (Fin (∑ ℓ, c ℓ))) : ℝ :=
  if S ⊆ positions (∑ ℓ, c ℓ) (sampledBefore s c u - r) then
    mergerRate Λ (sampledBefore s c u - r) S.card / Ne u
  else 0

/-- The number of lineages removed by mergers after a merger of the set `S`. -/
def labelledNext {n : ℕ} (r : ℕ) (S : Finset (Fin n)) : ℕ := r + (S.card - 1)

/-- The rate `λ_b / Ne(u)` of coalescent events at time `u` in the state `(ms, r)` of a point
process whose coming events merge `ms` lineages each, in order, after mergers have removed `r`
lineages: `b = ∑_ℓ n_ℓ 1(s_ℓ < u) - r` lineages are extant. -/
def forcedRate (p : List ℕ × ℕ) (u : ℝ) (_ : Unit) : ℝ :=
  totalMergerRate Λ (sampledBefore s c u - p.2) / Ne u

/-- The state after an event of the point process with prescribed block sizes: the first of the
coming block sizes `ms` is used, and its merger removes `ms₀ - 1` lineages. -/
def forcedNext (p : List ℕ × ℕ) (_ : Unit) : List ℕ × ℕ :=
  (p.1.tail, p.2 + (p.1.headD 1 - 1))

/-- The inputs for which the heterochronous Λ-coalescent with effective population size `Ne`,
built from the rates `labelledRate` by `HazardProcess` (started at time `0` with no lineage
removed), has exactly `K` coalescent events, the `k`-th merging the lineages at the positions
`S k`, at times in `B`. -/
def labelledEventSet (K : ℕ) (S : Fin K → Finset (Fin (∑ ℓ, c ℓ))) (B : Set (Fin K → ℝ)) :
    Set (ℕ → ℝ × ℝ) :=
  HazardProcess.eventSet (labelledRate s c Λ Ne) labelledNext 0 0 K S B

/-- The inputs for which the heterochronous Λ-coalescent with effective population size `Ne`
(built as in `labelledEventSet`) has exactly `K` coalescent events, the `k`-th merging `m k`
lineages, at times in `B`. -/
def sizeEventSet (K : ℕ) (m : Fin K → ℕ) (B : Set (Fin K → ℝ)) : Set (ℕ → ℝ × ℝ) :=
  {ω | (∀ i : Fin K,
      (HazardProcess.event (labelledRate s c Λ Ne) labelledNext i 0 0 ω).1 ≠ ⊤ ∧
      (HazardProcess.event (labelledRate s c Λ Ne) labelledNext i 0 0 ω).2.card = m i) ∧
    (fun i : Fin K =>
      (HazardProcess.event (labelledRate s c Λ Ne) labelledNext i 0 0 ω).1.toReal) ∈ B ∧
    (HazardProcess.event (labelledRate s c Λ Ne) labelledNext K 0 0 ω).1 = ⊤}

/-- The inputs for which the point process of coalescent events with total rate
`λ_{A(t)} / Ne(t)`, whose `k`-th event merges `m k` lineages (built from `forcedRate` by
`HazardProcess`, started at time `0`), has exactly `K` events, at times in `B`. -/
def forcedEventSet (K : ℕ) (m : Fin K → ℕ) (B : Set (Fin K → ℝ)) : Set (ℕ → ℝ × ℝ) :=
  HazardProcess.eventSet (forcedRate s c Λ Ne) forcedNext (List.ofFn m, 0) 0 K (fun _ => ()) B

end Process

/-! ### Rates: sums, positivity, measurability, integrability -/

section Rates

variable {L : ℕ} {s : Fin L → ℝ} {c : Fin L → ℕ} {Λ : Measure I} [IsFiniteMeasure Λ]
  {Ne : ℝ → ℝ}

/- Summing a function of the size over the subsets of the first `b` positions. -/
lemma sum_ite_subset_positions {n b : ℕ} (hb : b ≤ n) (g : ℕ → ℝ) :
    ∑ S : Finset (Fin n), (if S ⊆ positions n b then g S.card else 0) =
      ∑ k ∈ Finset.range (b + 1), (b.choose k : ℝ) * g k := by
  rw [← Finset.sum_filter, show Finset.univ.filter (· ⊆ positions n b) =
      (positions n b).powerset by ext S; simp, Finset.sum_powerset_apply_card,
    card_positions hb]
  simp [nsmul_eq_mul]

/- The number of sets of `k` of the first `b` positions. -/
lemma card_filter_card_subset {n b : ℕ} (hb : b ≤ n) (k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ S ⊆ positions n b).card =
      b.choose k := by
  have : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ S ⊆ positions n b) =
      Finset.powersetCard k (positions n b) := by
    ext S
    simp [Finset.mem_powersetCard, and_comm]
  rw [this, Finset.card_powersetCard, card_positions hb]

/- Pitman's rate vanishes with no lineages. -/
lemma mergerRate_zero_left (k : ℕ) : mergerRate Λ 0 k = 0 := by
  simp only [mergerRate]
  exact ite_eq_right (by omega)

/- Pitman's rates of mergers of fewer than two lineages vanish. -/
lemma mergerRate_of_lt_two {b k : ℕ} (hk : k < 2) : mergerRate Λ b k = 0 := by
  simp only [mergerRate]
  exact ite_eq_right (by omega)

/- The total rate of the labelled rates is the total merger rate over `Ne`. -/
lemma totalRate_labelledRate (r : ℕ) (u : ℝ) :
    HazardProcess.totalRate (labelledRate s c Λ Ne) r u =
      totalMergerRate Λ (sampledBefore s c u - r) / Ne u := by
  have hb : sampledBefore s c u - r ≤ ∑ ℓ, c ℓ := (Nat.sub_le _ _).trans (sampledBefore_le s c u)
  unfold HazardProcess.totalRate labelledRate
  rw [sum_ite_subset_positions hb (fun k => mergerRate Λ (sampledBefore s c u - r) k / Ne u),
    totalMergerRate, Finset.sum_div]
  simp_rw [mul_div_assoc]
  symm
  refine Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_
  · have := Finset.mem_Icc.1 hk
    exact Finset.mem_range.2 (by omega)
  · have h1 := Finset.mem_range.1 hk
    have h2 : ¬(2 ≤ k ∧ k ≤ sampledBefore s c u - r) := fun h => hk' (Finset.mem_Icc.2 h)
    rw [mergerRate_of_lt_two (by omega), zero_div, mul_zero]

/- The total merger rate vanishes with no lineages. -/
lemma totalMergerRate_zero_left : totalMergerRate Λ 0 = 0 := by
  simp [totalMergerRate]

lemma labelledRate_nonneg (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u) (r : ℕ)
    (u : ℝ) (S : Finset (Fin (∑ ℓ, c ℓ))) : 0 ≤ labelledRate s c Λ Ne r u S := by
  unfold labelledRate
  split_ifs
  · rcases le_or_gt u 0 with hu | hu
    · rw [sampledBefore_eq_zero s c hs hu, Nat.zero_sub, mergerRate_zero_left, zero_div]
    · exact div_nonneg (mergerRate_nonneg Λ _ _) (hNe_pos u hu).le
  · exact le_rfl

lemma forcedRate_nonneg (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (p : List ℕ × ℕ) (u : ℝ) (y : Unit) : 0 ≤ forcedRate s c Λ Ne p u y := by
  unfold forcedRate
  rcases le_or_gt u 0 with hu | hu
  · rw [sampledBefore_eq_zero s c hs hu, Nat.zero_sub, totalMergerRate_zero_left, zero_div]
  · exact div_nonneg (totalMergerRate_nonneg Λ _) (hNe_pos u hu).le

lemma measurable_labelledRate (hNe_meas : Measurable Ne) (r : ℕ)
    (S : Finset (Fin (∑ ℓ, c ℓ))) : Measurable fun u => labelledRate s c Λ Ne r u S := by
  have hN := measurable_sampledBefore s c
  unfold labelledRate
  refine Measurable.ite (hN (MeasurableSet.of_discrete
    (s := {b : ℕ | S ⊆ positions (∑ ℓ, c ℓ) (b - r)}))) ?_ measurable_const
  exact ((measurable_from_nat (f := fun b => mergerRate Λ (b - r) S.card)).comp hN).div hNe_meas

lemma measurable_forcedRate (hNe_meas : Measurable Ne) (p : List ℕ × ℕ) (y : Unit) :
    Measurable fun u => forcedRate s c Λ Ne p u y :=
  ((measurable_from_nat (f := fun b => totalMergerRate Λ (b - p.2))).comp
    (measurable_sampledBefore s c)).div hNe_meas

/- A total merger rate of a bounded, measurable lineage count that vanishes before time `0`,
divided by `Ne`, is locally integrable when `1 / Ne` is integrable on `[0, t]`. -/
lemma locallyIntegrable_totalMergerRate_div
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) {β : ℝ → ℕ}
    (hβ : Measurable β) {n : ℕ} (hβn : ∀ u, β u ≤ n) (hβ0 : ∀ u, u ≤ 0 → β u = 0) :
    LocallyIntegrable (fun u => totalMergerRate Λ (β u) / Ne u) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hk.isBounded
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hkR : k ⊆ Icc (-R) R := hR₀.trans (by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))
  refine IntegrableOn.mono_set ?_ hkR
  rw [← Icc_union_Ioc_eq_Icc (by linarith : -R ≤ 0) hR.le]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_zero (μ := volume) (s := Icc (-R) 0)).congr_fun
      (fun u hu => ?_) measurableSet_Icc
    simp [hβ0 u hu.2, totalMergerRate_zero_left]
  · have hint : IntegrableOn (fun u => (Ne u)⁻¹) (Ioc 0 R) := (hNe_int R hR).1
    have := hint.bdd_mul (c := totalMergerRate Λ n)
      ((measurable_from_nat (f := fun b => totalMergerRate Λ b)).comp hβ).aestronglyMeasurable
      (ae_of_all _ fun u => by
        simp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (totalMergerRate_nonneg Λ _)]
        exact totalMergerRate_mono Λ (hβn u))
    simp only [div_eq_mul_inv]
    exact this

lemma locallyIntegrable_totalRate_labelledRate (hs : ∀ ℓ, 0 ≤ s ℓ)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) (r : ℕ) :
    LocallyIntegrable (HazardProcess.totalRate (labelledRate s c Λ Ne) r) volume := by
  rw [show HazardProcess.totalRate (labelledRate s c Λ Ne) r =
    fun u => totalMergerRate Λ (sampledBefore s c u - r) / Ne u from
      funext (totalRate_labelledRate r)]
  exact locallyIntegrable_totalMergerRate_div hNe_int
    ((measurable_from_nat (f := fun b => b - r)).comp (measurable_sampledBefore s c))
    (fun u => (Nat.sub_le _ _).trans (sampledBefore_le s c u))
    (fun u hu => by rw [sampledBefore_eq_zero s c hs hu, Nat.zero_sub])

lemma totalRate_forcedRate (p : List ℕ × ℕ) (u : ℝ) :
    HazardProcess.totalRate (forcedRate s c Λ Ne) p u = forcedRate s c Λ Ne p u () := by
  simp [HazardProcess.totalRate]

lemma locallyIntegrable_totalRate_forcedRate (hs : ∀ ℓ, 0 ≤ s ℓ)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t)
    (p : List ℕ × ℕ) :
    LocallyIntegrable (HazardProcess.totalRate (forcedRate s c Λ Ne) p) volume := by
  rw [show HazardProcess.totalRate (forcedRate s c Λ Ne) p =
    fun u => totalMergerRate Λ (sampledBefore s c u - p.2) / Ne u from
      funext fun u => totalRate_forcedRate p u]
  exact locallyIntegrable_totalMergerRate_div hNe_int
    ((measurable_from_nat (f := fun b => b - p.2)).comp (measurable_sampledBefore s c))
    (fun u => (Nat.sub_le _ _).trans (sampledBefore_le s c u))
    (fun u hu => by rw [sampledBefore_eq_zero s c hs hu, Nat.zero_sub])

end Rates

/-! ### The states of the processes along a genealogy -/

section States

/- Along strictly increasing event times, the lineages removed before time `u`. -/
lemma stateBefore_labelledNext {n : ℕ} : ∀ (K r : ℕ) (S : Fin K → Finset (Fin n))
    (t : Fin K → ℝ) (u : ℝ), StrictMono t →
      HazardProcess.stateBefore labelledNext K r S t u =
        r + ∑ k, if t k < u then (S k).card - 1 else 0
  | 0, r, S, t, u, _ => by simp [HazardProcess.stateBefore]
  | K + 1, r, S, t, u, ht => by
    have htail : StrictMono (Fin.tail t) := fun a b hab => ht (Fin.succ_lt_succ_iff.2 hab)
    rw [HazardProcess.stateBefore, Fin.sum_univ_succ]
    by_cases h0 : t 0 < u
    · rw [ite_eq_left h0, ite_eq_left h0, stateBefore_labelledNext K _ _ _ u htail,
        labelledNext, Nat.add_assoc]
      rfl
    · rw [ite_eq_right h0, ite_eq_right h0, Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun h => h0 ((ht (Fin.succ_pos j)).trans h), Nat.add_zero, Nat.add_zero]

/- The lineages removed before the `k`-th event. -/
lemma stateAt_labelledNext {n : ℕ} : ∀ (K r : ℕ) (S : Fin K → Finset (Fin n)) (k : Fin K),
    HazardProcess.stateAt labelledNext K r S k =
      r + ∑ j, if j < k then (S j).card - 1 else 0
  | 0, _, _, k => k.elim0
  | K + 1, r, S, k => by
    induction k using Fin.cases with
    | zero => simp [HazardProcess.stateAt]
    | succ k =>
      simp only [HazardProcess.stateAt, Fin.cases_succ]
      rw [stateAt_labelledNext K, Fin.sum_univ_succ, labelledNext, Nat.add_assoc]
      simp [Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.tail]

/- Along strictly increasing event times, the lineages removed before time `u` by the point
process with prescribed block sizes. -/
lemma stateBefore_forcedNext : ∀ (K : ℕ) (m : Fin K → ℕ) (r : ℕ) (y : Fin K → Unit)
    (t : Fin K → ℝ) (u : ℝ), StrictMono t →
      (HazardProcess.stateBefore forcedNext K (List.ofFn m, r) y t u).2 =
        r + ∑ k, if t k < u then m k - 1 else 0
  | 0, m, r, y, t, u, _ => by simp [HazardProcess.stateBefore]
  | K + 1, m, r, y, t, u, ht => by
    have htail : StrictMono (Fin.tail t) := fun a b hab => ht (Fin.succ_lt_succ_iff.2 hab)
    rw [HazardProcess.stateBefore, Fin.sum_univ_succ]
    by_cases h0 : t 0 < u
    · rw [ite_eq_left h0, ite_eq_left h0]
      have hnext : forcedNext (List.ofFn m, r) (y 0) =
          (List.ofFn (Fin.tail m), r + (m 0 - 1)) := by
        simp only [forcedNext, List.ofFn_succ, List.tail_cons, List.headD_cons]
        rfl
      rw [hnext, stateBefore_forcedNext K _ _ _ _ u htail, Nat.add_assoc]
      rfl
    · rw [ite_eq_right h0, ite_eq_right h0, Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun h => h0 ((ht (Fin.succ_pos j)).trans h)]
      simp

/- The lineages removed before the `k`-th event by the point process with prescribed block
sizes. -/
lemma stateAt_forcedNext : ∀ (K : ℕ) (m : Fin K → ℕ) (r : ℕ) (y : Fin K → Unit) (k : Fin K),
    (HazardProcess.stateAt forcedNext K (List.ofFn m, r) y k).2 =
      r + ∑ j, if j < k then m j - 1 else 0
  | 0, _, _, _, k => k.elim0
  | K + 1, m, r, y, k => by
    induction k using Fin.cases with
    | zero => simp [HazardProcess.stateAt]
    | succ k =>
      have hnext : forcedNext (List.ofFn m, r) (y 0) =
          (List.ofFn (Fin.tail m), r + (m 0 - 1)) := by
        simp only [forcedNext, List.ofFn_succ, List.tail_cons, List.headD_cons]
        rfl
      simp only [HazardProcess.stateAt, Fin.cases_succ]
      rw [hnext, stateAt_forcedNext K, Fin.sum_univ_succ, Nat.add_assoc]
      simp [Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.tail]

end States

/-! ### The densities in closed form -/

section ClosedForms

variable {L : ℕ} {s : Fin L → ℝ} {c : Fin L → ℕ} {Λ : Measure I} [IsFiniteMeasure Λ]
  {Ne : ℝ → ℝ}

/- The density of a labelled genealogy is `labelledLikelihood`. -/
lemma density_labelledRate (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) (K : ℕ)
    (S : Fin K → Finset (Fin (∑ ℓ, c ℓ))) (t : Fin K → ℝ) :
    HazardProcess.density (labelledRate s c Λ Ne) labelledNext K 0 0 S t =
      labelledLikelihood s c Λ Ne S t := by
  rw [HazardProcess.density_eq (labelledRate_nonneg hs hNe_pos)
    (locallyIntegrable_totalRate_labelledRate hs hNe_int)]
  unfold labelledLikelihood
  by_cases hc : (∀ k, 0 < t k) ∧ StrictMono t
  · have hE : (∫⁻ u in Ioi 0, ENNReal.ofReal (HazardProcess.totalRate (labelledRate s c Λ Ne)
        (HazardProcess.stateBefore labelledNext K 0 S t u) u)) =
        ∫⁻ u in Ioi 0, ENNReal.ofReal
          (totalMergerRate Λ (lineageCount s c (fun k => (S k).card) t u) / Ne u) := by
      refine lintegral_congr fun u => ?_
      rw [totalRate_labelledRate, stateBefore_labelledNext _ _ _ _ _ hc.2, Nat.zero_add]
      rfl
    have hP : ∀ k, labelledRate s c Λ Ne (HazardProcess.stateAt labelledNext K 0 S k) (t k)
        (S k) = if S k ⊆ positions (∑ ℓ, c ℓ)
          (lineageCount s c (fun k => (S k).card) t (t k)) then
          mergerRate Λ (lineageCount s c (fun k => (S k).card) t (t k)) (S k).card / Ne (t k)
          else 0 := by
      intro k
      have hsum : (∑ j, if j < k then (S j).card - 1 else 0) =
          ∑ j, if t j < t k then (S j).card - 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by simp only [hc.2.lt_iff_lt]
      rw [labelledRate, stateAt_labelledNext, Nat.zero_add, hsum]
      rfl
    rw [hE]
    simp_rw [hP]
  · simp [hc]

/- The density of the event times of the point process with prescribed block sizes is
`pointProcessLikelihood`. -/
lemma density_forcedRate (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) (K : ℕ)
    (m : Fin K → ℕ) (t : Fin K → ℝ) :
    HazardProcess.density (forcedRate s c Λ Ne) forcedNext K (List.ofFn m, 0) 0
      (fun _ => ()) t = pointProcessLikelihood s c Λ Ne m t := by
  rw [HazardProcess.density_eq (forcedRate_nonneg hs hNe_pos)
    (locallyIntegrable_totalRate_forcedRate hs hNe_int)]
  unfold pointProcessLikelihood
  by_cases hc : (∀ k, 0 < t k) ∧ StrictMono t
  · have hE : (∫⁻ u in Ioi 0, ENNReal.ofReal (HazardProcess.totalRate (forcedRate s c Λ Ne)
        (HazardProcess.stateBefore forcedNext K (List.ofFn m, 0) (fun _ => ()) t u) u)) =
        ∫⁻ u in Ioi 0, ENNReal.ofReal
          (totalMergerRate Λ (lineageCount s c m t u) / Ne u) := by
      refine lintegral_congr fun u => ?_
      rw [totalRate_forcedRate, forcedRate, stateBefore_forcedNext _ _ _ _ _ _ hc.2,
        Nat.zero_add]
      rfl
    have hP : ∀ k, forcedRate s c Λ Ne
        (HazardProcess.stateAt forcedNext K (List.ofFn m, 0) (fun _ => ()) k) (t k) () =
        totalMergerRate Λ (lineageCount s c m t (t k)) / Ne (t k) := by
      intro k
      have hsum : (∑ j, if j < k then m j - 1 else 0) =
          ∑ j, if t j < t k then m j - 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by simp only [hc.2.lt_iff_lt]
      rw [forcedRate, stateAt_forcedNext, Nat.zero_add, hsum]
      rfl
    rw [hE]
    simp_rw [hP]
  · simp [hc]

/- The labelled likelihoods of the genealogies with block sizes `m` add up to `likelihood`. -/
lemma sum_labelledLikelihood {K : ℕ} (m : Fin K → ℕ) (t : Fin K → ℝ) :
    ∑ S ∈ Fintype.piFinset (fun k =>
        Finset.univ.filter fun S : Finset (Fin (∑ ℓ, c ℓ)) => S.card = m k),
      labelledLikelihood s c Λ Ne S t = likelihood s c Λ Ne m t := by
  classical
  have hS : ∀ S ∈ Fintype.piFinset (fun k =>
      Finset.univ.filter fun S : Finset (Fin (∑ ℓ, c ℓ)) => S.card = m k),
      labelledLikelihood s c Λ Ne S t =
        ((if (∀ k, 0 < t k) ∧ StrictMono t then 1 else 0) *
          EReal.exp (-((∫⁻ u in Ioi 0, ENNReal.ofReal
            (totalMergerRate Λ (lineageCount s c m t u) / Ne u) : ℝ≥0∞) : EReal))) *
        ∏ k, ENNReal.ofReal
          (if S k ⊆ positions (∑ ℓ, c ℓ) (lineageCount s c m t (t k)) then
            mergerRate Λ (lineageCount s c m t (t k)) (m k) / Ne (t k) else 0) := by
    intro S hS
    have hcard' : ∀ k, (S k).card = m k := fun k =>
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hS k)).2
    have hcard : (fun k => (S k).card) = m := funext hcard'
    unfold labelledLikelihood
    rw [hcard]
    simp only [hcard']
  rw [Finset.sum_congr rfl hS, ← Finset.mul_sum, ← Finset.prod_univ_sum
    (t := fun k => Finset.univ.filter fun S : Finset (Fin (∑ ℓ, c ℓ)) => S.card = m k)
    (f := fun k S => ENNReal.ofReal
      (if S ⊆ positions (∑ ℓ, c ℓ) (lineageCount s c m t (t k)) then
        mergerRate Λ (lineageCount s c m t (t k)) (m k) / Ne (t k) else 0))]
  unfold likelihood
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hA : lineageCount s c m t (t k) ≤ ∑ ℓ, c ℓ :=
    (Nat.sub_le _ _).trans (sampledBefore_le s c _)
  have hite : ∀ S ∈ Finset.univ.filter fun S : Finset (Fin (∑ ℓ, c ℓ)) => S.card = m k,
      ENNReal.ofReal (if S ⊆ positions (∑ ℓ, c ℓ) (lineageCount s c m t (t k)) then
        mergerRate Λ (lineageCount s c m t (t k)) (m k) / Ne (t k) else 0) =
      if S ⊆ positions (∑ ℓ, c ℓ) (lineageCount s c m t (t k)) then
        ENNReal.ofReal (mergerRate Λ (lineageCount s c m t (t k)) (m k) / Ne (t k)) else 0 :=
    fun S _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.sum_const, Finset.filter_filter,
    card_filter_card_subset hA, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]

end ClosedForms

/-! ### Factorisations -/

section Factorisations

variable {L : ℕ} {s : Fin L → ℝ} {c : Fin L → ℕ} {Λ : Measure I} [IsFiniteMeasure Λ]
  {Ne : ℝ → ℝ}

/- The event factor splits into the total-rate factor and the block-size probability. -/
lemma ofReal_choose_mul_mergerRate_div {b m : ℕ} {ν : ℝ} (hν : 0 < ν) :
    ENNReal.ofReal ((b.choose m : ℝ) * mergerRate Λ b m / ν) =
      ENNReal.ofReal (totalMergerRate Λ b / ν) *
        ENNReal.ofReal ((b.choose m : ℝ) * mergerRate Λ b m / totalMergerRate Λ b) := by
  rcases (totalMergerRate_nonneg Λ b).eq_or_lt with h0 | hpos
  · have hterm : (b.choose m : ℝ) * mergerRate Λ b m = 0 := by
      by_cases hm : m ∈ Finset.Icc 2 b
      · have hle : (b.choose m : ℝ) * mergerRate Λ b m ≤ totalMergerRate Λ b :=
          Finset.single_le_sum (f := fun k => (b.choose k : ℝ) * mergerRate Λ b k)
            (fun k _ => mul_nonneg (Nat.cast_nonneg _) (mergerRate_nonneg Λ b k)) hm
        exact le_antisymm (h0 ▸ hle) (mul_nonneg (Nat.cast_nonneg _) (mergerRate_nonneg Λ b m))
      · have : mergerRate Λ b m = 0 := by
          simp only [mergerRate]
          exact ite_eq_right fun h => hm (Finset.mem_Icc.2 h)
        rw [this, mul_zero]
    rw [hterm, ← h0]
    simp
  · rw [← ENNReal.ofReal_mul (div_nonneg hpos.le hν.le)]
    congr 1
    field_simp

/- `likelihood` factors into `pointProcessLikelihood` and `blockSizeProb`. -/
lemma likelihood_eq_mul (hNe_pos : ∀ u, 0 < u → 0 < Ne u) {K : ℕ} (m : Fin K → ℕ)
    (t : Fin K → ℝ) :
    likelihood s c Λ Ne m t =
      pointProcessLikelihood s c Λ Ne m t * ENNReal.ofReal (blockSizeProb s c Λ m t) := by
  unfold likelihood pointProcessLikelihood blockSizeProb
  by_cases hc : (∀ k, 0 < t k) ∧ StrictMono t
  · rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mergerRate_nonneg Λ _ _)) (totalMergerRate_nonneg Λ _)), mul_assoc (_ * _),
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun k _ =>
      ofReal_choose_mul_mergerRate_div (hNe_pos _ (hc.1 k))
  · simp [hc]

/- `labelledLikelihood` is `likelihood` times a factor free of `Λ` and `Ne`. -/
lemma labelledLikelihood_eq_mul {K : ℕ} (S : Fin K → Finset (Fin (∑ ℓ, c ℓ)))
    (t : Fin K → ℝ) :
    labelledLikelihood s c Λ Ne S t = likelihood s c Λ Ne (fun k => (S k).card) t *
      ∏ k, if S k ⊆ positions (∑ ℓ, c ℓ) (lineageCount s c (fun k => (S k).card) t (t k)) then
        ENNReal.ofReal
          (((lineageCount s c (fun k => (S k).card) t (t k)).choose (S k).card : ℝ)⁻¹)
      else 0 := by
  unfold labelledLikelihood likelihood
  rw [mul_assoc (_ * _), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hsub
  · have hA : lineageCount s c (fun k => (S k).card) t (t k) ≤ ∑ ℓ, c ℓ :=
      (Nat.sub_le _ _).trans (sampledBefore_le s c _)
    have hcard : (S k).card ≤ lineageCount s c (fun k => (S k).card) t (t k) :=
      (Finset.card_le_card hsub).trans (card_positions hA).le
    have hC : (0 : ℝ) < (lineageCount s c (fun k => (S k).card) t (t k)).choose (S k).card :=
      Nat.cast_pos.2 (Nat.choose_pos hcard)
    rw [← ENNReal.ofReal_mul' (inv_nonneg.2 hC.le)]
    congr 1
    field_simp
  · simp

/- The block-size probabilities of an event add up to one. -/
lemma sum_choose_mul_mergerRate_div {b : ℕ} (hb : totalMergerRate Λ b ≠ 0) :
    ∑ k ∈ Finset.Icc 2 b, (b.choose k : ℝ) * mergerRate Λ b k / totalMergerRate Λ b = 1 := by
  rw [← Finset.sum_div]
  exact div_self hb

/- The block-size probability of the Beta-coalescent, in closed form. -/
lemma blockSizeProb_betaLambda {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    [IsFiniteMeasure (betaLambda α)] {K : ℕ} (m : Fin K → ℕ) (t : Fin K → ℝ)
    (hm : ∀ k, 2 ≤ m k) :
    blockSizeProb s c (betaLambda α) m t = ∏ k,
      ((lineageCount s c m t (t k)).choose (m k) : ℝ) *
        beta ((m k : ℝ) - α) ((lineageCount s c m t (t k) : ℝ) - m k + α) /
      ∑ i ∈ Finset.Icc 2 (lineageCount s c m t (t k)),
        ((lineageCount s c m t (t k)).choose i : ℝ) *
          beta ((i : ℝ) - α) ((lineageCount s c m t (t k) : ℝ) - i + α) := by
  unfold blockSizeProb
  refine Finset.prod_congr rfl fun k _ => ?_
  set A := lineageCount s c m t (t k)
  have hB0 : 0 < beta (2 - α) α := beta_pos (by linarith) h0
  have htot : totalMergerRate (betaLambda α) A =
      (∑ i ∈ Finset.Icc 2 A, (A.choose i : ℝ) * beta ((i : ℝ) - α) ((A : ℝ) - i + α)) /
        beta (2 - α) α := by
    rw [totalMergerRate, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mergerRate_betaLambda h0 h2 (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2, mul_div_assoc]
  by_cases hmA : m k ≤ A
  · have hsum : 0 < ∑ i ∈ Finset.Icc 2 A, (A.choose i : ℝ) * beta ((i : ℝ) - α) ((A : ℝ) - i + α) :=
      Finset.sum_pos (fun i hi => by
        obtain ⟨hi2, hiA⟩ := Finset.mem_Icc.1 hi
        have hi2' : (2 : ℝ) ≤ i := by exact_mod_cast hi2
        have hiA' : (i : ℝ) ≤ A := by exact_mod_cast hiA
        exact mul_pos (Nat.cast_pos.2 (Nat.choose_pos hiA)) (beta_pos (by linarith) (by linarith)))
        ⟨m k, Finset.mem_Icc.2 ⟨hm k, hmA⟩⟩
    rw [mergerRate_betaLambda h0 h2 (hm k) hmA, htot]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hmA)]
    simp

end Factorisations

/-! ### The probabilities of the events -/

section Probabilities

variable {L : ℕ} {s : Fin L → ℝ} {c : Fin L → ℕ} {Λ : Measure I} [IsFiniteMeasure Λ]
  {Ne : ℝ → ℝ}

/- The probability of a labelled genealogy. -/
lemma measure_labelledEventSet (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (hNe_meas : Measurable Ne)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) (K : ℕ)
    (S : Fin K → Finset (Fin (∑ ℓ, c ℓ))) {B : Set (Fin K → ℝ)} (hB : MeasurableSet B) :
    HazardProcess.inputMeasure (labelledEventSet s c Λ Ne K S B) =
      ∫⁻ t in B, labelledLikelihood s c Λ Ne S t := by
  have h := HazardProcess.measure_eventSet (next := labelledNext)
    (labelledRate_nonneg (Λ := Λ) hs hNe_pos)
    (fun r S => measurable_labelledRate hNe_meas r S)
    (locallyIntegrable_totalRate_labelledRate hs hNe_int) K 0 le_rfl S hB
  rw [ENNReal.ofReal_zero] at h
  rw [labelledEventSet, h]
  simp_rw [density_labelledRate hs hNe_pos hNe_int]

/- The probability of the event times of the point process with prescribed block sizes. -/
lemma measure_forcedEventSet (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (hNe_meas : Measurable Ne)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) (K : ℕ)
    (m : Fin K → ℕ) {B : Set (Fin K → ℝ)} (hB : MeasurableSet B) :
    HazardProcess.inputMeasure (forcedEventSet s c Λ Ne K m B) =
      ∫⁻ t in B, pointProcessLikelihood s c Λ Ne m t := by
  have h := HazardProcess.measure_eventSet (next := forcedNext)
    (forcedRate_nonneg (c := c) (Λ := Λ) hs hNe_pos)
    (fun p y => measurable_forcedRate hNe_meas p y)
    (locallyIntegrable_totalRate_forcedRate hs hNe_int) K (List.ofFn m, 0) le_rfl
    (fun _ => ()) hB
  rw [ENNReal.ofReal_zero] at h
  rw [forcedEventSet, h]
  simp_rw [density_forcedRate hs hNe_pos hNe_int]

/- The probability of the block sizes and times. -/
lemma measure_sizeEventSet (hs : ∀ ℓ, 0 ≤ s ℓ) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (hNe_meas : Measurable Ne)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) (K : ℕ)
    (m : Fin K → ℕ) {B : Set (Fin K → ℝ)} (hB : MeasurableSet B) :
    HazardProcess.inputMeasure (sizeEventSet s c Λ Ne K m B) =
      ∫⁻ t in B, likelihood s c Λ Ne m t := by
  classical
  set T := fun k : Fin K =>
    Finset.univ.filter fun S : Finset (Fin (∑ ℓ, c ℓ)) => S.card = m k
  have hU : sizeEventSet s c Λ Ne K m B =
      ⋃ S ∈ Fintype.piFinset T, labelledEventSet s c Λ Ne K S B := by
    ext ω
    simp only [sizeEventSet, labelledEventSet, HazardProcess.eventSet, mem_ofPred_eq,
      mem_iUnion, Fintype.mem_piFinset, T, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i => (HazardProcess.event (labelledRate s c Λ Ne) labelledNext i 0 0 ω).2,
        fun i => (h1 i).2, fun i => ⟨(h1 i).1, rfl⟩, h2, h3⟩
    · rintro ⟨S, hS, h1, h2, h3⟩
      exact ⟨fun i => ⟨(h1 i).1, (h1 i).2 ▸ hS i⟩, h2, h3⟩
  have hdisj : (Fintype.piFinset T : Set (Fin K → Finset (Fin (∑ ℓ, c ℓ)))).PairwiseDisjoint
      fun S => labelledEventSet s c Λ Ne K S B := by
    intro S _ S' _ hne
    refine Set.disjoint_left.2 fun ω hω hω' => hne (funext fun i => ?_)
    exact (hω.1 i).2.symm.trans (hω'.1 i).2
  have hmeasS : ∀ S : Fin K → Finset (Fin (∑ ℓ, c ℓ)),
      Measurable fun t => labelledLikelihood s c Λ Ne S t := by
    intro S
    have := (HazardProcess.measurable_density (next := labelledNext)
      (fun r S => measurable_labelledRate (s := s) (c := c) (Λ := Λ) hNe_meas r S)
      (locallyIntegrable_totalRate_labelledRate hs hNe_int) K 0 S).comp
      ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
    convert this using 1
    funext t
    exact (density_labelledRate hs hNe_pos hNe_int K S t).symm
  rw [hU, measure_biUnion_finset hdisj fun S _ => HazardProcess.measurableSet_eventSet
    (labelledRate_nonneg (Λ := Λ) hs hNe_pos) (fun r S => measurable_labelledRate hNe_meas r S)
    (locallyIntegrable_totalRate_labelledRate hs hNe_int) 0 0 K S hB]
  simp_rw [measure_labelledEventSet hs hNe_pos hNe_meas hNe_int K _ hB]
  rw [← lintegral_finsetSum _ fun S _ => hmeasS S]
  exact lintegral_congr fun t => sum_labelledLikelihood m t

end Probabilities

/-! ### The likelihood -/

/-- **The heterochronous Λ-coalescent likelihood with variable effective population size**
(Zhang–Palacios 2025, §2, Eqs. (2.1)–(2.4), and §3, Eq. (3.1)).

Let `Λ` be a finite measure on `[0, 1]`, with Pitman's merger rates `λ_{b,k}` and total rates
`λ_b = ∑_{k=2}^b C(b, k) λ_{b,k}`. Samples are collected at the times `s ℓ ≥ 0` (`c ℓ` of them
at `s ℓ`), and the effective population size `Ne` is measurable and positive on `(0, ∞)`, with
`1 / Ne` integrable on every `[0, t]`. The heterochronous Λ-coalescent with effective population
size `Ne` is the process that `HazardProcess` builds from the rates `labelledRate`: backwards in
time from `0`, while `b` lineages are extant at time `u` (the samples collected before `u`,
less the lineages removed by mergers), each set of `k` of them merges into one at rate
`λ_{b,k} / Ne(u)`, one merger at a time. `A(u)` is the number of extant lineages
(`lineageCount`). Under its law `HazardProcess.inputMeasure`, for every number `K` of events
and every measurable set `B` of event times:

1. the probability of exactly `K` coalescent events, the `k`-th merging the set `S k` of the
   extant lineages (by their positions `0, …, A - 1`), at times in `B`, is
   `∫_B labelledLikelihood S t dt`;
2. **the density of the block sizes and times** (Eq. (2.3)): the probability of exactly `K`
   events, the `k`-th merging `m k` lineages, at times in `B`, is `∫_B likelihood m t dt`, where
   `likelihood m t = 1{0 < t₀ < ⋯ < t_{K-1}} exp (-∫_0^∞ λ_{A(u)} / Ne(u) du)
   ∏_k C(A(t_k), m_k) λ_{A(t_k),m_k} / Ne(t_k)`;
3. **the factorisation** (Eq. (2.4)):
   `likelihood m t = pointProcessLikelihood m t * blockSizeProb m t`, where
   `blockSizeProb m t = ∏_k C(A(t_k), m_k) λ_{A(t_k),m_k} / λ_{A(t_k)}` does not involve `Ne`;
4. `pointProcessLikelihood m` is the density of the event times of the point process of
   coalescent events with total rate `λ_{A(t)} / Ne(t)` whose `k`-th event merges `m k`
   lineages (`forcedEventSet`);
5. the block-size probabilities `C(b, k) λ_{b,k} / λ_b` of Eq. (2.1), one of which
   `blockSizeProb` takes for each event, add up to `1` over `2 ≤ k ≤ b` when `λ_b ≠ 0`;
6. **sufficiency**: `labelledLikelihood S t` is `likelihood` at the block sizes `|S k|` times
   `∏_k 1 / C(A(t_k), |S k|)` (`0` if some `S k` is not a set of extant lineages), a factor that
   involves neither `Λ` nor `Ne`. This is the Fisher–Neyman factorisation by which the block sizes
   and times are sufficient for `(Ne, Λ)`;
7. **the Beta-coalescent** (Eq. (3.1)): for `Λ = Beta(2 - α, α)`, `0 < α < 2`, and block sizes
   `m k ≥ 2`, `blockSizeProb m t = ∏_k C(A_k, m_k) B(m_k - α, A_k - m_k + α) /
   ∑_{i=2}^{A_k} C(A_k, i) B(i - α, A_k - i + α)`, where `A_k = A(t_k)` and `B` is the Beta
   function: the pseudo-likelihood of `α`, which depends on the genealogy only through the
   block sizes and the numbers `A(t_k)` of lineages at the events. -/
theorem heterochronous_lambda_likelihood {L : ℕ} (s : Fin L → ℝ) (c : Fin L → ℕ)
    (hs : ∀ ℓ, 0 ≤ s ℓ) (Λ : Measure I) [IsFiniteMeasure Λ] (Ne : ℝ → ℝ)
    (hNe_meas : Measurable Ne) (hNe_pos : ∀ u, 0 < u → 0 < Ne u)
    (hNe_int : ∀ t, 0 < t → IntervalIntegrable (fun u => (Ne u)⁻¹) volume 0 t) :
    (∀ (K : ℕ) (S : Fin K → Finset (Fin (∑ ℓ, c ℓ))) (B : Set (Fin K → ℝ)),
      MeasurableSet B → HazardProcess.inputMeasure (labelledEventSet s c Λ Ne K S B) =
        ∫⁻ t in B, labelledLikelihood s c Λ Ne S t) ∧
    (∀ (K : ℕ) (m : Fin K → ℕ) (B : Set (Fin K → ℝ)),
      MeasurableSet B → HazardProcess.inputMeasure (sizeEventSet s c Λ Ne K m B) =
        ∫⁻ t in B, likelihood s c Λ Ne m t) ∧
    (∀ (K : ℕ) (m : Fin K → ℕ) (t : Fin K → ℝ),
      likelihood s c Λ Ne m t =
        pointProcessLikelihood s c Λ Ne m t * ENNReal.ofReal (blockSizeProb s c Λ m t)) ∧
    (∀ (K : ℕ) (m : Fin K → ℕ) (B : Set (Fin K → ℝ)),
      MeasurableSet B → HazardProcess.inputMeasure (forcedEventSet s c Λ Ne K m B) =
        ∫⁻ t in B, pointProcessLikelihood s c Λ Ne m t) ∧
    (∀ b : ℕ, totalMergerRate Λ b ≠ 0 →
      ∑ k ∈ Finset.Icc 2 b, (b.choose k : ℝ) * mergerRate Λ b k / totalMergerRate Λ b = 1) ∧
    (∀ (K : ℕ) (S : Fin K → Finset (Fin (∑ ℓ, c ℓ))) (t : Fin K → ℝ),
      labelledLikelihood s c Λ Ne S t = likelihood s c Λ Ne (fun k => (S k).card) t *
        ∏ k, if S k ⊆ positions (∑ ℓ, c ℓ)
            (lineageCount s c (fun k => (S k).card) t (t k)) then
          ENNReal.ofReal
            (((lineageCount s c (fun k => (S k).card) t (t k)).choose (S k).card : ℝ)⁻¹)
        else 0) ∧
    (∀ (α : ℝ), 0 < α → α < 2 → ∀ [IsFiniteMeasure (betaLambda α)] (K : ℕ) (m : Fin K → ℕ)
      (t : Fin K → ℝ), (∀ k, 2 ≤ m k) →
        blockSizeProb s c (betaLambda α) m t = ∏ k,
          ((lineageCount s c m t (t k)).choose (m k) : ℝ) *
            beta ((m k : ℝ) - α) ((lineageCount s c m t (t k) : ℝ) - m k + α) /
          ∑ i ∈ Finset.Icc 2 (lineageCount s c m t (t k)),
            ((lineageCount s c m t (t k)).choose i : ℝ) *
              beta ((i : ℝ) - α) ((lineageCount s c m t (t k) : ℝ) - i + α)) :=
  ⟨fun K S _ hB => measure_labelledEventSet hs hNe_pos hNe_meas hNe_int K S hB,
    fun K m _ hB => measure_sizeEventSet hs hNe_pos hNe_meas hNe_int K m hB,
    fun _ m t => likelihood_eq_mul hNe_pos m t,
    fun K m _ hB => measure_forcedEventSet hs hNe_pos hNe_meas hNe_int K m hB,
    fun _ hb => sum_choose_mul_mergerRate_div hb,
    fun _ S t => labelledLikelihood_eq_mul S t,
    fun _ h0 h2 _ _ m t hm => blockSizeProb_betaLambda h0 h2 m t hm⟩

end Domains.Biology.PopulationGenetics.Coalescent.HeterochronousLambda
