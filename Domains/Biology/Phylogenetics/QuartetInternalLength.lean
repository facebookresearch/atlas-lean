/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Sqrt

import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Matching-minus-discordant quartet internal length

`WantedExt.Biology.QuartetInternalLengthWanted.internalDifference_eq` concerns the caterpillar
species tree `(((0, 1), 2), 3)` under the multispecies coalescent, with coalescent-unit lengths
`T₁, T₂ ≥ 0` of the populations above `{0, 1}` and above `{0, 1, 2}` and substitution rates
`μ₁, μ₂, μ₃ ≥ 0` in those populations and the root. It proves that:

* for every event on gene-tree clusters, its probability under `quartetExpectation` is
  `geneTreeProb (caterpillar T₂ T₁)` of it;
* the conditional mean internal length on each discordant split equals the one on the two
  discordant splits pooled;
* `internalDifference T₁ T₂ μ₁ μ₂ μ₃`, the matching-minus-discordant difference of conditional
  mean internal lengths, is `N / (2 (3 - 2 e^{-T₁}))` with
  `N = 3 (e^{-T₂} - e^{-3T₂}) (1 - e^{-T₁}) (μ₂ - μ₃) + 6 μ₁ (e^{-T₁} - 1 + T₁)`;
* it tends to `3 μ₁ (T₁ + e^{-T₁} - 1) / (3 - 2 e^{-T₁})` as `T₂` tends to infinity, as `T₂`
  tends to `0` through nonnegative values and as `μ₂` tends to `μ₃` through nonnegative values,
  and it takes that value at `T₂ = 0` and at `μ₂ = μ₃`;
* with the three rates equal to `μ₁`, the discordant conditional mean is `μ₁`, and for `μ₁ > 0`
  the ratio of the difference to it is `3 (T₁ + e^{-T₁} - 1) / (3 - 2 e^{-T₁})`;
* for `T ≥ 0`, `δ = 3 (T + 1 / (1 + T) - 1) / (3 - 2 / (1 + T))` exactly when
  `δ (1 + 3 T) = 3 T²`; for `δ ≥ 0`, `estimatedCU δ` is nonnegative, positive exactly when
  `δ > 0`, and is the unique nonnegative solution `T` of `δ (1 + 3 T) = 3 T²`;
* for a positive observed discordant mean and a positive fallback `ε`, `estimatedSU` is `ε` when
  the observed ratio `δ` is negative, and the observed discordant mean times `estimatedCU δ` when
  `δ ≥ 0`.

## Proof

Each population is a ranked history paired with independent exponential holding times. For an
integrand affine in the internal length, its expectation over one population splits over the
number of mergers, and the integrals over the history and over the holding times separate. The
truncated holding-time integrals are computed against the exponential laws of rates one and
three, and the random-joining averages are rational numbers evaluated by `decide`. The merger
counts follow Tavaré's law, which gives the topology probabilities; the closed form, its limits
and the estimator identities are then algebra.

## References

* Y. Tabatabaee, C. Zhang, T. Warnow and S. Mirarab, *Phylogenomic branch length estimation
  using quartets*, Bioinformatics 39 (Supplement 1) (2023), i185–i193, Sections 2.1–2.3,
  Theorem 1 and Equations (1), (5)–(7).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace WantedExt.Biology.QuartetInternalLengthWanted

noncomputable section

/-- Sample space of one population started with `m` lineages: a ranked history of the `m`
lineages (the order in which pairs of lineages join), paired with holding times, one real
number for each `k = 2, …, m` (the time spent with `k` lineages). -/
abbrev PopulationSample (m : ℕ) := RankedHistory m × (Icc 2 m → ℝ)

def populationMeasure (m : ℕ) : Measure (PopulationSample m) :=
  (randomJoining m).prod (piMeasure m)

/-- Coalescent-unit time elapsed after the first `q` mergers in a population started with `m`
lineages: the sum, over `i < q`, of the holding time with `m - i` lineages clipped at `0`. -/
def elapsed {m : ℕ} (ω : PopulationSample m) (q : ℕ) : ℝ :=
  ∑ i ∈ range q, max 0 ((KingmanTimes.ofPi m).T (m - i) ω.2)

/-- Number of mergers among the `m` lineages of one population. For a population of finite
coalescent-unit length `t`, it counts the `i < m - 1` whose elapsed time after `i + 1`
mergers is at most `t`; for the root population, which runs until one lineage is left, it
is `m - 1`. -/
def mergerCount {m : ℕ} (t : Option ℝ) (ω : PopulationSample m) : ℕ :=
  match t with
  | none => m - 1
  | some t => #{i ∈ range (m - 1) | elapsed ω (i + 1) ≤ t}

/-- Duration of stretch `i` of one population started with `m` lineages, the period after its
`i`-th merger while `m - i` lineages remain. For a population of finite coalescent-unit
length `t`, the stretch is cut at `t`: for `i < m - 1` it is the part of that period
before `t`, and for `i ≥ m - 1` it is the time from the `i`-th merger to `t`, or `0` if
that is negative. For the root population it is the holding time with `m - i` lineages,
clipped at `0`, for `i < m - 1`, and `0` otherwise. -/
def stretchDuration {m : ℕ} (t : Option ℝ) (ω : PopulationSample m) (i : ℕ) : ℝ :=
  match t with
  | none => if i < m - 1 then max 0 ((KingmanTimes.ofPi m).T (m - i) ω.2) else 0
  | some t =>
      if i < m - 1 then max 0 (min t (elapsed ω (i + 1)) - elapsed ω i)
      else max 0 (t - elapsed ω i)

/-- The surviving lineages, all clusters seen, and accumulated SU internal-edge length. -/
structure PopulationState where
  lineages : List (Finset (Fin 4))
  clusters : Finset (Finset (Fin 4))
  internalLength : ℝ

/-- Runs one population from the state `s` with substitution rate `μ`, for coalescent-unit
length `t` (until one lineage is left for the root population): the lineages of `s` merge
in the sampled random-joining order, for each merger that happens within the population;
the clades formed are added to the clusters; and the internal length grows by `μ` times
the time spent by each lineage that carries exactly two of the four taxa. Each two-taxon
lineage contributes an internal edge; suppressing a balanced root adds the lengths of both
such lineages. -/
def runPopulation (t : Option ℝ) (μ : ℝ) (s : PopulationState)
    (ω : PopulationSample s.lineages.length) : PopulationState where
  lineages := mergeAlong s.lineages ω.1 (mergerCount t ω)
  clusters := s.clusters ∪ cladesAlong s.lineages ω.1 (mergerCount t ω)
  internalLength := s.internalLength + μ *
    ∑ i ∈ range s.lineages.length,
      ((mergeAlong s.lineages ω.1 i).filter (fun B => B.card = 2)).length *
        stretchDuration t ω i

/-- A single lineage enters an ancestral population without adding internal-edge length. -/
def addTaxon (a : Fin 4) (s : PopulationState) : PopulationState :=
  { s with lineages := s.lineages ++ [{a}], clusters := insert {a} s.clusters }

/-- MSC expectation on `(((0,1),2),3)`, with independent clocks in each population.
Only the root population has no finite stopping boundary. -/
def quartetExpectation (T₁ T₂ μ₁ μ₂ μ₃ : ℝ) (f : PopulationState → ℝ) : ℝ :=
  let initial : PopulationState := ⟨[{0}, {1}], {{0}, {1}}, 0⟩
  ∫ ω₁, let s₁ := addTaxon 2 (runPopulation (some T₁) μ₁ initial ω₁)
    ∫ ω₂, let s₂ := addTaxon 3 (runPopulation (some T₂) μ₂ s₁ ω₂)
      ∫ ω₃, f (runPopulation none μ₃ s₂ ω₃)
        ∂populationMeasure s₂.lineages.length
      ∂populationMeasure s₁.lineages.length
    ∂populationMeasure initial.lineages.length

def topologyProbability (T₁ T₂ : ℝ) (E : Finset (Finset (Fin 4)) → Prop) : ℝ := by
  classical
  exact quartetExpectation T₁ T₂ 0 0 0 (fun s => if E s.clusters then 1 else 0)

/-- Mean SU internal length of the quartet gene tree, conditional on the event `E` about its
clusters, under `quartetExpectation` with lengths `T₁, T₂` and rates `μ₁, μ₂, μ₃`: the
expectation of the internal length on `E`, divided by the probability of `E` (so `0` when
that probability is `0`). -/
def conditionalInternalMean (T₁ T₂ μ₁ μ₂ μ₃ : ℝ)
    (E : Finset (Finset (Fin 4)) → Prop) : ℝ := by
  classical
  exact quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
    (fun s => if E s.clusters then s.internalLength else 0) / topologyProbability T₁ T₂ E

def discordant (G : Finset (Finset (Fin 4))) : Prop :=
  DisplaysSplit 0 2 G ∨ DisplaysSplit 0 3 G

def internalDifference (T₁ T₂ μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 1) -
    conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant

/-- Coalescent-unit length estimate `δ / 2 + √(3δ(3δ + 4)) / 6` of the focal internal branch,
from the ratio `δ` of the observed matching-minus-discordant internal-length difference to
the observed mean discordant internal length (Tabatabaee, Zhang, Warnow and Mirarab 2023,
Equation (7), used there for `δ ≥ 0`). -/
def estimatedCU (δ : ℝ) : ℝ := δ / 2 + Real.sqrt (3 * δ * (3 * δ + 4)) / 6

/-- SU length estimate of the focal internal branch from the observed
matching-minus-discordant internal-length difference `observedDifference` and the observed
mean discordant internal length `observedDiscordant`: with `δ = observedDifference /
observedDiscordant`, it is `observedDiscordant * estimatedCU δ` when `δ ≥ 0` and the given
fallback value `ε` when `δ < 0`. -/
def estimatedSU (observedDifference observedDiscordant ε : ℝ) : ℝ :=
  let δ := observedDifference / observedDiscordant
  if δ < 0 then ε else observedDiscordant * estimatedCU δ

end

end WantedExt.Biology.QuartetInternalLengthWanted

end

public section

open MeasureTheory Filter Topology Finset ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace WantedExt.Biology.QuartetInternalLengthWanted

noncomputable section

/-! ### Holding-time functionals -/

section Times

variable {m : ℕ}

/- The elapsed time, merger count and stretch durations of a population, as functions of its
holding times alone. -/
private def elapsedT (τ : Icc 2 m → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ range q, max 0 ((KingmanTimes.ofPi m).T (m - i) τ)

private def mergerCountT (t : ℝ) (τ : Icc 2 m → ℝ) : ℕ :=
  #{i ∈ range (m - 1) | elapsedT τ (i + 1) ≤ t}

private def stretchT (t : ℝ) (τ : Icc 2 m → ℝ) (i : ℕ) : ℝ :=
  if i < m - 1 then max 0 (min t (elapsedT τ (i + 1)) - elapsedT τ i)
  else max 0 (t - elapsedT τ i)

private def rootStretchT (τ : Icc 2 m → ℝ) (i : ℕ) : ℝ :=
  if i < m - 1 then max 0 ((KingmanTimes.ofPi m).T (m - i) τ) else 0

private theorem mergerCount_some (t : ℝ) (ω : PopulationSample m) :
    mergerCount (some t) ω = mergerCountT t ω.2 := rfl

private theorem stretchDuration_some (t : ℝ) (ω : PopulationSample m) (i : ℕ) :
    stretchDuration (some t) ω i = stretchT t ω.2 i := rfl

private theorem stretchDuration_none (ω : PopulationSample m) (i : ℕ) :
    stretchDuration none ω i = rootStretchT ω.2 i := rfl

private theorem measurable_T (k : ℕ) : Measurable ((KingmanTimes.ofPi m).T k) := by
  simp only [KingmanTimes.ofPi]
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem measurable_elapsedT (q : ℕ) : Measurable fun τ : Icc 2 m → ℝ => elapsedT τ q :=
  Finset.measurable_sum _ fun _ _ => measurable_const.max (measurable_T _)

private theorem measurable_mergerCountT (t : ℝ) :
    Measurable fun τ : Icc 2 m → ℝ => mergerCountT t τ := by
  have h : (fun τ : Icc 2 m → ℝ => mergerCountT t τ) =
      fun τ => ∑ i ∈ range (m - 1), if elapsedT τ (i + 1) ≤ t then 1 else 0 := by
    funext τ
    simp only [mergerCountT, Finset.card_filter]
  rw [h]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_elapsedT _) measurable_const)
    measurable_const measurable_const

private theorem measurable_stretchT (t : ℝ) (i : ℕ) :
    Measurable fun τ : Icc 2 m → ℝ => stretchT t τ i := by
  unfold stretchT
  split_ifs
  · exact measurable_const.max
      ((measurable_const.min (measurable_elapsedT _)).sub (measurable_elapsedT _))
  · exact measurable_const.max (measurable_const.sub (measurable_elapsedT _))

private theorem measurable_rootStretchT (i : ℕ) :
    Measurable fun τ : Icc 2 m → ℝ => rootStretchT τ i := by
  unfold rootStretchT
  split_ifs
  · exact measurable_const.max (measurable_T _)
  · exact measurable_const

private theorem stretchT_nonneg (t : ℝ) (τ : Icc 2 m → ℝ) (i : ℕ) : 0 ≤ stretchT t τ i := by
  unfold stretchT
  split_ifs <;> exact le_max_left _ _

private theorem elapsedT_nonneg (τ : Icc 2 m → ℝ) (q : ℕ) : 0 ≤ elapsedT τ q :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

private theorem stretchT_le (t : ℝ) (τ : Icc 2 m → ℝ) (i : ℕ) : stretchT t τ i ≤ max 0 t := by
  have he := elapsedT_nonneg τ i
  unfold stretchT
  split_ifs
  · exact max_le (le_max_left _ _) (le_trans (by linarith [min_le_left t (elapsedT τ (i + 1))])
      (le_max_right _ _))
  · exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

end Times

/-! ### Two lineages -/

section Two

private theorem elapsedT_two_one (τ : Icc 2 2 → ℝ) :
    elapsedT τ 1 = max 0 ((KingmanTimes.ofPi 2).T 2 τ) := by
  simp [elapsedT]

private theorem mergerCountT_two (t : ℝ) (τ : Icc 2 2 → ℝ) :
    mergerCountT t τ = if max 0 ((KingmanTimes.ofPi 2).T 2 τ) ≤ t then 1 else 0 := by
  unfold mergerCountT
  rw [← elapsedT_two_one, show (2 : ℕ) - 1 = 1 from rfl, Finset.range_one,
    Finset.filter_singleton]
  split_ifs <;> simp_all

private theorem stretchT_two_zero (t : ℝ) (τ : Icc 2 2 → ℝ) :
    stretchT t τ 0 = max 0 (min t (max 0 ((KingmanTimes.ofPi 2).T 2 τ))) := by
  simp [stretchT, elapsedT]

private theorem stretchT_two_one (t : ℝ) (τ : Icc 2 2 → ℝ) :
    stretchT t τ 1 = max 0 (t - max 0 ((KingmanTimes.ofPi 2).T 2 τ)) := by
  simp [stretchT, elapsedT]

/-- With two lineages, the merger count and the stretch durations are functions of the holding
time `T 2`, of law `Exp(1)`. -/
private theorem integral_piMeasure_two {t : ℝ} (Φ : ℕ → ℝ → ℝ → ℝ)
    (hΦ : Measurable fun x : ℝ => Φ (if max 0 x ≤ t then 1 else 0)
      (max 0 (min t (max 0 x))) (max 0 (t - max 0 x))) :
    ∫ τ, Φ (mergerCountT t τ) (stretchT t τ 0) (stretchT t τ 1) ∂piMeasure 2 =
      ∫ x, Φ (if max 0 x ≤ t then 1 else 0) (max 0 (min t (max 0 x))) (max 0 (t - max 0 x))
        ∂expMeasure 1 := by
  have hlaw := (KingmanTimes.ofPi 2).hasLaw 2 (by simp)
  have hc : (((2 : ℕ).choose 2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hc] at hlaw
  simp_rw [mergerCountT_two, stretchT_two_zero, stretchT_two_one]
  exact hlaw.integral_comp (f := fun x : ℝ => Φ (if max 0 x ≤ t then 1 else 0)
    (max 0 (min t (max 0 x))) (max 0 (t - max 0 x))) hΦ.aestronglyMeasurable

/-- `∫₀ᵗ (t - x) e^{-x} dx = t - 1 + e^{-t}`. -/
private theorem integral_sub_mul_exp_neg (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.exp (-x) * (t - x) = t - 1 + Real.exp (-t) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x => (x - t + 1) * Real.exp (-x)) (Real.exp (-x) * (t - x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x - t + 1) 1 x :=
      ((hasDerivAt_id x).sub_const t).add_const 1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert h1.mul h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, zero_add, neg_zero, Real.exp_zero, mul_one]
  ring

/-- `∫₀ᵗ x e^{-x} dx = 1 - e^{-t} - t e^{-t}`. -/
private theorem integral_mul_exp_neg (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.exp (-x) * x = 1 - Real.exp (-t) - t * Real.exp (-t) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -(x + 1) * Real.exp (-x)) (Real.exp (-x) * x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert h1.mul h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [zero_add, neg_zero, Real.exp_zero, mul_one]
  ring

/-- `∫₀ᵗ e^{-x} dx = 1 - e^{-t}`. -/
private theorem integral_exp_neg' (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.exp (-x) * 1 = 1 - Real.exp (-t) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x) * 1) x := by
    intro x _
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert h2.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [neg_zero, Real.exp_zero]
  ring

/-- Integrals against `Exp(1)` of functions vanishing beyond `t ≥ 0` are integrals over
`(0, t]`. -/
private theorem integral_expMeasure_one_of_le {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hF : ∀ x, 0 < x → t < x → F x = 0) :
    ∫ x, F x ∂expMeasure 1 = ∫ x in (0 : ℝ)..t, Real.exp (-x) * F x := by
  rw [integral_expMeasure_eq_setIntegral one_pos]
  have hind : ∀ x ∈ Set.Ioi (0 : ℝ), 1 * Real.exp (-(1 * x)) * F x =
      (Set.Ioc 0 t).indicator (fun x => Real.exp (-x) * F x) x := by
    intro x hx
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 t from ⟨hx, hxt⟩)]
      ring_nf
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc 0 t from fun h => hxt h.2),
        hF x hx (not_le.mp hxt), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le ht]

/-- Integrals against `Exp(1)` of functions vanishing on `(0, t]`, `t ≥ 0`, are integrals over
`(t, ∞)`. -/
private theorem integral_expMeasure_one_of_ge {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hF : ∀ x, 0 < x → x ≤ t → F x = 0) :
    ∫ x, F x ∂expMeasure 1 = ∫ x in Set.Ioi t, Real.exp (-x) * F x := by
  rw [integral_expMeasure_eq_setIntegral one_pos]
  have hind : ∀ x ∈ Set.Ioi (0 : ℝ), 1 * Real.exp (-(1 * x)) * F x =
      (Set.Ioi t).indicator (fun x => Real.exp (-x) * F x) x := by
    intro x hx
    by_cases hxt : t < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi t from hxt)]
      ring_nf
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi t from hxt), hF x hx (not_lt.mp hxt),
        mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ht)]

private theorem meas_two {t : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun x : ℝ => if max 0 x ≤ t then g x else 0 :=
  Measurable.ite (measurableSet_le (measurable_const.max measurable_id) measurable_const) hg
    measurable_const

private theorem meas_two' {t : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun x : ℝ => if max 0 x ≤ t then 0 else g x :=
  Measurable.ite (measurableSet_le (measurable_const.max measurable_id) measurable_const)
    measurable_const hg

/-- Two lineages, no merger before `t ≥ 0`: probability `e^{-t}`. -/
private theorem prob_two_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 0 then (1 : ℝ) else 0) ∂piMeasure 2 = Real.exp (-t) := by
  have h := integral_piMeasure_two (t := t) (fun q _ _ => if q = 0 then (1 : ℝ) else 0)
    (by
      have : (fun x : ℝ => if (if max 0 x ≤ t then 1 else 0) = 0 then (1 : ℝ) else 0) =
          fun x => if max 0 x ≤ t then 0 else 1 := by
        funext x; split_ifs <;> simp_all
      rw [this]; exact meas_two' measurable_const)
  rw [h, integral_expMeasure_one_of_ge ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_left hxt]; simp)]
  have : ∫ x in Set.Ioi t, Real.exp (-x) *
      (if (if max 0 x ≤ t then 1 else 0) = 0 then (1 : ℝ) else 0) =
      ∫ x in Set.Ioi t, Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := lt_of_le_of_lt ht hx
    simp only [max_eq_right hx0.le, ite_eq_right (not_le.mpr (show t < x from hx))]
    simp
  rw [this, integral_exp_neg_Ioi]

/-- Two lineages, one merger before `t ≥ 0`: probability `1 - e^{-t}`. -/
private theorem prob_two_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 1 then (1 : ℝ) else 0) ∂piMeasure 2 = 1 - Real.exp (-t) := by
  have h := integral_piMeasure_two (t := t) (fun q _ _ => if q = 1 then (1 : ℝ) else 0)
    (by
      have : (fun x : ℝ => if (if max 0 x ≤ t then 1 else 0) = 1 then (1 : ℝ) else 0) =
          fun x => if max 0 x ≤ t then 1 else 0 := by
        funext x; split_ifs <;> simp_all
      rw [this]; exact meas_two measurable_const)
  rw [h, integral_expMeasure_one_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)]; simp)]
  rw [← integral_exp_neg' t]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le ht] at hx
  simp only [max_eq_right hx.1, ite_eq_left hx.2]
  simp

/-- Two lineages: the expected duration of the first stretch on no merger before `t ≥ 0`. -/
private theorem stretch_two_zero_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 0 then stretchT t τ 0 else 0) ∂piMeasure 2 =
      t * Real.exp (-t) := by
  have h := integral_piMeasure_two (t := t) (fun q s₀ _ => if q = 0 then s₀ else 0)
    (by
      have : (fun x : ℝ => if (if max 0 x ≤ t then 1 else 0) = 0 then
          max 0 (min t (max 0 x)) else 0) =
          fun x => if max 0 x ≤ t then 0 else max 0 (min t (max 0 x)) := by
        funext x; split_ifs <;> simp_all
      rw [this]; exact meas_two' (by fun_prop))
  rw [h, integral_expMeasure_one_of_ge ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_left hxt]; simp)]
  have : ∫ x in Set.Ioi t, Real.exp (-x) * (if (if max 0 x ≤ t then 1 else 0) = 0 then
      max 0 (min t (max 0 x)) else 0) = ∫ x in Set.Ioi t, t * Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hxt : t < x := hx
    have hx0 : 0 < x := lt_of_le_of_lt ht hxt
    simp only [max_eq_right hx0.le, ite_eq_right (not_le.mpr hxt), min_eq_left hxt.le,
      max_eq_right ht]
    simp only [ite_true]
    ring
  rw [this, integral_const_mul, integral_exp_neg_Ioi]

/-- Two lineages: the expected duration of the first stretch on a merger before `t ≥ 0`. -/
private theorem stretch_two_one_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 1 then stretchT t τ 0 else 0) ∂piMeasure 2 =
      1 - Real.exp (-t) - t * Real.exp (-t) := by
  have h := integral_piMeasure_two (t := t) (fun q s₀ _ => if q = 1 then s₀ else 0)
    (by
      have : (fun x : ℝ => if (if max 0 x ≤ t then 1 else 0) = 1 then
          max 0 (min t (max 0 x)) else 0) =
          fun x => if max 0 x ≤ t then max 0 (min t (max 0 x)) else 0 := by
        funext x; split_ifs <;> simp_all
      rw [this]; exact meas_two (by fun_prop))
  rw [h, integral_expMeasure_one_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)]; simp)]
  rw [← integral_mul_exp_neg t]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le ht] at hx
  simp only [max_eq_right hx.1, ite_eq_left hx.2, min_eq_right hx.2]
  simp

/-- Two lineages: the expected time from a merger before `t ≥ 0` to `t`. -/
private theorem stretch_two_one_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 1 then stretchT t τ 1 else 0) ∂piMeasure 2 =
      t - 1 + Real.exp (-t) := by
  have h := integral_piMeasure_two (t := t) (fun q _ s₁ => if q = 1 then s₁ else 0)
    (by
      have : (fun x : ℝ => if (if max 0 x ≤ t then 1 else 0) = 1 then
          max 0 (t - max 0 x) else 0) =
          fun x => if max 0 x ≤ t then max 0 (t - max 0 x) else 0 := by
        funext x; split_ifs <;> simp_all
      rw [this]; exact meas_two (by fun_prop))
  rw [h, integral_expMeasure_one_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)]; simp)]
  rw [← integral_sub_mul_exp_neg t]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le ht] at hx
  simp only [max_eq_right hx.1, ite_eq_left hx.2, max_eq_right (sub_nonneg.mpr hx.2)]
  simp

/-- Two lineages: no time is left after `t` when there is no merger before `t`. -/
private theorem stretch_two_zero_one (t : ℝ) :
    ∫ τ, (if mergerCountT t τ = 0 then stretchT t τ 1 else 0) ∂piMeasure 2 = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)
  simp only [Pi.zero_apply]
  rw [mergerCountT_two, stretchT_two_one]
  by_cases h1 : max 0 ((KingmanTimes.ofPi 2).T 2 τ) ≤ t
  · rw [ite_eq_left h1]
    simp
  · rw [ite_eq_right h1, ite_eq_left rfl]
    exact max_eq_left (by linarith [not_le.mp h1])

end Two

/-! ### Three lineages -/

section Three

private theorem elapsedT_three_one (τ : Icc 2 3 → ℝ) :
    elapsedT τ 1 = max 0 ((KingmanTimes.ofPi 3).T 3 τ) := by
  simp [elapsedT]

private theorem elapsedT_three_two (τ : Icc 2 3 → ℝ) :
    elapsedT τ 2 = max 0 ((KingmanTimes.ofPi 3).T 3 τ) + max 0 ((KingmanTimes.ofPi 3).T 2 τ) := by
  simp [elapsedT, Finset.sum_range_succ]

private theorem mergerCountT_three (t : ℝ) (τ : Icc 2 3 → ℝ) :
    mergerCountT t τ =
      (if max 0 ((KingmanTimes.ofPi 3).T 3 τ) ≤ t then 1 else 0) +
        (if max 0 ((KingmanTimes.ofPi 3).T 3 τ) + max 0 ((KingmanTimes.ofPi 3).T 2 τ) ≤ t
          then 1 else 0) := by
  unfold mergerCountT
  rw [← elapsedT_three_two, ← elapsedT_three_one, show (3 : ℕ) - 1 = 2 from rfl,
    Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_one]

private theorem stretchT_three_one (t : ℝ) (τ : Icc 2 3 → ℝ) :
    stretchT t τ 1 = max 0 (min t (max 0 ((KingmanTimes.ofPi 3).T 3 τ) +
      max 0 ((KingmanTimes.ofPi 3).T 2 τ)) - max 0 ((KingmanTimes.ofPi 3).T 3 τ)) := by
  rw [stretchT, ite_eq_left (by norm_num), elapsedT_three_two, elapsedT_three_one]

/-- With three lineages, functions of the holding times `T 3` and `T 2` integrate against
`Exp(3) ⊗ Exp(1)`. -/
private theorem integral_piMeasure_three {Φ : ℝ → ℝ → ℝ}
    (hΦ : Measurable (Function.uncurry Φ))
    (hint : Integrable (Function.uncurry Φ) ((expMeasure 3).prod (expMeasure 1))) :
    ∫ τ, Φ ((KingmanTimes.ofPi 3).T 3 τ) ((KingmanTimes.ofPi 3).T 2 τ) ∂piMeasure 3 =
      ∫ x, ∫ y, Φ x y ∂expMeasure 1 ∂expMeasure 3 := by
  set K := KingmanTimes.ofPi 3
  have h3 := K.hasLaw 3 (by simp)
  have h2 := K.hasLaw 2 (by simp)
  have c3 : (((3 : ℕ).choose 2 : ℕ) : ℝ) = 3 := by norm_num
  have c2 : (((2 : ℕ).choose 2 : ℕ) : ℝ) = 1 := by norm_num
  rw [c3] at h3
  rw [c2] at h2
  have hind : IndepFun (K.T 3) (K.T 2) (piMeasure 3) := by
    have hne : (⟨3, by simp⟩ : (Finset.Icc 2 3 : Finset ℕ)) ≠ ⟨2, by simp⟩ := by
      intro h
      have := congrArg Subtype.val h
      simp at this
    exact K.indep.indepFun hne
  have hjoint : (piMeasure 3).map (fun ω => (K.T 3 ω, K.T 2 ω)) =
      (expMeasure 3).prod (expMeasure 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map h3.aemeasurable h2.aemeasurable).1 hind,
      h3.map_eq, h2.map_eq]
  have hpair : AEMeasurable (fun ω => (K.T 3 ω, K.T 2 ω)) (piMeasure 3) :=
    h3.aemeasurable.prodMk h2.aemeasurable
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 3)
  have hcomp : ∫ ω, Φ (K.T 3 ω) (K.T 2 ω) ∂piMeasure 3 =
      ∫ ω, Function.uncurry Φ (K.T 3 ω, K.T 2 ω) ∂piMeasure 3 := rfl
  rw [hcomp, ← integral_map hpair hΦ.aestronglyMeasurable, hjoint, integral_prod _ hint]
  rfl

/-- Integrals against `Exp(3)` of functions vanishing beyond `t ≥ 0`. -/
private theorem integral_expMeasure_three_of_le {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hF : ∀ x, 0 < x → t < x → F x = 0) :
    ∫ x, F x ∂expMeasure 3 = ∫ x in (0 : ℝ)..t, 3 * Real.exp (-(3 * x)) * F x := by
  rw [integral_expMeasure_eq_setIntegral (by norm_num : (0 : ℝ) < 3)]
  have hind : ∀ x ∈ Set.Ioi (0 : ℝ), 3 * Real.exp (-(3 * x)) * F x =
      (Set.Ioc 0 t).indicator (fun x => 3 * Real.exp (-(3 * x)) * F x) x := by
    intro x hx
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 t from ⟨hx, hxt⟩)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc 0 t from fun h => hxt h.2),
        hF x hx (not_le.mp hxt), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le ht]

/-- `∫₀ᵗ 3 e^{-3x} e^{-(t - x)} dx = (3/2)(e^{-t} - e^{-3t})`. -/
private theorem integral_three_exp (t : ℝ) :
    ∫ x in (0 : ℝ)..t, 3 * Real.exp (-(3 * x)) * Real.exp (-(t - x)) =
      3 / 2 * (Real.exp (-t) - Real.exp (-(3 * t))) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun x => -(3 / 2) * Real.exp (-t) * Real.exp (-(2 * x)))
      (3 * Real.exp (-(3 * x)) * Real.exp (-(t - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) x := by
      have h0 : HasDerivAt (fun x : ℝ => (-2) * x) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2)
      convert h0 using 1
      funext y
      ring
    convert h1.exp.const_mul (-(3 / 2) * Real.exp (-t)) using 1
    rw [mul_assoc 3, ← Real.exp_add]
    rw [show -(3 * x) + -(t - x) = -t + -(2 * x) by ring, Real.exp_add]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have he : Real.exp (-t) * Real.exp (-(2 * t)) = Real.exp (-(3 * t)) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  linear_combination (-(3 / 2)) * he

/-- `∫₀ᵗ 3 e^{-3x} dx = 1 - e^{-3t}`. -/
private theorem integral_three_exp' (t : ℝ) :
    ∫ x in (0 : ℝ)..t, 3 * Real.exp (-(3 * x)) * 1 = 1 - Real.exp (-(3 * t)) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun x => -Real.exp (-(3 * x))) (3 * Real.exp (-(3 * x)) * 1) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(3 * x)) (-3) x := by
      have h0 : HasDerivAt (fun x : ℝ => (-3) * x) (-3) x := by
        simpa using (hasDerivAt_id x).const_mul (-3)
      convert h0 using 1
      funext y
      ring
    convert h1.exp.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-- `∫₀ᵗ 3 e^{-3x} (t - x) e^{-(t - x)} dx = (3/2) t e^{-t} - (3/4) e^{-t} + (3/4) e^{-3t}`. -/
private theorem integral_three_sub_exp (t : ℝ) :
    ∫ x in (0 : ℝ)..t, 3 * Real.exp (-(3 * x)) * ((t - x) * Real.exp (-(t - x))) =
      3 / 2 * t * Real.exp (-t) - 3 / 4 * Real.exp (-t) + 3 / 4 * Real.exp (-(3 * t)) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun x => 3 * Real.exp (-t) * ((-(t - x) / 2 + 1 / 4) * Real.exp (-(2 * x))))
      (3 * Real.exp (-(3 * x)) * ((t - x) * Real.exp (-(t - x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) x := by
      have h0 : HasDerivAt (fun x : ℝ => (-2) * x) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2)
      convert h0 using 1
      funext y
      ring
    have h2 : HasDerivAt (fun x : ℝ => -(t - x) / 2 + 1 / 4) (1 / 2) x := by
      have := (((hasDerivAt_id x).const_sub t).neg.div_const 2).add_const (1 / 4)
      simpa using this
    have h3 := (h2.mul h1.exp).const_mul (3 * Real.exp (-t))
    convert h3 using 1
    have e1 : Real.exp (-(3 * x)) * Real.exp (-(t - x)) =
        Real.exp (-t) * Real.exp (-(2 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    linear_combination (3 * (t - x)) * e1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have he : Real.exp (-t) * Real.exp (-(2 * t)) = Real.exp (-(3 * t)) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [sub_self, neg_zero, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, sub_zero]
  linear_combination (3 / 4) * he

private theorem meas_three {t : ℝ} :
    MeasurableSet {p : ℝ × ℝ | max 0 p.1 ≤ t} :=
  measurableSet_le (measurable_const.max measurable_fst) measurable_const

private theorem meas_three' {t : ℝ} :
    MeasurableSet {p : ℝ × ℝ | max 0 p.1 + max 0 p.2 ≤ t} :=
  measurableSet_le ((measurable_const.max measurable_fst).add
    (measurable_const.max measurable_snd)) measurable_const

/-- With three lineages, the merger count and the second stretch as functions of
`(T 3, T 2)`. -/
private def mc3 (t x y : ℝ) : ℕ :=
  (if max 0 x ≤ t then 1 else 0) + (if max 0 x + max 0 y ≤ t then 1 else 0)

private def st3 (t x y : ℝ) : ℝ := max 0 (min t (max 0 x + max 0 y) - max 0 x)

private theorem st3_nonneg (t x y : ℝ) : 0 ≤ st3 t x y := le_max_left _ _

private theorem st3_le (t x y : ℝ) : st3 t x y ≤ max 0 t := by
  unfold st3
  refine max_le (le_max_left _ _) ?_
  have h1 := min_le_left t (max 0 x + max 0 y)
  have h2 := le_max_left 0 x
  exact le_trans (by linarith) (le_max_right 0 t)

private theorem integral_piMeasure_three' {t : ℝ} (Ψ : ℕ → ℝ → ℝ)
    (hΨ : Measurable (Function.uncurry fun x y => Ψ (mc3 t x y) (st3 t x y)))
    {C : ℝ} (hC : ∀ x y, ‖Ψ (mc3 t x y) (st3 t x y)‖ ≤ C) :
    ∫ τ, Ψ (mergerCountT t τ) (stretchT t τ 1) ∂piMeasure 3 =
      ∫ x, ∫ y, Ψ (mc3 t x y) (st3 t x y) ∂expMeasure 1 ∂expMeasure 3 := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 3)
  simp_rw [mergerCountT_three, stretchT_three_one]
  exact integral_piMeasure_three (Φ := fun x y => Ψ (mc3 t x y) (st3 t x y)) hΨ
    (Integrable.of_bound hΨ.aestronglyMeasurable C (Eventually.of_forall fun p => hC p.1 p.2))

private theorem expMeasure_real_Ioi {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    (expMeasure r).real (Set.Ioi s) = Real.exp (-(r * s)) := by
  have := isProbabilityMeasure_expMeasure hr
  have huniv : (expMeasure r).real Set.univ = 1 := by simp [measureReal_def]
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, huniv, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left hs]
  ring

/-- For `x⁺ ≤ t`: the conditional probability that the second merger is after `t`. -/
private theorem inner_after {t x : ℝ} (hx : max 0 x ≤ t) :
    ∫ y, (if max 0 x + max 0 y ≤ t then (0 : ℝ) else 1) ∂expMeasure 1 =
      Real.exp (-(t - max 0 x)) := by
  have hs : 0 ≤ t - max 0 x := by linarith
  rw [integral_expMeasure_one_of_ge hs (fun y hy hyt => by
    rw [max_eq_right hy.le, ite_eq_left (by linarith)])]
  have : ∫ y in Set.Ioi (t - max 0 x), Real.exp (-y) *
      (if max 0 x + max 0 y ≤ t then (0 : ℝ) else 1) =
      ∫ y in Set.Ioi (t - max 0 x), Real.exp (-y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : t - max 0 x < y := hy
    have hy0 : 0 < y := lt_of_le_of_lt hs hy'
    rw [max_eq_right hy0.le, ite_eq_right (by linarith), mul_one]
  rw [this, integral_exp_neg_Ioi]

/-- For `x⁺ ≤ t`: the conditional probability that the second merger is before `t`. -/
private theorem inner_before {t x : ℝ} (hx : max 0 x ≤ t) :
    ∫ y, (if max 0 x + max 0 y ≤ t then (1 : ℝ) else 0) ∂expMeasure 1 =
      1 - Real.exp (-(t - max 0 x)) := by
  have hs : 0 ≤ t - max 0 x := by linarith
  rw [integral_expMeasure_one_of_le hs (fun y hy hyt => by
    rw [max_eq_right hy.le, ite_eq_right (by linarith)])]
  rw [← integral_exp_neg' (t - max 0 x)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hs] at hy
  simp only [max_eq_right hy.1, ite_eq_left (show max 0 x + y ≤ t by linarith [hy.2])]

/-- For `x⁺ ≤ t`: the conditional expected second holding time when the second merger is
before `t`. -/
private theorem inner_before_mul {t x : ℝ} (hx : max 0 x ≤ t) :
    ∫ y, (if max 0 x + max 0 y ≤ t then max 0 y else 0) ∂expMeasure 1 =
      1 - Real.exp (-(t - max 0 x)) - (t - max 0 x) * Real.exp (-(t - max 0 x)) := by
  have hs : 0 ≤ t - max 0 x := by linarith
  rw [integral_expMeasure_one_of_le hs (fun y hy hyt => by
    rw [max_eq_right hy.le, ite_eq_right (by linarith)])]
  rw [← integral_mul_exp_neg (t - max 0 x)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hs] at hy
  simp only [max_eq_right hy.1, ite_eq_left (show max 0 x + y ≤ t by linarith [hy.2])]

private theorem measurable_mc3_ite (t : ℝ) (q : ℕ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if mc3 t p.1 p.2 = q then g p else 0 := by
  have hm : Measurable fun p : ℝ × ℝ => mc3 t p.1 p.2 := by
    unfold mc3
    refine Measurable.add ?_ ?_
    · exact Measurable.ite (measurableSet_le (measurable_const.max measurable_fst)
        measurable_const) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le ((measurable_const.max measurable_fst).add
        (measurable_const.max measurable_snd)) measurable_const) measurable_const
        measurable_const
  exact Measurable.ite (hm (measurableSet_singleton q)) hg measurable_const

private theorem mc3_eq_zero {t x y : ℝ} : mc3 t x y = 0 ↔ t < max 0 x := by
  unfold mc3
  constructor
  · intro h
    by_contra hc
    rw [ite_eq_left (not_lt.mp hc)] at h
    simp at h
  · intro h
    rw [ite_eq_right (not_le.mpr h), ite_eq_right (by linarith [le_max_left 0 y])]

private theorem mc3_eq_one {t x y : ℝ} :
    mc3 t x y = 1 ↔ max 0 x ≤ t ∧ t < max 0 x + max 0 y := by
  unfold mc3
  have hy := le_max_left 0 y
  by_cases h1 : max 0 x ≤ t <;> by_cases h2 : max 0 x + max 0 y ≤ t
  · simp [h1, h2]
  · simp only [h1, h2, ite_true, ite_false, Nat.add_zero, true_and, true_iff]
    exact not_le.mp h2
  · exact absurd (by linarith) h1
  · simp [h1, h2]

private theorem mc3_eq_two {t x y : ℝ} : mc3 t x y = 2 ↔ max 0 x + max 0 y ≤ t := by
  unfold mc3
  have hy := le_max_left 0 y
  by_cases h1 : max 0 x ≤ t <;> by_cases h2 : max 0 x + max 0 y ≤ t
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (by linarith) h1
  · simp [h1, h2]

/-- Three lineages, no merger before `t ≥ 0`: probability `e^{-3t}`. -/
private theorem prob_three_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 0 then (1 : ℝ) else 0) ∂piMeasure 3 =
      Real.exp (-(3 * t)) := by
  rw [integral_piMeasure_three' (t := t) (fun q _ => if q = 0 then (1 : ℝ) else 0)
    (measurable_mc3_ite t 0 measurable_const) (C := 1) (fun x y => by split_ifs <;> simp)]
  have hin : ∀ x, ∫ y, (if mc3 t x y = 0 then (1 : ℝ) else 0) ∂expMeasure 1 =
      if t < max 0 x then 1 else 0 := by
    intro x
    have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
    simp_rw [mc3_eq_zero]
    split_ifs <;> simp
  simp_rw [hin]
  have hset : (fun x : ℝ => if t < max 0 x then (1 : ℝ) else 0) = (Set.Ioi t).indicator 1 := by
    funext x
    by_cases hx : t < x
    · rw [ite_eq_left (lt_of_lt_of_le hx (le_max_right 0 x)), Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem hx, ite_eq_right]
      exact not_lt.mpr (max_le ht (not_lt.mp hx))
  rw [hset, integral_indicator_one measurableSet_Ioi, expMeasure_real_Ioi (by norm_num) ht]

/-- Three lineages, one merger before `t ≥ 0`: probability `(3/2)(e^{-t} - e^{-3t})`. -/
private theorem prob_three_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 1 then (1 : ℝ) else 0) ∂piMeasure 3 =
      3 / 2 * (Real.exp (-t) - Real.exp (-(3 * t))) := by
  rw [integral_piMeasure_three' (t := t) (fun q _ => if q = 1 then (1 : ℝ) else 0)
    (measurable_mc3_ite t 1 measurable_const) (C := 1) (fun x y => by split_ifs <;> simp)]
  have hin : ∀ x, ∫ y, (if mc3 t x y = 1 then (1 : ℝ) else 0) ∂expMeasure 1 =
      if max 0 x ≤ t then Real.exp (-(t - max 0 x)) else 0 := by
    intro x
    split_ifs with hx
    · rw [← inner_after hx]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [mc3_eq_one, hx, true_and]
      split_ifs <;> first | rfl | (exfalso; linarith)
    · have : ∀ y, ¬ mc3 t x y = 1 := fun y h => hx (mc3_eq_one.mp h).1
      simp [this]
  simp_rw [hin]
  rw [integral_expMeasure_three_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)])]
  rw [← integral_three_exp t]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le ht] at hx
  simp only [max_eq_right hx.1, ite_eq_left hx.2]

/-- Three lineages, two mergers before `t ≥ 0`: probability
`1 - (3/2) e^{-t} + (1/2) e^{-3t}`. -/
private theorem prob_three_two {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 2 then (1 : ℝ) else 0) ∂piMeasure 3 =
      1 - 3 / 2 * Real.exp (-t) + 1 / 2 * Real.exp (-(3 * t)) := by
  rw [integral_piMeasure_three' (t := t) (fun q _ => if q = 2 then (1 : ℝ) else 0)
    (measurable_mc3_ite t 2 measurable_const) (C := 1) (fun x y => by split_ifs <;> simp)]
  have hin : ∀ x, ∫ y, (if mc3 t x y = 2 then (1 : ℝ) else 0) ∂expMeasure 1 =
      if max 0 x ≤ t then 1 - Real.exp (-(t - max 0 x)) else 0 := by
    intro x
    split_ifs with hx
    · rw [← inner_before hx]
      simp_rw [mc3_eq_two]
    · have : ∀ y, ¬ mc3 t x y = 2 := fun y h => hx (by
        have := mc3_eq_two.mp h; linarith [le_max_left 0 y])
      simp [this]
  simp_rw [hin]
  rw [integral_expMeasure_three_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)])]
  have : ∫ x in (0 : ℝ)..t, 3 * Real.exp (-(3 * x)) *
      (if max 0 x ≤ t then 1 - Real.exp (-(t - max 0 x)) else 0) =
      ∫ x in (0 : ℝ)..t, (3 * Real.exp (-(3 * x)) * 1 -
        3 * Real.exp (-(3 * x)) * Real.exp (-(t - x))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le ht] at hx
    simp only [max_eq_right hx.1, ite_eq_left hx.2]
    ring
  rw [this, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_three_exp', integral_three_exp]
  ring

/-- Three lineages: the expected second stretch, on one merger before `t ≥ 0`. -/
private theorem stretch_three_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 1 then stretchT t τ 1 else 0) ∂piMeasure 3 =
      3 / 2 * t * Real.exp (-t) - 3 / 4 * Real.exp (-t) + 3 / 4 * Real.exp (-(3 * t)) := by
  rw [integral_piMeasure_three' (t := t) (fun q s => if q = 1 then s else 0)
    (measurable_mc3_ite t 1 (by unfold st3; fun_prop)) (C := max 0 t) (fun x y => by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (st3_nonneg t x y)]
        exact st3_le t x y
      · simp)]
  have hin : ∀ x, ∫ y, (if mc3 t x y = 1 then st3 t x y else 0) ∂expMeasure 1 =
      if max 0 x ≤ t then (t - max 0 x) * Real.exp (-(t - max 0 x)) else 0 := by
    intro x
    split_ifs with hx
    · rw [← inner_after hx, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [mc3_eq_one, hx, true_and]
      by_cases hy : t < max 0 x + max 0 y
      · rw [ite_eq_left hy, ite_eq_right (not_le.mpr hy), mul_one]
        unfold st3
        rw [min_eq_left hy.le, max_eq_right (by linarith)]
      · rw [ite_eq_right hy, ite_eq_left (not_lt.mp hy), mul_zero]
    · have : ∀ y, ¬ mc3 t x y = 1 := fun y h => hx (mc3_eq_one.mp h).1
      simp [this]
  simp_rw [hin]
  rw [integral_expMeasure_three_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)])]
  rw [← integral_three_sub_exp t]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le ht] at hx
  simp only [max_eq_right hx.1, ite_eq_left hx.2]

/-- Three lineages: the expected second stretch, on two mergers before `t ≥ 0`. -/
private theorem stretch_three_two {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ, (if mergerCountT t τ = 2 then stretchT t τ 1 else 0) ∂piMeasure 3 =
      1 - 3 / 4 * Real.exp (-t) - 1 / 4 * Real.exp (-(3 * t)) - 3 / 2 * t * Real.exp (-t) := by
  rw [integral_piMeasure_three' (t := t) (fun q s => if q = 2 then s else 0)
    (measurable_mc3_ite t 2 (by unfold st3; fun_prop)) (C := max 0 t) (fun x y => by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (st3_nonneg t x y)]
        exact st3_le t x y
      · simp)]
  have hin : ∀ x, ∫ y, (if mc3 t x y = 2 then st3 t x y else 0) ∂expMeasure 1 =
      if max 0 x ≤ t then
        1 - Real.exp (-(t - max 0 x)) - (t - max 0 x) * Real.exp (-(t - max 0 x)) else 0 := by
    intro x
    split_ifs with hx
    · rw [← inner_before_mul hx]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [mc3_eq_two]
      split_ifs with hy
      · unfold st3
        rw [min_eq_right hy, add_sub_cancel_left, max_eq_right (le_max_left _ _)]
      · rfl
    · have : ∀ y, ¬ mc3 t x y = 2 := fun y h => hx (by
        have := mc3_eq_two.mp h; linarith [le_max_left 0 y])
      simp [this]
  simp_rw [hin]
  rw [integral_expMeasure_three_of_le ht (fun x hx hxt => by
    rw [max_eq_right hx.le, ite_eq_right (not_le.mpr hxt)])]
  have : ∫ x in (0 : ℝ)..t, 3 * Real.exp (-(3 * x)) *
      (if max 0 x ≤ t then
        1 - Real.exp (-(t - max 0 x)) - (t - max 0 x) * Real.exp (-(t - max 0 x)) else 0) =
      ∫ x in (0 : ℝ)..t, (3 * Real.exp (-(3 * x)) * 1 -
        3 * Real.exp (-(3 * x)) * Real.exp (-(t - x)) -
        3 * Real.exp (-(3 * x)) * ((t - x) * Real.exp (-(t - x)))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le ht] at hx
    simp only [max_eq_right hx.1, ite_eq_left hx.2]
    ring
  rw [this, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_three_exp', integral_three_exp,
    integral_three_sub_exp]
  ring

/-- Three lineages: the second stretch is empty when no merger happens before `t`. -/
private theorem stretch_three_zero (t : ℝ) :
    ∫ τ, (if mergerCountT t τ = 0 then stretchT t τ 1 else 0) ∂piMeasure 3 = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)
  simp only [Pi.zero_apply]
  split_ifs with h
  · rw [mergerCountT_three] at h
    rw [stretchT_three_one]
    have h1 : t < max 0 ((KingmanTimes.ofPi 3).T 3 τ) := by
      by_contra hc
      rw [ite_eq_left (not_lt.mp hc)] at h
      simp at h
    exact max_eq_left (by linarith [min_le_left t (max 0 ((KingmanTimes.ofPi 3).T 3 τ) +
      max 0 ((KingmanTimes.ofPi 3).T 2 τ))])
  · rfl

end Three

/-! ### One population -/

section Step

variable {m : ℕ}

/- The number of lineages carrying exactly two of the four taxa after `i` mergers of `h`. -/
private def twoTaxa (bs : List (Finset (Fin 4))) (h : RankedHistory m) (i : ℕ) : ℝ :=
  ((mergeAlong bs h i).filter (fun B => B.card = 2)).length

private theorem mergerCountT_lt (hm : 1 ≤ m) (t : ℝ) (τ : Icc 2 m → ℝ) :
    mergerCountT t τ < m := by
  have := Finset.card_filter_le (range (m - 1)) fun i => elapsedT τ (i + 1) ≤ t
  rw [Finset.card_range] at this
  exact lt_of_le_of_lt this (by omega)

private theorem integrable_ite_one (t : ℝ) (q : ℕ) :
    Integrable (fun τ : Icc 2 m → ℝ => if mergerCountT t τ = q then (1 : ℝ) else 0)
      (piMeasure m) := by
  refine Integrable.of_bound (Measurable.ite ((measurable_mergerCountT t)
    (measurableSet_singleton q)) measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun τ => ?_)
  split_ifs <;> simp

private theorem integrable_ite_stretch (t : ℝ) (q i : ℕ) :
    Integrable (fun τ : Icc 2 m → ℝ => if mergerCountT t τ = q then stretchT t τ i else 0)
      (piMeasure m) := by
  refine Integrable.of_bound (Measurable.ite ((measurable_mergerCountT t)
    (measurableSet_singleton q)) (measurable_stretchT t i) measurable_const).aestronglyMeasurable
    (max 0 t) (Eventually.of_forall fun τ => ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (stretchT_nonneg t τ i)]
    exact stretchT_le t τ i
  · simp

private theorem integrable_rootStretchT (i : ℕ) :
    Integrable (fun τ : Icc 2 m → ℝ => rootStretchT τ i) (piMeasure m) := by
  unfold rootStretchT
  split_ifs with hi
  · have hk : m - i ∈ Icc 2 m := by rw [Finset.mem_Icc]; omega
    have hT := (KingmanTimes.ofPi m).integrable_T hk
    have : (fun τ : Icc 2 m → ℝ => max 0 ((KingmanTimes.ofPi m).T (m - i) τ)) =
        fun τ => max ((KingmanTimes.ofPi m).T (m - i) τ) 0 := by
      funext τ; exact max_comm _ _
    rw [this]
    exact hT.pos_part
  · exact integrable_const 0

/-- The expected root stretch: `E[T_{m-i}] = 1 / C(m - i, 2)` for `i < m - 1`. -/
private theorem integral_rootStretchT (i : ℕ) :
    ∫ τ, rootStretchT τ i ∂piMeasure m =
      if i < m - 1 then (((m - i).choose 2 : ℕ) : ℝ)⁻¹ else 0 := by
  unfold rootStretchT
  split_ifs with hi
  · have hk : m - i ∈ Icc 2 m := by rw [Finset.mem_Icc]; omega
    have hr := KingmanTimes.choose_two_pos hk
    have hlaw := (KingmanTimes.ofPi m).hasLaw (m - i) hk
    have hc := hlaw.integral_comp (f := fun x : ℝ => max 0 x)
      (measurable_const.max measurable_id).aestronglyMeasurable
    simp only [Function.comp_def] at hc
    rw [hc, integral_expMeasure_eq_setIntegral hr]
    rw [← integral_id_expMeasure hr, integral_expMeasure_eq_setIntegral hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [max_eq_right (le_of_lt hx)]
  · simp

private theorem integral_prod_pop {f : RankedHistory m → ℝ} {g : (Icc 2 m → ℝ) → ℝ} :
    ∫ ω, f ω.1 * g ω.2 ∂populationMeasure m =
      (∫ h, f h ∂randomJoining m) * ∫ τ, g τ ∂piMeasure m :=
  integral_prod_mul f g

private theorem integrable_prod_pop {f : RankedHistory m → ℝ} {g : (Icc 2 m → ℝ) → ℝ}
    (hg : Integrable g (piMeasure m)) :
    Integrable (fun ω : PopulationSample m => f ω.1 * g ω.2) (populationMeasure m) :=
  (Integrable.of_finite (f := f)).mul_prod hg

/-- **One population of finite length.** For an integrand affine in the internal length, the
expectation over the population's history and holding times splits over the merger count. -/
private theorem integral_step_some (hm : 1 ≤ m) (t μ x : ℝ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4)))
    (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    ∫ ω, (a (mergeAlong bs ω.1 (mergerCountT t ω.2))
          (acc ∪ cladesAlong bs ω.1 (mergerCountT t ω.2)) +
        b (mergeAlong bs ω.1 (mergerCountT t ω.2))
          (acc ∪ cladesAlong bs ω.1 (mergerCountT t ω.2)) *
          (x + μ * ∑ i ∈ range m, twoTaxa bs ω.1 i * stretchT t ω.2 i))
        ∂populationMeasure m =
      ∑ q ∈ range m,
        ((∫ h, a (mergeAlong bs h q) (acc ∪ cladesAlong bs h q) ∂randomJoining m +
          (∫ h, b (mergeAlong bs h q) (acc ∪ cladesAlong bs h q) ∂randomJoining m) * x) *
            ∫ τ, (if mergerCountT t τ = q then (1 : ℝ) else 0) ∂piMeasure m +
        μ * ∑ i ∈ range m,
          (∫ h, b (mergeAlong bs h q) (acc ∪ cladesAlong bs h q) * twoTaxa bs h i
            ∂randomJoining m) *
            ∫ τ, (if mergerCountT t τ = q then stretchT t τ i else 0) ∂piMeasure m) := by
  set A : ℕ → RankedHistory m → ℝ := fun q h => a (mergeAlong bs h q) (acc ∪ cladesAlong bs h q)
  set B : ℕ → RankedHistory m → ℝ := fun q h => b (mergeAlong bs h q) (acc ∪ cladesAlong bs h q)
  have hdec : ∀ ω : PopulationSample m,
      a (mergeAlong bs ω.1 (mergerCountT t ω.2))
          (acc ∪ cladesAlong bs ω.1 (mergerCountT t ω.2)) +
        b (mergeAlong bs ω.1 (mergerCountT t ω.2))
          (acc ∪ cladesAlong bs ω.1 (mergerCountT t ω.2)) *
          (x + μ * ∑ i ∈ range m, twoTaxa bs ω.1 i * stretchT t ω.2 i) =
      ∑ q ∈ range m, (A q ω.1 * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
        (B q ω.1 * x) * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
        μ * ∑ i ∈ range m, (B q ω.1 * twoTaxa bs ω.1 i) *
          (if mergerCountT t ω.2 = q then stretchT t ω.2 i else 0)) := by
    intro ω
    have h0 : ∀ q ∈ range m, q ≠ mergerCountT t ω.2 →
        A q ω.1 * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
          (B q ω.1 * x) * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
          μ * ∑ i ∈ range m, (B q ω.1 * twoTaxa bs ω.1 i) *
            (if mergerCountT t ω.2 = q then stretchT t ω.2 i else 0) = 0 := by
      intro q _ hq
      simp only [ite_eq_right (Ne.symm hq), mul_zero, add_zero, Finset.sum_const_zero]
    have h1 : mergerCountT t ω.2 ∉ range m → False := fun h =>
      h (Finset.mem_range.mpr (mergerCountT_lt hm t ω.2))
    rw [Finset.sum_eq_single (mergerCountT t ω.2) h0 (fun h => (h1 h).elim)]
    simp only [ite_true, mul_one, A, B]
    have hs : ∑ i ∈ range m, (b (mergeAlong bs ω.1 (mergerCountT t ω.2))
        (acc ∪ cladesAlong bs ω.1 (mergerCountT t ω.2)) * twoTaxa bs ω.1 i) * stretchT t ω.2 i =
        b (mergeAlong bs ω.1 (mergerCountT t ω.2))
          (acc ∪ cladesAlong bs ω.1 (mergerCountT t ω.2)) *
          ∑ i ∈ range m, twoTaxa bs ω.1 i * stretchT t ω.2 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    ring
  simp_rw [hdec]
  have hI1 : ∀ q, Integrable (fun ω : PopulationSample m =>
      A q ω.1 * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0)) (populationMeasure m) :=
    fun q => integrable_prod_pop (f := A q) (integrable_ite_one t q)
  have hI2 : ∀ q, Integrable (fun ω : PopulationSample m =>
      (B q ω.1 * x) * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0)) (populationMeasure m) :=
    fun q => integrable_prod_pop (f := fun h => B q h * x) (integrable_ite_one t q)
  have hI : ∀ q, Integrable (fun ω : PopulationSample m =>
      A q ω.1 * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
        (B q ω.1 * x) * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0)) (populationMeasure m) :=
    fun q => (hI1 q).add (hI2 q)
  have hJ : ∀ q i, Integrable (fun ω : PopulationSample m => (B q ω.1 * twoTaxa bs ω.1 i) *
      (if mergerCountT t ω.2 = q then stretchT t ω.2 i else 0)) (populationMeasure m) :=
    fun q i => integrable_prod_pop (f := fun h => B q h * twoTaxa bs h i)
      (integrable_ite_stretch t q i)
  have hJs : ∀ q, Integrable (fun ω : PopulationSample m => μ * ∑ i ∈ range m,
      (B q ω.1 * twoTaxa bs ω.1 i) *
        (if mergerCountT t ω.2 = q then stretchT t ω.2 i else 0)) (populationMeasure m) :=
    fun q => (integrable_finsetSum _ fun i _ => hJ q i).const_mul μ
  have hK : ∀ q ∈ range m, Integrable (fun ω : PopulationSample m =>
      A q ω.1 * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
        (B q ω.1 * x) * (if mergerCountT t ω.2 = q then (1 : ℝ) else 0) +
        μ * ∑ i ∈ range m, (B q ω.1 * twoTaxa bs ω.1 i) *
          (if mergerCountT t ω.2 = q then stretchT t ω.2 i else 0)) (populationMeasure m) :=
    fun q _ => (hI q).add (hJs q)
  rw [integral_finsetSum _ hK]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_add (hI q) (hJs q), integral_add (hI1 q) (hI2 q), integral_const_mul,
    integral_finsetSum _ fun i _ => hJ q i]
  rw [integral_prod_pop (f := A q) (g := fun τ => if mergerCountT t τ = q then (1 : ℝ) else 0),
    integral_prod_pop (f := fun h => B q h * x)
      (g := fun τ => if mergerCountT t τ = q then (1 : ℝ) else 0),
    integral_mul_const, Finset.sum_congr rfl fun i _ => integral_prod_pop
      (f := fun h => B q h * twoTaxa bs h i)
      (g := fun τ => if mergerCountT t τ = q then stretchT t τ i else 0)]
  ring

/-- **The root population.** All lineages merge; the stretches are the holding times. -/
private theorem integral_step_none (μ x : ℝ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4)))
    (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    ∫ ω, (a (mergeAlong bs ω.1 (m - 1)) (acc ∪ cladesAlong bs ω.1 (m - 1)) +
        b (mergeAlong bs ω.1 (m - 1)) (acc ∪ cladesAlong bs ω.1 (m - 1)) *
          (x + μ * ∑ i ∈ range m, twoTaxa bs ω.1 i * rootStretchT ω.2 i))
        ∂populationMeasure m =
      ∫ h, a (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1)) ∂randomJoining m +
        (∫ h, b (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1)) ∂randomJoining m) * x +
        μ * ∑ i ∈ range m,
          (∫ h, b (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1)) * twoTaxa bs h i
            ∂randomJoining m) * ∫ τ, rootStretchT τ i ∂piMeasure m := by
  set A : RankedHistory m → ℝ :=
    fun h => a (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1))
  set B : RankedHistory m → ℝ :=
    fun h => b (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1))
  have hdec : ∀ ω : PopulationSample m,
      a (mergeAlong bs ω.1 (m - 1)) (acc ∪ cladesAlong bs ω.1 (m - 1)) +
        b (mergeAlong bs ω.1 (m - 1)) (acc ∪ cladesAlong bs ω.1 (m - 1)) *
          (x + μ * ∑ i ∈ range m, twoTaxa bs ω.1 i * rootStretchT ω.2 i) =
      A ω.1 * 1 + (B ω.1 * x) * 1 +
        μ * ∑ i ∈ range m, (B ω.1 * twoTaxa bs ω.1 i) * rootStretchT ω.2 i := by
    intro ω
    simp only [A, B, mul_one]
    have hs : ∑ i ∈ range m, (b (mergeAlong bs ω.1 (m - 1)) (acc ∪ cladesAlong bs ω.1 (m - 1)) *
        twoTaxa bs ω.1 i) * rootStretchT ω.2 i =
        b (mergeAlong bs ω.1 (m - 1)) (acc ∪ cladesAlong bs ω.1 (m - 1)) *
          ∑ i ∈ range m, twoTaxa bs ω.1 i * rootStretchT ω.2 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    ring
  simp_rw [hdec]
  have hone : Integrable (fun _ : Icc 2 m → ℝ => (1 : ℝ)) (piMeasure m) := integrable_const 1
  have hI : Integrable (fun ω : PopulationSample m => A ω.1 * 1 + (B ω.1 * x) * 1)
      (populationMeasure m) :=
    (integrable_prod_pop (f := A) hone).add (integrable_prod_pop (f := fun h => B h * x) hone)
  have hJ : ∀ i, Integrable (fun ω : PopulationSample m =>
      (B ω.1 * twoTaxa bs ω.1 i) * rootStretchT ω.2 i) (populationMeasure m) :=
    fun i => integrable_prod_pop (f := fun h => B h * twoTaxa bs h i) (integrable_rootStretchT i)
  have hJs : Integrable (fun ω : PopulationSample m => μ * ∑ i ∈ range m,
      (B ω.1 * twoTaxa bs ω.1 i) * rootStretchT ω.2 i) (populationMeasure m) :=
    (integrable_finsetSum _ fun i _ => hJ i).const_mul μ
  rw [integral_add hI hJs, integral_add (integrable_prod_pop (f := A) hone)
    (integrable_prod_pop (f := fun h => B h * x) hone), integral_const_mul,
    integral_finsetSum _ fun i _ => hJ i]
  rw [integral_prod_pop (f := A) (g := fun _ => (1 : ℝ)),
    integral_prod_pop (f := fun h => B h * x) (g := fun _ => (1 : ℝ)), integral_mul_const]
  rw [Finset.sum_congr rfl fun i _ => integral_prod_pop
      (f := fun h => B h * twoTaxa bs h i) (g := fun τ => rootStretchT τ i)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rfl

end Step

/-! ### Composing the three populations -/

section Compose

/- The time weights: the probability of `q` mergers in a population of length `t` with `m`
lineages, the expected duration of stretch `i` on that event, and the expected root stretch. -/
private def mergerProb (m : ℕ) (t : ℝ) (q : ℕ) : ℝ :=
  ∫ τ : Icc 2 m → ℝ, (if mergerCountT t τ = q then (1 : ℝ) else 0) ∂piMeasure m

private def stretchMean (m : ℕ) (t : ℝ) (q i : ℕ) : ℝ :=
  ∫ τ : Icc 2 m → ℝ, (if mergerCountT t τ = q then stretchT t τ i else 0) ∂piMeasure m

private def rootMean (m i : ℕ) : ℝ := ∫ τ : Icc 2 m → ℝ, rootStretchT τ i ∂piMeasure m

/- The expectation of `a + b · length` after a population of length `t` with `m` lineages
`bs` and clusters `acc`: its constant part and its slope in the entering length. -/
private def stepA (t μ : ℝ) (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  ∑ q ∈ range m, ((∫ h : RankedHistory m, a (mergeAlong bs h q) (acc ∪ cladesAlong bs h q)
      ∂randomJoining m) * mergerProb m t q +
    μ * ∑ i ∈ range m, (∫ h : RankedHistory m, b (mergeAlong bs h q)
      (acc ∪ cladesAlong bs h q) * twoTaxa bs h i ∂randomJoining m) * stretchMean m t q i)

private def stepB (t : ℝ) (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  ∑ q ∈ range m, (∫ h : RankedHistory m, b (mergeAlong bs h q) (acc ∪ cladesAlong bs h q)
    ∂randomJoining m) * mergerProb m t q

private def rootA (μ : ℝ) (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  ∫ h : RankedHistory m, a (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1))
      ∂randomJoining m +
    μ * ∑ i ∈ range m, (∫ h : RankedHistory m, b (mergeAlong bs h (m - 1))
      (acc ∪ cladesAlong bs h (m - 1)) * twoTaxa bs h i ∂randomJoining m) * rootMean m i

private def rootB (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  ∫ h : RankedHistory m, b (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1))
    ∂randomJoining m

private theorem integral_runPopulation_some (s : PopulationState) (hm : 1 ≤ s.lineages.length)
    (t μ : ℝ) (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    ∫ ω, (a (runPopulation (some t) μ s ω).lineages (runPopulation (some t) μ s ω).clusters +
        b (runPopulation (some t) μ s ω).lineages (runPopulation (some t) μ s ω).clusters *
          (runPopulation (some t) μ s ω).internalLength) ∂populationMeasure s.lineages.length =
      stepA t μ s.lineages.length s.lineages s.clusters a b +
        stepB t s.lineages.length s.lineages s.clusters b * s.internalLength := by
  refine (integral_step_some hm t μ s.internalLength s.lineages s.clusters a b).trans ?_
  rw [stepA, stepB, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mergerProb, stretchMean]
  ring

private theorem integral_runPopulation_none (s : PopulationState) (μ : ℝ)
    (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    ∫ ω, (a (runPopulation none μ s ω).lineages (runPopulation none μ s ω).clusters +
        b (runPopulation none μ s ω).lineages (runPopulation none μ s ω).clusters *
          (runPopulation none μ s ω).internalLength) ∂populationMeasure s.lineages.length =
      rootA μ s.lineages.length s.lineages s.clusters a b +
        rootB s.lineages.length s.lineages s.clusters b * s.internalLength := by
  refine (integral_step_none μ s.internalLength s.lineages s.clusters a b).trans ?_
  simp only [rootA, rootB, rootMean]
  ring

/-- **The three populations composed.** For an integrand affine in the internal length, the
quartet expectation is the first population's step applied to the second's applied to the
root's. -/
private theorem quartetExpectation_eq (T₁ T₂ μ₁ μ₂ μ₃ : ℝ) (f : PopulationState → ℝ)
    (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ)
    (hf : ∀ s, f s = a s.lineages s.clusters + b s.lineages s.clusters * s.internalLength) :
    quartetExpectation T₁ T₂ μ₁ μ₂ μ₃ f =
      stepA T₁ μ₁ 2 [{0}, {1}] {{0}, {1}}
        (fun L C => stepA T₂ μ₂ (L.length + 1) (L ++ [{2}]) (insert {2} C)
          (fun L C => rootA μ₃ (L.length + 1) (L ++ [{3}]) (insert {3} C) a b)
          (fun L C => rootB (L.length + 1) (L ++ [{3}]) (insert {3} C) b))
        (fun L C => stepB T₂ (L.length + 1) (L ++ [{2}]) (insert {2} C)
          (fun L C => rootB (L.length + 1) (L ++ [{3}]) (insert {3} C) b)) := by
  set a₂ : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ :=
    fun L C => rootA μ₃ (L.length + 1) (L ++ [{3}]) (insert {3} C) a b
  set b₂ : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ :=
    fun L C => rootB (L.length + 1) (L ++ [{3}]) (insert {3} C) b
  set a₁ : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ :=
    fun L C => stepA T₂ μ₂ (L.length + 1) (L ++ [{2}]) (insert {2} C) a₂ b₂
  set b₁ : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ :=
    fun L C => stepB T₂ (L.length + 1) (L ++ [{2}]) (insert {2} C) b₂
  -- the root population
  have h₃ : ∀ s : PopulationState,
      ∫ ω, f (runPopulation none μ₃ (addTaxon 3 s) ω)
        ∂populationMeasure (addTaxon 3 s).lineages.length =
      a₂ s.lineages s.clusters + b₂ s.lineages s.clusters * s.internalLength := by
    intro s
    simp_rw [hf]
    rw [integral_runPopulation_none]
    simp only [addTaxon, a₂, b₂, List.length_append, List.length_singleton]
  -- the second population
  have h₂ : ∀ s : PopulationState,
      ∫ ω, (∫ ω', f (runPopulation none μ₃
            (addTaxon 3 (runPopulation (some T₂) μ₂ (addTaxon 2 s) ω)) ω')
          ∂populationMeasure
            (addTaxon 3 (runPopulation (some T₂) μ₂ (addTaxon 2 s) ω)).lineages.length)
        ∂populationMeasure (addTaxon 2 s).lineages.length =
      a₁ s.lineages s.clusters + b₁ s.lineages s.clusters * s.internalLength := by
    intro s
    simp_rw [h₃]
    rw [integral_runPopulation_some (addTaxon 2 s) (by simp [addTaxon])]
    simp only [addTaxon, a₁, b₁, List.length_append, List.length_singleton]
  -- the first population
  unfold quartetExpectation
  simp only
  simp_rw [h₂]
  rw [integral_runPopulation_some ⟨[{0}, {1}], {{0}, {1}}, 0⟩ (by simp)]
  simp only [mul_zero, add_zero]
  rfl

end Compose

/-! ### Rational coefficients -/

section Rational

variable (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E]

/- Random-joining averages, as rational numbers, so that `decide` evaluates them. -/
private def twoQ {m : ℕ} (bs : List (Finset (Fin 4))) (h : RankedHistory m) (i : ℕ) : ℚ :=
  ((mergeAlong bs h i).filter (fun B => B.card = 2)).length

private def avgQ (m : ℕ) (g : RankedHistory m → ℚ) : ℚ :=
  (∑ h, g h) / ∏ k ∈ Icc 2 m, ((k.choose 2 : ℕ) : ℚ)

/-- The probability of `E` at the end of the root population. -/
private def rootPQ (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4))) : ℚ :=
  avgQ m fun h => if E (acc ∪ cladesAlong bs h (m - 1)) then 1 else 0

/-- The expected root internal length (in coalescent units) on `E`. -/
private def rootLQ (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4))) : ℚ :=
  ∑ i ∈ range m, avgQ m (fun h => (if E (acc ∪ cladesAlong bs h (m - 1)) then 1 else 0) *
    twoQ bs h i) * (if i < m - 1 then (((m - i).choose 2 : ℕ) : ℚ)⁻¹ else 0)

private theorem twoTaxa_eq {m : ℕ} (bs : List (Finset (Fin 4))) (h : RankedHistory m) (i : ℕ) :
    twoTaxa bs h i = (twoQ bs h i : ℝ) := by
  simp [twoTaxa, twoQ]

private theorem integral_ratCast {m : ℕ} (g : RankedHistory m → ℚ) :
    ∫ h, (g h : ℝ) ∂randomJoining m = (avgQ m g : ℝ) :=
  integral_randomJoining_ratCast m g

private theorem rootB_eq (β : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) :
    rootB m bs acc (fun _ C => if E C then β else 0) = β * (rootPQ E m bs acc : ℝ) := by
  unfold rootB rootPQ
  rw [← integral_ratCast, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only
  split_ifs <;> simp

private theorem rootA_eq (α β μ : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) :
    rootA μ m bs acc (fun _ C => if E C then α else 0) (fun _ C => if E C then β else 0) =
      α * (rootPQ E m bs acc : ℝ) + μ * β * (rootLQ E m bs acc : ℝ) := by
  have h1 : ∫ h : RankedHistory m, (if E (acc ∪ cladesAlong bs h (m - 1)) then α else 0)
      ∂randomJoining m = α * (rootPQ E m bs acc : ℝ) := by
    unfold rootPQ
    rw [← integral_ratCast, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only
    split_ifs <;> simp
  have h2 : ∀ i, (∫ h : RankedHistory m, (if E (acc ∪ cladesAlong bs h (m - 1)) then β else 0) *
      twoTaxa bs h i ∂randomJoining m) * rootMean m i =
      β * ((avgQ m (fun h => (if E (acc ∪ cladesAlong bs h (m - 1)) then 1 else 0) *
        twoQ bs h i) * (if i < m - 1 then (((m - i).choose 2 : ℕ) : ℚ)⁻¹ else 0) : ℚ) : ℝ) := by
    intro i
    rw [rootMean, integral_rootStretchT]
    have : ∫ h : RankedHistory m, (if E (acc ∪ cladesAlong bs h (m - 1)) then β else 0) *
        twoTaxa bs h i ∂randomJoining m =
        ∫ h : RankedHistory m, β * (((if E (acc ∪ cladesAlong bs h (m - 1)) then 1 else 0) *
          twoQ bs h i : ℚ) : ℝ) ∂randomJoining m := by
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp only [twoTaxa_eq]
      split_ifs <;> simp
    rw [this, integral_const_mul, integral_ratCast]
    split_ifs <;> push_cast <;> ring
  unfold rootA rootLQ
  rw [h1]
  simp only [h2]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The averages entering the second population's step. -/
private def avgP (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (q : ℕ) : ℚ :=
  avgQ m fun h => rootPQ E ((mergeAlong bs h q).length + 1) (mergeAlong bs h q ++ [{3}])
    (insert {3} (acc ∪ cladesAlong bs h q))

private def avgL (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (q : ℕ) : ℚ :=
  avgQ m fun h => rootLQ E ((mergeAlong bs h q).length + 1) (mergeAlong bs h q ++ [{3}])
    (insert {3} (acc ∪ cladesAlong bs h q))

private def avgT (m : ℕ) (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (q i : ℕ) : ℚ :=
  avgQ m fun h => rootPQ E ((mergeAlong bs h q).length + 1) (mergeAlong bs h q ++ [{3}])
    (insert {3} (acc ∪ cladesAlong bs h q)) * twoQ bs h i

private theorem stepA_eq (α β t μ μ₃ : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) :
    stepA t μ m bs acc (fun L C => α * (rootPQ E (L.length + 1) (L ++ [{3}]) (insert {3} C) : ℝ) +
          μ₃ * β * (rootLQ E (L.length + 1) (L ++ [{3}]) (insert {3} C) : ℝ))
        (fun L C => β * (rootPQ E (L.length + 1) (L ++ [{3}]) (insert {3} C) : ℝ)) =
      ∑ q ∈ range m, ((α * (avgP E m bs acc q : ℝ) + μ₃ * β * (avgL E m bs acc q : ℝ)) *
          mergerProb m t q +
        μ * β * ∑ i ∈ range m, (avgT E m bs acc q i : ℝ) * stretchMean m t q i) := by
  unfold stepA
  refine Finset.sum_congr rfl fun q _ => ?_
  beta_reduce
  have e1 : ∫ h : RankedHistory m, (α * (rootPQ E ((mergeAlong bs h q).length + 1)
      (mergeAlong bs h q ++ [{3}]) (insert {3} (acc ∪ cladesAlong bs h q)) : ℝ) +
      μ₃ * β * (rootLQ E ((mergeAlong bs h q).length + 1) (mergeAlong bs h q ++ [{3}])
        (insert {3} (acc ∪ cladesAlong bs h q)) : ℝ)) ∂randomJoining m =
      α * (avgP E m bs acc q : ℝ) + μ₃ * β * (avgL E m bs acc q : ℝ) := by
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const_mul,
      integral_const_mul, integral_ratCast, integral_ratCast]
    rfl
  have e2 : ∀ i, ∫ h : RankedHistory m, β * (rootPQ E ((mergeAlong bs h q).length + 1)
      (mergeAlong bs h q ++ [{3}]) (insert {3} (acc ∪ cladesAlong bs h q)) : ℝ) *
      twoTaxa bs h i ∂randomJoining m = β * (avgT E m bs acc q i : ℝ) := by
    intro i
    simp_rw [twoTaxa_eq, mul_assoc, ← Rat.cast_mul]
    rw [integral_const_mul, integral_ratCast]
    rfl
  rw [e1]
  simp only [e2]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem stepB_eq (β t : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) :
    stepB t m bs acc (fun L C => β * (rootPQ E (L.length + 1) (L ++ [{3}]) (insert {3} C) : ℝ)) =
      β * ∑ q ∈ range m, (avgP E m bs acc q : ℝ) * mergerProb m t q := by
  unfold stepB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  beta_reduce
  rw [integral_const_mul, integral_ratCast]
  unfold avgP
  ring

end Rational

/-! ### The quartet expectation of an event-weighted internal length -/

section Formula

private theorem mergeAlong_zero {m : ℕ} (bs : List (Finset (Fin 4))) (h : RankedHistory m) :
    mergeAlong bs h 0 = bs := by
  simp [mergeAlong]

private theorem cladesAlong_zero {m : ℕ} (bs : List (Finset (Fin 4))) (h : RankedHistory m) :
    cladesAlong bs h 0 = bs.toFinset := by
  simp [cladesAlong, mergeAlong_zero]

private theorem first_merge (h : RankedHistory 2) :
    mergeAlong ([{0}, {1}] : List (Finset (Fin 4))) h 1 = [{0, 1}] := by
  revert h
  decide +kernel

private theorem first_clades (h : RankedHistory 2) :
    insert {2} ({{0}, {1}} ∪ cladesAlong ([{0}, {1}] : List (Finset (Fin 4))) h 1) =
      ({{0}, {1}, {0, 1}, {2}} : Finset (Finset (Fin 4))) := by
  revert h
  decide +kernel

private theorem first_clades_zero (h : RankedHistory 2) :
    insert {2} ({{0}, {1}} ∪ cladesAlong ([{0}, {1}] : List (Finset (Fin 4))) h 0) =
      ({{0}, {1}, {2}} : Finset (Finset (Fin 4))) := by
  rw [cladesAlong_zero]
  decide +kernel

private theorem first_two_zero (h : RankedHistory 2) :
    twoQ ([{0}, {1}] : List (Finset (Fin 4))) h 0 = 0 := by
  revert h
  decide +kernel

private theorem first_two_one (h : RankedHistory 2) :
    twoQ ([{0}, {1}] : List (Finset (Fin 4))) h 1 = 1 := by
  revert h
  decide +kernel

private theorem integral_const_two (c : ℝ) : ∫ _h : RankedHistory 2, c ∂randomJoining 2 = c := by
  simp

variable (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E]

/-- The second population's contribution from the state `X` (`m` lineages `bs`, clusters
`acc`). -/
private def secondA (T₂ μ₂ μ₃ α β : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) : ℝ :=
  ∑ q ∈ range m, ((α * (avgP E m bs acc q : ℝ) + μ₃ * β * (avgL E m bs acc q : ℝ)) *
      mergerProb m T₂ q +
    μ₂ * β * ∑ i ∈ range m, (avgT E m bs acc q i : ℝ) * stretchMean m T₂ q i)

private def secondB (T₂ β : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) : ℝ :=
  β * ∑ q ∈ range m, (avgP E m bs acc q : ℝ) * mergerProb m T₂ q

/-- **The quartet expectation of `α + β · length` on an event `E`**, through the two outcomes
of the first population. -/
private theorem quartetExpectation_formula (T₁ T₂ μ₁ μ₂ μ₃ α β : ℝ) :
    quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
        (fun s => if E s.clusters then α + β * s.internalLength else 0) =
      secondA E T₂ μ₂ μ₃ α β 3 [{0}, {1}, {2}] {{0}, {1}, {2}} * mergerProb 2 T₁ 0 +
        secondA E T₂ μ₂ μ₃ α β 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} * mergerProb 2 T₁ 1 +
        μ₁ * (secondB E T₂ β 3 [{0}, {1}, {2}] {{0}, {1}, {2}} * stretchMean 2 T₁ 0 1 +
          secondB E T₂ β 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} * stretchMean 2 T₁ 1 1) := by
  rw [quartetExpectation_eq T₁ T₂ μ₁ μ₂ μ₃ _ (fun _ C => if E C then α else 0)
    (fun _ C => if E C then β else 0) (fun s => by split_ifs <;> ring)]
  simp only [rootA_eq, rootB_eq, stepA_eq, stepB_eq]
  rw [stepA, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mergeAlong_zero, first_merge, first_clades, first_clades_zero, twoTaxa_eq,
    List.length_cons, List.length_nil, List.cons_append, List.nil_append, Nat.reduceAdd,
    zero_add]
  unfold secondA secondB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, first_two_zero, first_two_one,
    Rat.cast_zero, Rat.cast_one, mul_zero, mul_one, zero_add, integral_const_two]
  ring

end Formula

/-! ### The coefficients for the three splits -/

section Coefficients

private instance decDiscordant : DecidablePred discordant := fun G =>
  inferInstanceAs (Decidable (DisplaysSplit 0 2 G ∨ DisplaysSplit 0 3 G))

private theorem coeff_A_01 :
    avgP (DisplaysSplit 0 1) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 1 ∧
    avgP (DisplaysSplit 0 1) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 1 ∧
    avgL (DisplaysSplit 0 1) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 1 ∧
    avgL (DisplaysSplit 0 1) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 := by
  decide +kernel

private theorem coeff_B_01 :
    avgP (DisplaysSplit 0 1) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 1 / 3 ∧
    avgP (DisplaysSplit 0 1) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 1 / 3 ∧
    avgP (DisplaysSplit 0 1) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 1 / 3 ∧
    avgL (DisplaysSplit 0 1) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 1 / 3 ∧
    avgL (DisplaysSplit 0 1) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 1 / 3 ∧
    avgL (DisplaysSplit 0 1) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 0 := by
  decide +kernel

private theorem coeff_A_02 :
    avgP (DisplaysSplit 0 2) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 0 ∧
    avgP (DisplaysSplit 0 2) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 ∧
    avgL (DisplaysSplit 0 2) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 0 ∧
    avgL (DisplaysSplit 0 2) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 := by
  decide +kernel

private theorem coeff_B_02 :
    avgP (DisplaysSplit 0 2) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 1 / 3 ∧
    avgP (DisplaysSplit 0 2) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 1 / 3 ∧
    avgP (DisplaysSplit 0 2) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 1 / 3 ∧
    avgL (DisplaysSplit 0 2) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 1 / 3 ∧
    avgL (DisplaysSplit 0 2) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 1 / 3 ∧
    avgL (DisplaysSplit 0 2) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 0 := by
  decide +kernel

private theorem coeff_A_03 :
    avgP (DisplaysSplit 0 3) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 0 ∧
    avgP (DisplaysSplit 0 3) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 ∧
    avgL (DisplaysSplit 0 3) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 0 ∧
    avgL (DisplaysSplit 0 3) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 := by
  decide +kernel

private theorem coeff_B_03 :
    avgP (DisplaysSplit 0 3) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 1 / 3 ∧
    avgP (DisplaysSplit 0 3) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 1 / 3 ∧
    avgP (DisplaysSplit 0 3) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 1 / 3 ∧
    avgL (DisplaysSplit 0 3) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 1 / 3 ∧
    avgL (DisplaysSplit 0 3) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 1 / 3 ∧
    avgL (DisplaysSplit 0 3) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 0 := by
  decide +kernel

private theorem coeff_A_disc :
    avgP (discordant) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 0 ∧
    avgP (discordant) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 ∧
    avgL (discordant) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 0 = 0 ∧
    avgL (discordant) 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} 1 = 0 := by
  decide +kernel

private theorem coeff_B_disc :
    avgP (discordant) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 2 / 3 ∧
    avgP (discordant) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 2 / 3 ∧
    avgP (discordant) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 2 / 3 ∧
    avgL (discordant) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 0 = 2 / 3 ∧
    avgL (discordant) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 1 = 2 / 3 ∧
    avgL (discordant) 3 [{0}, {1}, {2}] {{0}, {1}, {2}} 2 = 0 := by
  decide +kernel


private theorem two_B (h : RankedHistory 3) :
    twoQ ([{0}, {1}, {2}] : List (Finset (Fin 4))) h 0 = 0 ∧
      twoQ ([{0}, {1}, {2}] : List (Finset (Fin 4))) h 1 = 1 ∧
      twoQ ([{0}, {1}, {2}] : List (Finset (Fin 4))) h 2 = 0 := by
  revert h
  decide +kernel

private theorem two_A (h : RankedHistory 2) :
    twoQ ([{0, 1}, {2}] : List (Finset (Fin 4))) h 0 = 1 ∧
      twoQ ([{0, 1}, {2}] : List (Finset (Fin 4))) h 1 = 0 := by
  revert h
  decide +kernel

private theorem avgT_of_const (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] {m : ℕ}
    (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4))) (q i : ℕ) (c : ℚ)
    (hc : ∀ h : RankedHistory m, twoQ bs h i = c) :
    avgT E m bs acc q i = avgP E m bs acc q * c := by
  unfold avgT avgP avgQ
  simp only [hc, ← Finset.sum_mul]
  ring

/-- The time weights. -/
private theorem time_two {t : ℝ} (ht : 0 ≤ t) :
    mergerProb 2 t 0 = Real.exp (-t) ∧ mergerProb 2 t 1 = 1 - Real.exp (-t) ∧
      stretchMean 2 t 0 0 = t * Real.exp (-t) ∧
      stretchMean 2 t 1 0 = 1 - Real.exp (-t) - t * Real.exp (-t) ∧
      stretchMean 2 t 0 1 = 0 ∧ stretchMean 2 t 1 1 = t - 1 + Real.exp (-t) :=
  ⟨prob_two_zero ht, prob_two_one ht, stretch_two_zero_zero ht, stretch_two_one_zero ht,
    stretch_two_zero_one t, stretch_two_one_one ht⟩

private theorem time_three {t : ℝ} (ht : 0 ≤ t) :
    mergerProb 3 t 0 = Real.exp (-(3 * t)) ∧
      mergerProb 3 t 1 = 3 / 2 * (Real.exp (-t) - Real.exp (-(3 * t))) ∧
      mergerProb 3 t 2 = 1 - 3 / 2 * Real.exp (-t) + 1 / 2 * Real.exp (-(3 * t)) ∧
      stretchMean 3 t 0 1 = 0 ∧
      stretchMean 3 t 1 1 =
        3 / 2 * t * Real.exp (-t) - 3 / 4 * Real.exp (-t) + 3 / 4 * Real.exp (-(3 * t)) ∧
      stretchMean 3 t 2 1 =
        1 - 3 / 4 * Real.exp (-t) - 1 / 4 * Real.exp (-(3 * t)) - 3 / 2 * t * Real.exp (-t) :=
  ⟨prob_three_zero ht, prob_three_one ht, prob_three_two ht, stretch_three_zero t,
    stretch_three_one ht, stretch_three_two ht⟩

end Coefficients

/-! ### The gene-tree topology law -/

section Topology

private theorem pairMax_mem (s : Finset ℕ) (hs : s.card = 2) : s.max.getD 0 ∈ s := by
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs
  have hmax : ({x, y} : Finset ℕ).max.getD 0 = max x y := by
    rw [Finset.max_insert, Finset.max_singleton, ← WithBot.coe_max]
    rfl
  rw [hmax]
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  · rw [max_eq_left h]
    exact Finset.mem_insert_self x {y}

private theorem mergeAlong_succ {m : ℕ} (bs : List (Finset (Fin 4))) (h : RankedHistory m)
    (t : ℕ) (ht : t < m - 1) :
    mergeAlong bs h (t + 1) =
      mergeBlocks (mergeAlong bs h t) (((h ⟨t, ht⟩).1.map Fin.valEmbedding).min.getD 0)
        (((h ⟨t, ht⟩).1.map Fin.valEmbedding).max.getD 0) := by
  unfold mergeAlong
  have htake : (List.finRange (m - 1)).take (t + 1) =
      (List.finRange (m - 1)).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    have hlen : (List.finRange (m - 1)).length = m - 1 := List.length_finRange
    have hmem : t < (List.finRange (m - 1)).length := by omega
    rw [List.getElem?_eq_getElem hmem]
    have hget : (List.finRange (m - 1))[t] = (⟨t, ht⟩ : Fin (m - 1)) := by
      rw [List.getElem_finRange]
      ext
      simp
    rw [hget]
    simp
  rw [htake, List.foldl_append]
  simp

/-- After `t ≤ m - 1` mergers of `m` lineages, `m - t` lineages remain. -/
private theorem length_mergeAlong {m : ℕ} (bs : List (Finset (Fin 4))) (hbs : bs.length = m)
    (h : RankedHistory m) (t : ℕ) (ht : t ≤ m - 1) : (mergeAlong bs h t).length = m - t := by
  induction t with
  | zero => rw [mergeAlong_zero, hbs, Nat.sub_zero]
  | succ t ih =>
    have hlt : t < m - 1 := by omega
    rw [mergeAlong_succ bs h t hlt]
    have hcard : ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).card = 2 := by
      rw [Finset.card_map, (h ⟨t, hlt⟩).2]
    have hb : ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).max.getD 0 <
        (mergeAlong bs h t).length := by
      rw [ih (by omega)]
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (pairMax_mem _ hcard)
      rw [← hj]
      simp only [Fin.valEmbedding_apply]
      have := j.isLt
      omega
    rw [length_mergeBlocks _ hb, ih (by omega)]
    omega

private theorem stepA_zero (t : ℝ) (m : ℕ) (bs : List (Finset (Fin 4)))
    (acc : Finset (Finset (Fin 4))) (a b : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    stepA t 0 m bs acc a b = ∑ q ∈ range m, (∫ h : RankedHistory m,
      a (mergeAlong bs h q) (acc ∪ cladesAlong bs h q) ∂randomJoining m) * mergerProb m t q := by
  simp [stepA]

private theorem branchStep_congr {t : ℝ} {m : ℕ} {bs : List (Finset (Fin 4))}
    {acc : Finset (Finset (Fin 4))}
    {k k' : ℕ → List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ}
    (hk : ∀ j ∈ Icc 1 m, ∀ h : RankedHistory m,
      k j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j)) =
        k' j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j))) :
    branchStep t m bs acc k = branchStep t m bs acc k' := by
  unfold branchStep
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun h => hk j hj h)

/-- The merger-count law is Tavaré's for two and three lineages. -/
private theorem sum_mergerProb_eq_branchStep {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : m = 2 ∨ m = 3)
    (bs : List (Finset (Fin 4))) (acc : Finset (Finset (Fin 4)))
    (F : List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    ∑ q ∈ range m, (∫ h : RankedHistory m, F (mergeAlong bs h q) (acc ∪ cladesAlong bs h q)
      ∂randomJoining m) * mergerProb m t q = branchStep t m bs acc (fun _ L C => F L C) := by
  unfold branchStep
  rcases hm with rfl | rfl
  · obtain ⟨p0, p1, -⟩ := time_two ht
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by norm_num),
      Finset.sum_range_succ, Finset.sum_range_one, p0, p1, tavareProb_two_one, tavareProb_two_two]
    ring
  · obtain ⟨p0, p1, p2, -⟩ := time_three ht
    rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by norm_num), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, p0, p1, p2, tavareProb_three_one, tavareProb_three_two,
      tavareProb_three_three]
    ring

private theorem topologyProbability_eq (T₁ T₂ : ℝ) (E : Finset (Finset (Fin 4)) → Prop)
    [DecidablePred E] :
    topologyProbability T₁ T₂ E =
      quartetExpectation T₁ T₂ 0 0 0 (fun s => if E s.clusters then 1 else 0) := by
  unfold topologyProbability
  congr 1
  funext s
  congr 1

/-- **The topology law** of the gene tree under `quartetExpectation` is the multispecies
coalescent's on the caterpillar species tree. -/
private theorem topologyProbability_eq_geneTreeProb {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] :
    topologyProbability T₁ T₂ E = geneTreeProb (caterpillar T₂ T₁) E := by
  rw [topologyProbability_eq, quartetExpectation_eq T₁ T₂ 0 0 0 _
    (fun _ C => if E C then 1 else 0) (fun _ _ => 0) (fun s => by simp)]
  rw [stepA_zero]
  refine (sum_mergerProb_eq_branchStep hT₁ (Or.inl rfl) [{0}, {1}] {{0}, {1}}
    (fun L C => stepA T₂ 0 (L.length + 1) (L ++ [{2}]) (insert {2} C)
      (fun L C => rootA 0 (L.length + 1) (L ++ [{3}]) (insert {3} C)
        (fun _ C => if E C then 1 else 0) (fun _ _ => 0))
      (fun L C => rootB (L.length + 1) (L ++ [{3}]) (insert {3} C) (fun _ _ => 0)))).trans ?_
  simp only [geneTreeProb, caterpillar, exitLaw, Nat.reduceAdd]
  rw [show ([{0}] ++ [{1}] : List (Finset (Fin 4))) = [{0}, {1}] from rfl,
    show ({{0}} ∪ {{1}} : Finset (Finset (Fin 4))) = {{0}, {1}} from by decide]
  refine branchStep_congr fun j₁ hj₁ h₁ => ?_
  have hj : 1 ≤ j₁ ∧ j₁ ≤ 2 := by simpa using hj₁
  have hlen : (mergeAlong ([{0}, {1}] : List (Finset (Fin 4))) h₁ (2 - j₁)).length = j₁ := by
    rw [length_mergeAlong (m := 2) ([{0}, {1}] : List (Finset (Fin 4))) rfl h₁ _ (by omega)]
    omega
  rw [hlen, stepA_zero]
  refine (sum_mergerProb_eq_branchStep hT₂ (by omega) _ _
    (fun L C => rootA 0 (L.length + 1) (L ++ [{3}]) (insert {3} C)
      (fun _ C => if E C then 1 else 0) (fun _ _ => 0))).trans ?_
  rw [Finset.insert_eq, Finset.union_comm]
  refine branchStep_congr fun j₂ hj₂ h₂ => ?_
  have hj' : 1 ≤ j₂ ∧ j₂ ≤ j₁ + 1 := by simpa using hj₂
  have hlen₂ : (mergeAlong (mergeAlong ([{0}, {1}] : List (Finset (Fin 4))) h₁ (2 - j₁) ++ [{2}])
      h₂ (j₁ + 1 - j₂)).length = j₂ := by
    rw [length_mergeAlong _ (by rw [List.length_append, hlen]; rfl) h₂ _ (by omega)]
    omega
  rw [hlen₂]
  simp only [rootA, zero_mul, add_zero]
  rw [Finset.insert_eq, Finset.union_comm {{3}}]

end Topology

/-! ### The four events -/

section Values

variable {T₁ T₂ : ℝ}

/-- The probability that the second population, entered by three lineages, merges them all:
`1 - (3/2) e^{-T₂} + (1/2) e^{-3T₂}`. -/
private def splitP (T₂ : ℝ) : ℝ := 1 - 3 / 2 * Real.exp (-T₂) + 1 / 2 * Real.exp (-(3 * T₂))

private theorem avgT_B (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] (q : ℕ) :
    avgT E 3 [{0}, {1}, {2}] {{0}, {1}, {2}} q 0 = 0 ∧
      avgT E 3 [{0}, {1}, {2}] {{0}, {1}, {2}} q 1 = avgP E 3 [{0}, {1}, {2}] {{0}, {1}, {2}} q ∧
      avgT E 3 [{0}, {1}, {2}] {{0}, {1}, {2}} q 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [avgT_of_const E _ _ q 0 0 fun h => (two_B h).1, mul_zero]
  · rw [avgT_of_const E _ _ q 1 1 fun h => (two_B h).2.1, mul_one]
  · rw [avgT_of_const E _ _ q 2 0 fun h => (two_B h).2.2, mul_zero]

private theorem avgT_A (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] (q : ℕ) :
    avgT E 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} q 0 =
        avgP E 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} q ∧
      avgT E 2 [{0, 1}, {2}] {{0}, {1}, {0, 1}, {2}} q 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [avgT_of_const E _ _ q 0 1 fun h => (two_A h).1, mul_one]
  · rw [avgT_of_const E _ _ q 1 0 fun h => (two_A h).2, mul_zero]

private theorem numer_01 (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (μ₁ μ₂ μ₃ : ℝ) :
    quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
        (fun s => if DisplaysSplit 0 1 s.clusters then s.internalLength else 0) =
      μ₁ * (T₁ - 1 + Real.exp (-T₁)) +
        (1 - Real.exp (-T₁)) * (μ₃ * Real.exp (-T₂) + μ₂ * (1 - Real.exp (-T₂))) +
        Real.exp (-T₁) / 3 * (μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂)) := by
  have h := quartetExpectation_formula (DisplaysSplit 0 1) T₁ T₂ μ₁ μ₂ μ₃ 0 1
  simp only [zero_add, one_mul] at h
  rw [h]
  obtain ⟨a0, a1, l0, l1⟩ := coeff_A_01
  obtain ⟨b0, b1, b2, m0, m1, m2⟩ := coeff_B_01
  obtain ⟨p0, p1, -, -, s01, s11⟩ := time_two hT₁
  obtain ⟨q0, q1, r00, r10, -, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, z01, z11, z21⟩ := time_three hT₂
  unfold secondA secondB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, (avgT_B _ _).1,
    (avgT_B _ _).2.1, (avgT_B _ _).2.2, (avgT_A _ _).1, (avgT_A _ _).2, a0, a1, l0, l1, b0, b1,
    b2, m0, m1, m2, p0, p1, s01, s11, q0, q1, r00, r10, w0, w1, w2, z01, z11, z21]
  unfold splitP
  push_cast
  ring

private theorem denom_01 (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    quartetExpectation T₁ T₂ 0 0 0 (fun s => if DisplaysSplit 0 1 s.clusters then 1 else 0) =
      1 - 2 / 3 * Real.exp (-T₁) := by
  have h := quartetExpectation_formula (DisplaysSplit 0 1) T₁ T₂ 0 0 0 1 0
  simp only [zero_mul, add_zero] at h
  rw [h]
  obtain ⟨a0, a1, -, -⟩ := coeff_A_01
  obtain ⟨b0, b1, b2, -, -, -⟩ := coeff_B_01
  obtain ⟨p0, p1, -⟩ := time_two hT₁
  obtain ⟨q0, q1, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, -⟩ := time_three hT₂
  unfold secondA
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a0, a1, b0, b1, b2, p0, p1,
    q0, q1, w0, w1, w2]
  push_cast
  ring

private theorem numer_02 (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (μ₁ μ₂ μ₃ : ℝ) :
    quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
        (fun s => if DisplaysSplit 0 2 s.clusters then s.internalLength else 0) =
      Real.exp (-T₁) / 3 * (μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂)) := by
  have h := quartetExpectation_formula (DisplaysSplit 0 2) T₁ T₂ μ₁ μ₂ μ₃ 0 1
  simp only [zero_add, one_mul] at h
  rw [h]
  obtain ⟨a0, a1, l0, l1⟩ := coeff_A_02
  obtain ⟨b0, b1, b2, m0, m1, m2⟩ := coeff_B_02
  obtain ⟨p0, p1, -, -, s01, s11⟩ := time_two hT₁
  obtain ⟨q0, q1, r00, r10, -, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, z01, z11, z21⟩ := time_three hT₂
  unfold secondA secondB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, (avgT_B _ _).1,
    (avgT_B _ _).2.1, (avgT_B _ _).2.2, (avgT_A _ _).1, (avgT_A _ _).2, a0, a1, l0, l1, b0, b1,
    b2, m0, m1, m2, p0, p1, s01, s11, q0, q1, r00, r10, w0, w1, w2, z01, z11, z21]
  unfold splitP
  push_cast
  ring

private theorem denom_02 (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    quartetExpectation T₁ T₂ 0 0 0 (fun s => if DisplaysSplit 0 2 s.clusters then 1 else 0) =
      Real.exp (-T₁) / 3 := by
  have h := quartetExpectation_formula (DisplaysSplit 0 2) T₁ T₂ 0 0 0 1 0
  simp only [zero_mul, add_zero] at h
  rw [h]
  obtain ⟨a0, a1, -, -⟩ := coeff_A_02
  obtain ⟨b0, b1, b2, -, -, -⟩ := coeff_B_02
  obtain ⟨p0, p1, -⟩ := time_two hT₁
  obtain ⟨q0, q1, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, -⟩ := time_three hT₂
  unfold secondA
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a0, a1, b0, b1, b2, p0, p1,
    q0, q1, w0, w1, w2]
  push_cast
  ring

private theorem numer_03 (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (μ₁ μ₂ μ₃ : ℝ) :
    quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
        (fun s => if DisplaysSplit 0 3 s.clusters then s.internalLength else 0) =
      Real.exp (-T₁) / 3 * (μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂)) := by
  have h := quartetExpectation_formula (DisplaysSplit 0 3) T₁ T₂ μ₁ μ₂ μ₃ 0 1
  simp only [zero_add, one_mul] at h
  rw [h]
  obtain ⟨a0, a1, l0, l1⟩ := coeff_A_03
  obtain ⟨b0, b1, b2, m0, m1, m2⟩ := coeff_B_03
  obtain ⟨p0, p1, -, -, s01, s11⟩ := time_two hT₁
  obtain ⟨q0, q1, r00, r10, -, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, z01, z11, z21⟩ := time_three hT₂
  unfold secondA secondB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, (avgT_B _ _).1,
    (avgT_B _ _).2.1, (avgT_B _ _).2.2, (avgT_A _ _).1, (avgT_A _ _).2, a0, a1, l0, l1, b0, b1,
    b2, m0, m1, m2, p0, p1, s01, s11, q0, q1, r00, r10, w0, w1, w2, z01, z11, z21]
  unfold splitP
  push_cast
  ring

private theorem denom_03 (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    quartetExpectation T₁ T₂ 0 0 0 (fun s => if DisplaysSplit 0 3 s.clusters then 1 else 0) =
      Real.exp (-T₁) / 3 := by
  have h := quartetExpectation_formula (DisplaysSplit 0 3) T₁ T₂ 0 0 0 1 0
  simp only [zero_mul, add_zero] at h
  rw [h]
  obtain ⟨a0, a1, -, -⟩ := coeff_A_03
  obtain ⟨b0, b1, b2, -, -, -⟩ := coeff_B_03
  obtain ⟨p0, p1, -⟩ := time_two hT₁
  obtain ⟨q0, q1, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, -⟩ := time_three hT₂
  unfold secondA
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a0, a1, b0, b1, b2, p0, p1,
    q0, q1, w0, w1, w2]
  push_cast
  ring

private theorem numer_disc (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (μ₁ μ₂ μ₃ : ℝ) :
    quartetExpectation T₁ T₂ μ₁ μ₂ μ₃
        (fun s => if discordant s.clusters then s.internalLength else 0) =
      2 * Real.exp (-T₁) / 3 * (μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂)) := by
  have h := quartetExpectation_formula (discordant) T₁ T₂ μ₁ μ₂ μ₃ 0 1
  simp only [zero_add, one_mul] at h
  rw [h]
  obtain ⟨a0, a1, l0, l1⟩ := coeff_A_disc
  obtain ⟨b0, b1, b2, m0, m1, m2⟩ := coeff_B_disc
  obtain ⟨p0, p1, -, -, s01, s11⟩ := time_two hT₁
  obtain ⟨q0, q1, r00, r10, -, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, z01, z11, z21⟩ := time_three hT₂
  unfold secondA secondB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, (avgT_B _ _).1,
    (avgT_B _ _).2.1, (avgT_B _ _).2.2, (avgT_A _ _).1, (avgT_A _ _).2, a0, a1, l0, l1, b0, b1,
    b2, m0, m1, m2, p0, p1, s01, s11, q0, q1, r00, r10, w0, w1, w2, z01, z11, z21]
  unfold splitP
  push_cast
  ring

private theorem denom_disc (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    quartetExpectation T₁ T₂ 0 0 0 (fun s => if discordant s.clusters then 1 else 0) =
      2 * Real.exp (-T₁) / 3 := by
  have h := quartetExpectation_formula (discordant) T₁ T₂ 0 0 0 1 0
  simp only [zero_mul, add_zero] at h
  rw [h]
  obtain ⟨a0, a1, -, -⟩ := coeff_A_disc
  obtain ⟨b0, b1, b2, -, -, -⟩ := coeff_B_disc
  obtain ⟨p0, p1, -⟩ := time_two hT₁
  obtain ⟨q0, q1, -⟩ := time_two hT₂
  obtain ⟨w0, w1, w2, -⟩ := time_three hT₂
  unfold secondA
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a0, a1, b0, b1, b2, p0, p1,
    q0, q1, w0, w1, w2]
  push_cast
  ring

private theorem conditionalInternalMean_eq (T₁ T₂ μ₁ μ₂ μ₃ : ℝ)
    (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] :
    conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ E =
      quartetExpectation T₁ T₂ μ₁ μ₂ μ₃ (fun s => if E s.clusters then s.internalLength else 0) /
        quartetExpectation T₁ T₂ 0 0 0 (fun s => if E s.clusters then 1 else 0) := by
  rw [← topologyProbability_eq]
  unfold conditionalInternalMean
  congr 2
  funext s
  congr 1

/-- The common conditional mean of the discordant splits. -/
private theorem conditionalInternalMean_discordant (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (μ₁ μ₂ μ₃ : ℝ) :
    conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant =
        μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂) ∧
      conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 2) =
        μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂) ∧
      conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 3) =
        μ₂ * splitP T₂ + μ₃ * (1 - splitP T₂) := by
  have ha : Real.exp (-T₁) ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [conditionalInternalMean_eq, numer_disc hT₁ hT₂, denom_disc hT₁ hT₂]
    field_simp
  · rw [conditionalInternalMean_eq, numer_02 hT₁ hT₂, denom_02 hT₁ hT₂]
    field_simp
  · rw [conditionalInternalMean_eq, numer_03 hT₁ hT₂, denom_03 hT₁ hT₂]
    field_simp

/-- **The closed form** (Tabatabaee et al. 2023, Theorem 1, Equation (1)). -/
private theorem internalDifference_closed (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (μ₁ μ₂ μ₃ : ℝ) :
    internalDifference T₁ T₂ μ₁ μ₂ μ₃ =
      (3 * (Real.exp (-T₂) - Real.exp (-(3 * T₂))) * (1 - Real.exp (-T₁)) * (μ₂ - μ₃) +
        6 * μ₁ * (Real.exp (-T₁) - 1 + T₁)) / (2 * (3 - 2 * Real.exp (-T₁))) := by
  have ha1 : Real.exp (-T₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hD : 3 - 2 * Real.exp (-T₁) ≠ 0 := by linarith
  have hD' : 1 - 2 / 3 * Real.exp (-T₁) ≠ 0 := by linarith
  unfold internalDifference
  rw [(conditionalInternalMean_discordant hT₁ hT₂ μ₁ μ₂ μ₃).1, conditionalInternalMean_eq,
    numer_01 hT₁ hT₂, denom_01 hT₁ hT₂]
  unfold splitP
  generalize Real.exp (-T₁) = a at hD hD' ⊢
  generalize Real.exp (-T₂) = b
  generalize Real.exp (-(3 * T₂)) = c
  rw [div_sub' hD', div_eq_div_iff hD' (mul_ne_zero two_ne_zero hD)]
  ring

end Values

/-- **Matching-minus-discordant quartet internal length**, including its three focal-branch
limits and the local-clock estimator. All CU lengths and substitution rates are nonnegative.
Expectations are conditional on the unrooted split, pooling the two
discordant splits; by symmetry either discordant split has the same mean.

Here CU time uses effective gene-copy population size: the page's haploid `N` is the
coalescent modules' `M = 2N` for diploid individuals. Thus `T = τ / N`, `μ = ν N`, and
`t = μ T`, with pair-merger rate one and no additional factor of two.

The normalized identity concerns population expectations. Observed sample means are inputs
to the approximate estimator, not asserted to equal their population values. Its root is
nonnegative for `δ ≥ 0`, and strictly positive exactly for `δ > 0`; a negative observed
difference receives an arbitrary specified positive fallback.

The proof does not use the hypotheses that μ₁, μ₂ and μ₃ are nonnegative; the statement
keeps them as part of the model.

Source: Y. Tabatabaee, C. Zhang, T. Warnow and S. Mirarab, "Phylogenomic branch length
estimation using quartets", Bioinformatics 39 (Supplement 1) (2023), i185–i193,
Sections 2.1–2.3, Theorem 1 and Equations (1), (5)–(7),
https://doi.org/10.1093/bioinformatics/btad221. -/
theorem internalDifference_eq (T₁ T₂ μ₁ μ₂ μ₃ : ℝ)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (_hμ₁ : 0 ≤ μ₁) (_hμ₂ : 0 ≤ μ₂) (_hμ₃ : 0 ≤ μ₃) :
    let focal := 3 * μ₁ * (T₁ + Real.exp (-T₁) - 1) / (3 - 2 * Real.exp (-T₁))
    (∀ (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E],
      topologyProbability T₁ T₂ E = geneTreeProb (caterpillar T₂ T₁) E) ∧
    (conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 2) =
      conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant ∧
      conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ (DisplaysSplit 0 3) =
        conditionalInternalMean T₁ T₂ μ₁ μ₂ μ₃ discordant) ∧
    internalDifference T₁ T₂ μ₁ μ₂ μ₃ =
      (3 * (Real.exp (-T₂) - Real.exp (-(3 * T₂))) * (1 - Real.exp (-T₁)) * (μ₂ - μ₃) +
        6 * μ₁ * (Real.exp (-T₁) - 1 + T₁)) / (2 * (3 - 2 * Real.exp (-T₁))) ∧
    Tendsto (fun u => internalDifference T₁ u μ₁ μ₂ μ₃) atTop (𝓝 focal) ∧
    Tendsto (fun u => internalDifference T₁ u μ₁ μ₂ μ₃)
      (𝓝[Set.Ici 0] 0) (𝓝 focal) ∧
    Tendsto (fun r => internalDifference T₁ T₂ μ₁ r μ₃)
      (𝓝[Set.Ici 0] μ₃) (𝓝 focal) ∧
    internalDifference T₁ 0 μ₁ μ₂ μ₃ = focal ∧
    internalDifference T₁ T₂ μ₁ μ₃ μ₃ = focal ∧
    conditionalInternalMean T₁ T₂ μ₁ μ₁ μ₁ discordant = μ₁ ∧
    (0 < μ₁ → internalDifference T₁ T₂ μ₁ μ₁ μ₁ /
      conditionalInternalMean T₁ T₂ μ₁ μ₁ μ₁ discordant =
        3 * (T₁ + Real.exp (-T₁) - 1) / (3 - 2 * Real.exp (-T₁))) ∧
    (∀ δ T : ℝ, 0 ≤ T →
      (δ = 3 * (T + 1 / (1 + T) - 1) / (3 - 2 / (1 + T)) ↔
        δ * (1 + 3 * T) = 3 * T ^ 2)) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      0 ≤ estimatedCU δ ∧ (0 < estimatedCU δ ↔ 0 < δ) ∧
        ∀ T : ℝ, 0 ≤ T → (δ * (1 + 3 * T) = 3 * T ^ 2 ↔ T = estimatedCU δ)) ∧
    (∀ observedDifference observedDiscordant ε : ℝ,
      0 < observedDiscordant → 0 < ε →
      let δ := observedDifference / observedDiscordant
      (δ < 0 → estimatedSU observedDifference observedDiscordant ε = ε ∧
        0 < estimatedSU observedDifference observedDiscordant ε) ∧
      (0 ≤ δ → estimatedSU observedDifference observedDiscordant ε =
        observedDiscordant * estimatedCU δ)) := by
  intro focal
  have ha0 : 0 < Real.exp (-T₁) := Real.exp_pos _
  have ha1 : Real.exp (-T₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hD : 3 - 2 * Real.exp (-T₁) ≠ 0 := by linarith
  -- the closed form as a function of the second length and of the second rate
  set g : ℝ → ℝ → ℝ := fun u r =>
    (3 * (Real.exp (-u) - Real.exp (-(3 * u))) * (1 - Real.exp (-T₁)) * (r - μ₃) +
      6 * μ₁ * (Real.exp (-T₁) - 1 + T₁)) / (2 * (3 - 2 * Real.exp (-T₁))) with hg
  have hclosed : ∀ u r, 0 ≤ u → internalDifference T₁ u μ₁ r μ₃ = g u r :=
    fun u r hu => internalDifference_closed hT₁ hu μ₁ r μ₃
  have hfocal : ∀ u, g u μ₃ = focal := by
    intro u
    simp only [hg, focal, sub_self, mul_zero, zero_add]
    field_simp
    ring
  have hfocal0 : ∀ r, g 0 r = focal := by
    intro r
    simp only [hg, focal, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_mul, zero_add]
    field_simp
    ring
  have hcont : Continuous fun p : ℝ × ℝ => g p.1 p.2 := by
    simp only [hg]
    fun_prop
  refine ⟨fun E _ => topologyProbability_eq_geneTreeProb hT₁ hT₂ E,
    ⟨?_, ?_⟩, internalDifference_closed hT₁ hT₂ μ₁ μ₂ μ₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := conditionalInternalMean_discordant hT₁ hT₂ μ₁ μ₂ μ₃
    rw [h1, h2]
  · obtain ⟨h1, -, h3⟩ := conditionalInternalMean_discordant hT₁ hT₂ μ₁ μ₂ μ₃
    rw [h1, h3]
  · -- the second internal branch becomes long
    have hlim : Tendsto (fun u => g u μ₂) atTop (𝓝 focal) := by
      have he1 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have he3 : Tendsto (fun u : ℝ => Real.exp (-(3 * u))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
      have h := ((((he1.sub he3).const_mul 3).mul_const (1 - Real.exp (-T₁))).mul_const
        (μ₂ - μ₃)).add_const (6 * μ₁ * (Real.exp (-T₁) - 1 + T₁))
      have h' := h.div_const (2 * (3 - 2 * Real.exp (-T₁)))
      convert h' using 2
      rw [← hfocal0 μ₂]
      simp only [hg, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_mul, zero_add]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    exact (hclosed u μ₂ hu).symm
  · -- the second internal branch becomes short
    have hlim : Tendsto (fun u => g u μ₂) (𝓝[Set.Ici 0] 0) (𝓝 focal) := by
      rw [← hfocal0 μ₂]
      exact ((hcont.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hclosed u μ₂ hu).symm
  · -- the two rates above the focal branch become equal
    have hlim : Tendsto (fun r => g T₂ r) (𝓝[Set.Ici 0] μ₃) (𝓝 focal) := by
      rw [← hfocal T₂]
      exact ((hcont.comp (continuous_const.prodMk continuous_id)).tendsto μ₃).mono_left
        nhdsWithin_le_nhds
    refine hlim.congr' (Eventually.of_forall fun r => ?_)
    exact (hclosed T₂ r hT₂).symm
  · rw [hclosed 0 μ₂ le_rfl, hfocal0]
  · rw [hclosed T₂ μ₃ hT₂, hfocal]
  · rw [(conditionalInternalMean_discordant hT₁ hT₂ μ₁ μ₁ μ₁).1]
    ring
  · intro hμ
    rw [(conditionalInternalMean_discordant hT₁ hT₂ μ₁ μ₁ μ₁).1,
      internalDifference_closed hT₁ hT₂ μ₁ μ₁ μ₁]
    have hμ' : μ₁ * splitP T₂ + μ₁ * (1 - splitP T₂) = μ₁ := by ring
    rw [hμ']
    field_simp
    ring
  · -- the first-order approximation of the ratio
    intro δ T hT
    have h1 : (1 + T) ≠ 0 := by linarith
    have h2 : 0 < 1 + 3 * T := by linarith
    have hden : 3 - 2 / (1 + T) = (1 + 3 * T) / (1 + T) := by
      field_simp
      ring
    have hnum : T + 1 / (1 + T) - 1 = T ^ 2 / (1 + T) := by
      field_simp
      ring
    rw [hden, hnum]
    rw [show 3 * (T ^ 2 / (1 + T)) / ((1 + 3 * T) / (1 + T)) = 3 * T ^ 2 / (1 + 3 * T) by
      field_simp]
    rw [eq_div_iff h2.ne']
  · -- the estimator
    intro δ hδ
    have hs0 : 0 ≤ Real.sqrt (3 * δ * (3 * δ + 4)) := Real.sqrt_nonneg _
    have hs2 : Real.sqrt (3 * δ * (3 * δ + 4)) ^ 2 = 3 * δ * (3 * δ + 4) :=
      Real.sq_sqrt (by positivity)
    have hs3 : 3 * δ ≤ Real.sqrt (3 * δ * (3 * δ + 4)) := by
      nlinarith [sq_nonneg (Real.sqrt (3 * δ * (3 * δ + 4)) - 3 * δ)]
    refine ⟨?_, ?_, ?_⟩
    · unfold estimatedCU
      positivity
    · unfold estimatedCU
      constructor
      · intro h
        by_contra hc
        have hδ0 : δ = 0 := le_antisymm (not_lt.mp hc) hδ
        rw [hδ0] at h
        simp at h
      · intro h
        positivity
    · intro T hT
      unfold estimatedCU
      set s := Real.sqrt (3 * δ * (3 * δ + 4)) with hs
      constructor
      · intro h
        have hq : (6 * T - 3 * δ - s) * (6 * T - 3 * δ + s) = 0 := by nlinarith
        rcases mul_eq_zero.mp hq with h' | h'
        · linarith
        · -- the other root is not positive
          have hT0 : T = 0 := by nlinarith
          have hδ0 : δ = 0 := by
            rw [hT0] at h
            nlinarith
          rw [hT0, hδ0]
          simp [hs, hδ0]
      · intro h
        rw [h]
        nlinarith
  · -- the fallback
    intro observedDifference observedDiscordant ε hobs hε
    simp only
    refine ⟨fun hδ => ?_, fun hδ => ?_⟩
    · unfold estimatedSU
      exact ⟨ite_eq_left hδ, by rw [ite_eq_left hδ]; exact hε⟩
    · unfold estimatedSU
      exact ite_eq_right (not_lt.mpr hδ)

end

end WantedExt.Biology.QuartetInternalLengthWanted

end
