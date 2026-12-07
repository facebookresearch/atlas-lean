/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequential regional vaccination and infections during a campaign

A population is divided into `K` regions of equal size, each a fraction `1 / K` of it, and is
vaccinated with total capacity `v` (a fraction of the whole population per unit time), enough to
bring the whole population to the target coverage `v T` in time `T`. A schedule gives region `k`
the vaccination rate `rate k t` at time `t`, a fraction of that region's population per unit
time, and the region's coverage at time `t` is `∫ s in 0..t, rate k s`. Two schedules are
compared:

* uniform: every region is vaccinated at rate `v` for `t ∈ Icc 0 T`;
* sequential: region `k` is vaccinated at rate `K v` for `t ∈ Icc t_{k-1} t_k`, where
  `t_k = k T / K`, and not at all otherwise.

For `K ≥ 1` and `v, T > 0`, the population-weighted rate `(1 / K) ∑_{k=1}^K v_k(t)` at which the
whole population is vaccinated is at most `v` at every time `t`, except, under the sequential
schedule, at the `K - 1` switching instants `t_k` with `0 < k < K`: the intervals are closed, so
regions `k` and `k + 1` are both vaccinated there, at the weighted rate `2 v` together. The
capacity is therefore stated over time windows.

Adaptive social distancing keeps each region's wild-type infections at the constant rate `h` (a
fraction of the region's population per unit time) until its coverage reaches the target `v T`,
where it reaches herd immunity, and they stop from then on. Infection between regions is
neglected: the model has no coupling term. The infections during the campaign are
`(1 / K) ∑_{k=1}^K ∫_0^T` of the regions' streams, a fraction of the whole population.

## Main definitions

* `uniformRate v T` and `sequentialRate K v T`: the two vaccination schedules.
* `coverage rate k t`: the cumulative vaccination of region `k` by time `t`.
* `infectionStream h p rate k t`: rate `h` while region `k`'s coverage is below `p`, then `0`.
* `campaignInfections K T h p rate`: the population-weighted infections over `[0, T]`.

## Main result

* `campaignInfections_sequential_uniform`: let `K ≥ 1`, `v > 0`, `T > 0` and `p = v T`. Under
  either schedule at most a fraction `v (b - a)` of the population is vaccinated in any time
  window `a ≤ b`; region `k ∈ {1, …, K}` first reaches the coverage `p` at time `T` under the
  uniform schedule and at time `k T / K` under the sequential one; under either schedule the
  first time at which every region has reached `p` is `T`; the campaign infections are `h T`
  under the uniform schedule and `h T (1 / K) ∑_{k=1}^K k / K = h T (K + 1) / (2 K)` under the
  sequential one; and `(K + 1) / (2 K)` is strictly decreasing for `K ≥ 1` and tends to `1 / 2`.

## Proof sketch

The integral of a constant `c` over the part of `[a, b]` inside `[α, β]` is `c` times the
difference of the projections of `b` and `a` onto `[α, β]`. So, for `T ≥ 0`, region `k`'s
coverage is `v max(0, min(t, T))` under the uniform schedule and
`K v (max(t_{k-1}, min(t, t_k)) - t_{k-1})` (for `k ≥ 1`) under the sequential one. For `K ≥ 1`
and `v, T > 0` it is below `v T` exactly before `T`, respectively `t_k`, so the region
contributes `h T`, respectively `h k T / K`, and `∑_{k=1}^K k = K (K + 1) / 2`. For the
capacity, the projections onto the `K` consecutive intervals `[t_{k-1}, t_k]` add up to the
projection onto `[0, T]`, and a projection onto an interval is a contraction.

## References

* X. Zhang, G. Lobinska, M. Feldman, E. Dekel, M. A. Nowak, Y. Pilpel, Y. Pauzner, B. Barzel
  and A. Pauzner, *A spatial vaccination strategy to reduce the risk of vaccine-resistant
  variants*, PLoS Computational Biology 18 (2022) e1010391, Section 2A ("Reducing the total
  number of infections", Fig. 4) and Section 3 ("SIR model with regions and mutations").
-/

@[expose] public section

open Filter Finset MeasureTheory Topology

namespace Domains.Biology.Epidemiology.SequentialRegionalVaccination

/-! ### The model -/

/-- **Uniform regional vaccination schedule.** Every region `k` is vaccinated at rate `v` (a
fraction of the region's population per unit time) for `t ∈ Icc 0 T`, and not at all otherwise:
`uniformRate v T k t` is `v` if `0 ≤ t ≤ T` and `0` otherwise.

Source: X. Zhang et al. (2022), Section 3 ("SIR model with regions and mutations"): under
uniform vaccination `v_k(t) = v`, a proportion `v` of every region's population per unit of
time (an infection cycle there); Section 2 (opening): the campaign lasts one year, the vaccine's
rollout and production rates making "it possible to vaccinate the population within one
additional year". -/
noncomputable def uniformRate (v T : ℝ) : ℕ → ℝ → ℝ :=
  fun _ t => (Set.Icc 0 T).indicator (fun _ => v) t

/-- **Sequential regional vaccination schedule.** With `K` regions, region `k` is vaccinated at
rate `K v` (a fraction of the region's population per unit time) for
`t ∈ Icc ((k - 1) T / K) (k T / K)`, and not at all otherwise: `sequentialRate K v T k t` is
`K v` if `(k - 1) T / K ≤ t ≤ k T / K` and `0` otherwise. So the switching times are
`t_k = k T / K`, and for `T ≥ 0` the regions are vaccinated one after another in rounds of equal
length `T / K`. The regions are `k = 1, …, K`, and the intervals are closed. A division by
`K = 0` follows Lean's convention `x / 0 = 0`.

Source: X. Zhang et al. (2022), Section 3 ("SIR model with regions and mutations"): under spatial
vaccination `v_k(t) = v K` for `t_{k-1} ≤ t ≤ t_k`, and `v_k(t) = 0` otherwise; Section 1
("Illustrative example"): three regions vaccinated in three rounds of four months each instead
of one year. -/
noncomputable def sequentialRate (K : ℕ) (v T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Set.Icc (((k : ℝ) - 1) * T / K) (k * T / K)).indicator (fun _ => (K : ℝ) * v) t

/-- **Vaccine coverage of a region under a regional vaccination schedule.** For a schedule
`rate`, which gives region `k` the vaccination rate `rate k s` at time `s` (a fraction of the
region's population per unit time), the coverage of region `k` at time `t` is its cumulative
vaccination since the campaign starts at time `0`: `coverage rate k t = ∫ s in 0..t, rate k s`.
The interval integral is oriented (`∫ s in 0..t = -∫ s in t..0`), and it is `0` when `rate k`
is not interval integrable between `0` and `t`.

Source: X. Zhang et al. (2022), Section 3 ("SIR model with regions and mutations"), equations
W5 and W6: the vaccinated fractions of region `k` grow at the total rate `v_k(t)`. -/
noncomputable def coverage (rate : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, rate k s

/-- **Infection stream of a region during a regional vaccination campaign.** Under the schedule
`rate`, region `k`'s wild-type infections arrive at the constant rate `h` (a fraction of the
region's population per unit time) while its coverage is below the target coverage `p`, at
which it reaches herd immunity, and stop once its coverage reaches `p`:
`infectionStream h p rate k t` is `h` if `coverage rate k t < p` and `0` otherwise. The stream
of region `k` depends on its own coverage only: there is no infection between regions.

Source: X. Zhang et al. (2022), Section 2 (opening): adaptive social distancing keeps the rate
of new infections of each region constant until the region reaches herd immunity; Section 2A
("Reducing the total number of infections"): the stream of infections of a region that reaches
herd immunity ceases; Section 3: the rate `h` is a proportion of each region's population per
unit time. Taking the target coverage `p` as the level of herd immunity and leaving out
infection between regions are original to this formalization. -/
noncomputable def infectionStream (h p : ℝ) (rate : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if coverage rate k t < p then h else 0

/-- **Infections during a regional vaccination campaign.** With `K` regions of equal size, each a
fraction `1 / K` of the population, the infections during the campaign `[0, T]` under the
schedule `rate`, as a fraction of the whole population, are
`campaignInfections K T h p rate = (1 / K) ∑_{k=1}^K ∫ t in 0..T, infectionStream h p rate k t`.
Lean's conventions apply: `1 / 0 = 0`, and the integral of a function that is not interval
integrable is `0`.

Source: X. Zhang et al. (2022), Section 2A ("Reducing the total number of infections"): the
total number of wild-type infections during the vaccination campaign; Section 3: `K` identical
regions. -/
noncomputable def campaignInfections (K : ℕ) (T h p : ℝ) (rate : ℕ → ℝ → ℝ) : ℝ :=
  1 / (K : ℝ) * ∑ k ∈ Icc 1 K, ∫ t in (0 : ℝ)..T, infectionStream h p rate k t

/-! ### Integrals of piecewise constant functions -/

-- The integral of `c` over the part of `[a, b]` in `[α, β]`: `c` times the difference of the
-- projections of `b` and `a` onto `[α, β]`.
private lemma integral_indicator_Icc {α β : ℝ} (hαβ : α ≤ β) (c a b : ℝ) :
    ∫ s in a..b, (Set.Icc α β).indicator (fun _ => c) s =
      c * (max α (min b β) - max α (min a β)) := by
  wlog hab : a ≤ b generalizing a b with H
  · rw [intervalIntegral.integral_symm, H b a (le_of_not_ge hab)]
    ring
  have hae : (Set.Icc α β ∩ Set.Ioc a b : Set ℝ) =ᵐ[volume] (Set.Ioc α β ∩ Set.Ioc a b : Set ℝ) :=
    (Ioc_ae_eq_Icc (μ := volume)).symm.inter Filter.EventuallyEqSet.rfl
  rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, setIntegral_const, smul_eq_mul,
    measureReal_congr hae, Set.Ioc_inter_Ioc, Real.volume_real_Ioc, mul_comm]
  congr 1
  simp only [max_def, min_def]
  split_ifs <;> linarith

-- `∫_0^T (if t < τ then h else 0) dt = h τ` for `0 ≤ τ ≤ T`.
private lemma integral_ite_lt {τ T : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ T) (h : ℝ) :
    ∫ t in (0 : ℝ)..T, (if t < τ then h else 0) = h * τ := by
  have e : (fun t : ℝ => if t < τ then h else 0) = (Set.Iio τ).indicator (fun _ => h) := by
    ext t
    simp [Set.indicator_apply]
  have hinter : Set.Iio τ ∩ Set.Ioc 0 T = Set.Ioo 0 τ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.le.trans hτ⟩
  rw [e, intervalIntegral.integral_of_le (h0.trans hτ), integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, setIntegral_const, smul_eq_mul, hinter,
    Real.volume_real_Ioo_of_le h0, sub_zero, mul_comm]

-- The projection onto `[0, T]` is a contraction (`Set.abs_projIcc_sub_projIcc`).
private lemma clamp_sub_le {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) :
    max 0 (min b T) - max 0 (min a T) ≤ b - a := by
  have h := Set.abs_projIcc_sub_projIcc hT (c := b) (d := a)
  rw [Set.coe_projIcc, Set.coe_projIcc, min_comm T b, min_comm T a,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact (le_abs_self _).trans h

-- The projections onto the consecutive intervals `[(k - 1) δ, k δ]`, `k = 1, …, n`, measured
-- from their left ends, add up to the projection onto `[0, n δ]`.
private lemma sum_clamp {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (max (((k : ℝ) - 1) * δ) (min y (k * δ)) - ((k : ℝ) - 1) * δ) =
      max 0 (min y (n * δ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : 0 ≤ (n : ℝ) * δ := by positivity
    have h2 : ((n : ℝ) + 1) * δ = n * δ + δ := by ring
    push_cast
    rw [add_sub_cancel_right, h2]
    simp only [max_def, min_def]
    split_ifs <;> linarith

-- `∑_{k=1}^K k = K (K + 1) / 2`, from Gauss' formula `Finset.sum_range_id_mul_two`.
private lemma sum_Icc_natCast (K : ℕ) : ∑ k ∈ Icc 1 K, (k : ℝ) = K * (K + 1) / 2 := by
  have h := Finset.sum_range_id_mul_two (K + 1)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)] at h
  simp only [zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc,
    Nat.add_sub_cancel] at h
  have h' : ((∑ k ∈ Icc 1 K, k : ℕ) : ℝ) * 2 = ((K + 1) * K : ℕ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-! ### Coverage and infection streams under the two schedules -/

-- Under the uniform schedule with `T ≥ 0`, the coverage of every region at time `t` is
-- `v max(0, min(t, T))`.
theorem coverage_uniformRate {v T : ℝ} (hT : 0 ≤ T) (k : ℕ) (t : ℝ) :
    coverage (uniformRate v T) k t = v * max 0 (min t T) := by
  simp only [coverage, uniformRate]
  rw [integral_indicator_Icc hT, min_eq_left hT, max_self, sub_zero]

-- Under the sequential schedule with `T ≥ 0`, the coverage of region `k ≥ 1` at time `t` is
-- `K v (max(t_{k-1}, min(t, t_k)) - t_{k-1})`, where `t_k = k T / K`.
theorem coverage_sequentialRate {K : ℕ} {v T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    coverage (sequentialRate K v T) k t =
      K * v * (max (((k : ℝ) - 1) * T / K) (min t (k * T / K)) - ((k : ℝ) - 1) * T / K) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ ((k : ℝ) - 1) * T / K := by
    apply div_nonneg (mul_nonneg (by linarith) hT) (Nat.cast_nonneg K)
  have hle : ((k : ℝ) - 1) * T / K ≤ k * T / K := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
    nlinarith
  simp only [coverage, sequentialRate]
  rw [integral_indicator_Icc hle, max_eq_left ((min_le_left 0 _).trans h0)]

-- Under the uniform schedule (`v, T > 0`), a region's coverage is below `v T` exactly before `T`.
private lemma coverage_uniformRate_lt_iff {v T : ℝ} (hv : 0 < v) (hT : 0 < T) (k : ℕ) (t : ℝ) :
    coverage (uniformRate v T) k t < v * T ↔ t < T := by
  rw [coverage_uniformRate hT.le, mul_lt_mul_iff_of_pos_left hv]
  constructor
  · intro h1
    by_contra h2
    rw [not_lt] at h2
    rw [min_eq_right h2, max_eq_right hT.le] at h1
    exact lt_irrefl _ h1
  · intro h1
    rw [min_eq_left h1.le]
    exact max_lt hT h1

-- Under the sequential schedule (`K ≥ 1`, `v, T > 0`), the coverage of region `k ≥ 1` is below
-- `v T` exactly before `t_k = k T / K`.
private lemma coverage_sequentialRate_lt_iff {K : ℕ} {v T : ℝ} (hK : 0 < K) (hv : 0 < v)
    (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    coverage (sequentialRate K v T) k t < v * T ↔ t < k * T / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlt : ((k : ℝ) - 1) * T / K < k * T / K := by
    apply div_lt_div_of_pos_right _ hK'
    nlinarith
  have hvT : v * T = K * v * (k * T / K - ((k : ℝ) - 1) * T / K) := by
    field_simp
    ring
  rw [coverage_sequentialRate hT.le hk, hvT, mul_lt_mul_iff_of_pos_left (by positivity),
    sub_lt_sub_iff_right]
  constructor
  · intro h1
    by_contra h2
    rw [not_lt] at h2
    rw [min_eq_right h2, max_eq_right hlt.le] at h1
    exact lt_irrefl _ h1
  · intro h1
    rw [min_eq_left h1.le]
    exact max_lt hlt h1

-- Under the uniform schedule (`v, T > 0`) with target `v T`, every region is infected exactly
-- before `T`.
theorem infectionStream_uniformRate {v T : ℝ} (hv : 0 < v) (hT : 0 < T) (h : ℝ) (k : ℕ)
    (t : ℝ) : infectionStream h (v * T) (uniformRate v T) k t = if t < T then h else 0 := by
  simp only [infectionStream, coverage_uniformRate_lt_iff hv hT]

-- Under the sequential schedule (`K ≥ 1`, `v, T > 0`) with target `v T`, region `k ≥ 1` is
-- infected exactly before `t_k = k T / K`.
theorem infectionStream_sequentialRate {K : ℕ} {v T : ℝ} (hK : 0 < K) (hv : 0 < v) (hT : 0 < T)
    (h : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    infectionStream h (v * T) (sequentialRate K v T) k t = if t < k * T / K then h else 0 := by
  simp only [infectionStream, coverage_sequentialRate_lt_iff hK hv hT hk]

-- If `f t < p` holds exactly for `t < τ`, then `τ` is the first time with `p ≤ f t`.
private lemma isLeast_of_lt_iff {f : ℝ → ℝ} {p τ : ℝ} (H : ∀ t, f t < p ↔ t < τ) :
    IsLeast {t | p ≤ f t} τ := by
  have : {t | p ≤ f t} = Set.Ici τ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← not_lt, H]
  rw [this]
  exact isLeast_Ici

/-! ### The main theorem -/

/-- **Campaign infections under uniform and sequential regional vaccination.** Let `K ≥ 1`
regions of equal size (each a fraction `1 / K` of the population) be vaccinated with total
capacity `v > 0` (a fraction of the whole population per unit time) during a campaign of length
`T > 0`, and let `p = v T` be the target coverage, to which the capacity brings the whole
population in time `T`. Compare the uniform schedule `uniformRate v T` (every region at rate `v`
for `t ∈ Icc 0 T`) with the sequential schedule `sequentialRate K v T` (region `k` at rate `K v`
for `t ∈ Icc t_{k-1} t_k`, where `t_k = k T / K`), with the wild-type infections of each region
arriving at rate `h` (a fraction of the region's population per unit time) until its coverage
reaches `p` and stopping then (`infectionStream h p`), and no infection between regions, so that
the fraction of each person's contacts outside their region plays no role. Then:

* (capacity) under either schedule, the fraction of the whole population vaccinated during any
  time window `a ≤ b`, `(1 / K) ∑_{k=1}^K ∫_a^b v_k(t) dt`, is at most `v (b - a)`;
* (herd immunity at the end of each region's vaccination) region `k ∈ {1, …, K}` first reaches
  the coverage `p` at time `T` under the uniform schedule and at time `t_k = k T / K` under the
  sequential schedule;
* (the campaign ends at `T` in both regimes) under either schedule, the first time at which
  every region has reached the coverage `p` is `T`;
* (infections) the infections during the campaign as a fraction of the whole population,
  `campaignInfections K T h p`, are `h T` under the uniform schedule and
  `h T (1 / K) ∑_{k=1}^K k / K = h T (K + 1) / (2 K)` under the sequential schedule, the
  fraction `(K + 1) / (2 K)` of the uniform total;
* (the fraction) `(K + 1) / (2 K)` is strictly decreasing in `K ≥ 1` and tends to `1 / 2` as
  `K → ∞`.

Source: X. Zhang et al. (2022), Section 2A ("Reducing the total number of infections"): region
`k = 1, …, K` is infected from time `0` until time `k T / K` (`T` is one year there), so that
for the average region infections end at time `(1 + K) T / (2 K)`, which approaches `T / 2` for
large `K`, against the whole campaign under uniform vaccination, and for large `K` "the total
number of infections is reduced by close to 50%"; the average end time is printed there as
`(1 + K) / K`, which tends to `1` rather than `1 / 2`. Section 2A, Fig. 4: both regimes are
subject to the same one-year constraint. Section 3 ("SIR model with regions and mutations"): the
two schedules, with `t_k` the time at which region `k` reaches the target coverage, and the
aggregate capacity `v` (written there as `∑ v_k(t) ≤ v`; here each region is weighted by its
population share `1 / K`). The window form of the capacity bound and the strict decrease of
`(K + 1) / (2 K)` are original to this formalization. -/
theorem campaignInfections_sequential_uniform {K : ℕ} {v T h p : ℝ} (hK : 0 < K) (hv : 0 < v)
    (hT : 0 < T) (hp : p = v * T) :
    (∀ a b, a ≤ b →
      1 / (K : ℝ) * ∑ k ∈ Icc 1 K, ∫ t in a..b, uniformRate v T k t ≤ v * (b - a)) ∧
    (∀ a b, a ≤ b →
      1 / (K : ℝ) * ∑ k ∈ Icc 1 K, ∫ t in a..b, sequentialRate K v T k t ≤ v * (b - a)) ∧
    (∀ k ∈ Icc 1 K, IsLeast {t | p ≤ coverage (uniformRate v T) k t} T) ∧
    (∀ k ∈ Icc 1 K, IsLeast {t | p ≤ coverage (sequentialRate K v T) k t} (k * T / K)) ∧
    IsLeast {t | ∀ k ∈ Icc 1 K, p ≤ coverage (uniformRate v T) k t} T ∧
    IsLeast {t | ∀ k ∈ Icc 1 K, p ≤ coverage (sequentialRate K v T) k t} T ∧
    campaignInfections K T h p (uniformRate v T) = h * T ∧
    campaignInfections K T h p (sequentialRate K v T) =
      h * T * (1 / (K : ℝ) * ∑ k ∈ Icc 1 K, (k : ℝ) / K) ∧
    h * T * (1 / (K : ℝ) * ∑ k ∈ Icc 1 K, (k : ℝ) / K) = h * T * ((K + 1) / (2 * K)) ∧
    campaignInfections K T h p (sequentialRate K v T) =
      (K + 1) / (2 * K) * campaignInfections K T h p (uniformRate v T) ∧
    StrictAntiOn (fun n : ℕ => ((n : ℝ) + 1) / (2 * n)) (Set.Ici 1) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * n)) atTop (𝓝 (1 / 2)) := by
  subst hp
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hK'.ne'
  have hcard : ((Icc 1 K).card : ℝ) = K := by simp
  -- the region times `t_k = k T / K` of the sequential schedule
  have htk : ∀ k ∈ Icc 1 K, 0 ≤ (k : ℝ) * T / K ∧ (k : ℝ) * T / K ≤ T := by
    intro k hk
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hK']
    nlinarith
  -- the closed forms of the totals
  have huni : campaignInfections K T h (v * T) (uniformRate v T) = h * T := by
    simp only [campaignInfections, infectionStream_uniformRate hv hT,
      integral_ite_lt hT.le le_rfl, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  have hseq : campaignInfections K T h (v * T) (sequentialRate K v T) =
      h * T * (1 / (K : ℝ) * ∑ k ∈ Icc 1 K, (k : ℝ) / K) := by
    simp only [campaignInfections]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [intervalIntegral.integral_congr fun t _ => infectionStream_sequentialRate hK hv hT h
        (Finset.mem_Icc.mp hk).1 t, integral_ite_lt (htk k hk).1 (htk k hk).2]]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hfrac : h * T * (1 / (K : ℝ) * ∑ k ∈ Icc 1 K, (k : ℝ) / K) =
      h * T * ((K + 1) / (2 * K)) := by
    rw [← Finset.sum_div, sum_Icc_natCast]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huni, hseq, hfrac, ?_, ?_, ?_⟩
  · -- capacity of the uniform schedule
    intro a b hab
    simp only [uniformRate, integral_indicator_Icc hT.le, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hKne, one_mul]
    exact mul_le_mul_of_nonneg_left (clamp_sub_le hT.le hab) hv.le
  · -- capacity of the sequential schedule
    intro a b hab
    have hδ : 0 ≤ T / K := by positivity
    have hint : ∀ k ∈ Icc 1 K, ∫ t in a..b, sequentialRate K v T k t =
        K * v * ((max (((k : ℝ) - 1) * (T / K)) (min b (k * (T / K))) - ((k : ℝ) - 1) * (T / K)) -
          (max (((k : ℝ) - 1) * (T / K)) (min a (k * (T / K))) - ((k : ℝ) - 1) * (T / K))) := by
      intro k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hle : ((k : ℝ) - 1) * (T / K) ≤ k * (T / K) := by nlinarith
      simp only [sequentialRate, ← mul_div_assoc]
      rw [integral_indicator_Icc (by simpa only [mul_div_assoc] using hle)]
      ring
    rw [Finset.sum_congr rfl hint, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_clamp hδ,
      sum_clamp hδ, mul_div_cancel₀ T hKne, ← mul_assoc, ← mul_assoc, one_div,
      inv_mul_cancel₀ hKne, one_mul]
    exact mul_le_mul_of_nonneg_left (clamp_sub_le hT.le hab) hv.le
  · -- every region reaches the target at `T` under the uniform schedule
    intro k _
    exact isLeast_of_lt_iff (coverage_uniformRate_lt_iff hv hT k)
  · -- region `k` reaches the target at `t_k` under the sequential schedule
    intro k hk
    exact isLeast_of_lt_iff (coverage_sequentialRate_lt_iff hK hv hT (Finset.mem_Icc.mp hk).1)
  · -- the uniform campaign ends at `T`
    refine ⟨fun k _ => ?_, fun t ht => ?_⟩
    · exact not_lt.mp fun h' => lt_irrefl T ((coverage_uniformRate_lt_iff hv hT k T).mp h')
    · by_contra h'
      rw [not_le] at h'
      exact absurd ((coverage_uniformRate_lt_iff hv hT 1 t).mpr h')
        (not_lt.mpr (ht 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)))
  · -- the sequential campaign ends at `T`
    refine ⟨fun k hk => ?_, fun t ht => ?_⟩
    · refine not_lt.mp fun h' => ?_
      have := (coverage_sequentialRate_lt_iff hK hv hT (Finset.mem_Icc.mp hk).1 T).mp h'
      exact absurd (htk k hk).2 (not_le.mpr this)
    · by_contra h'
      rw [not_le] at h'
      have hKT : (K : ℝ) * T / K = T := by field_simp
      have := (coverage_sequentialRate_lt_iff hK hv hT hK t).mpr (by rw [hKT]; exact h')
      exact absurd this (not_lt.mpr (ht K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)))
  · -- the sequential total is the fraction `(K + 1) / (2 K)` of the uniform one
    rw [hseq, hfrac, huni]
    ring
  · -- `(K + 1) / (2 K)` is strictly decreasing for `K ≥ 1`
    intro m hm n hn hmn
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · -- `(K + 1) / (2 K)` tends to `1 / 2`
    have hlim : Tendsto (fun n : ℕ => 1 / 2 + (1 / 2 : ℝ) / n) atTop (𝓝 (1 / 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2))
    rw [add_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn' : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp

end Domains.Biology.Epidemiology.SequentialRegionalVaccination
