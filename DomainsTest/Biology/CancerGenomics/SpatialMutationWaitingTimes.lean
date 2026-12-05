/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for waiting times in the spatial mutation model

Concrete configurations on the line with the distance `|x - y|` and speed `1`: a second
mutation opportunity that the first mutant region reaches in time, and one it misses; the
comparison times of both; distances, rescaling and measures on small tori; and Poisson families
and models with no points, which fit zero intensity and fail a positive one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes

open scoped ENNReal NNReal

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationWaitingTimes

/-! ### The deterministic model on the line -/

/-- The distance `|x - y|` on the line. -/
noncomputable def lineDist (x y : ℝ) : ℝ := |x - y|

/-- A first mutation at site `0` at time `1` and a second-mutation opportunity at site `3` at
time `5`, which the first mutant region reaches by time `4`. -/
def reachable : ℕ → Set (ℝ × ℝ)
  | 0 => {(0, 1)}
  | 1 => {(3, 5)}
  | _ => ∅

/-- The same first mutation and a second-mutation opportunity at site `3` at time `2`, before
the first mutant region reaches site `3`. -/
def unreachable : ℕ → Set (ℝ × ℝ)
  | 0 => {(0, 1)}
  | 1 => {(3, 2)}
  | _ => ∅

/-- Both configurations have the first mutation event `(0, 1)`. -/
theorem arrivals_zero {M : ℕ → Set (ℝ × ℝ)} (hM : M 0 = {(0, 1)}) :
    arrivals lineDist 1 M 0 = {(0, 1)} := by
  ext p
  constructor
  · rintro ⟨hp, -, -⟩
    rwa [hM] at hp
  · intro hp
    rw [mem_singleton_iff] at hp
    subst hp
    exact ⟨by rw [hM]; rfl, by norm_num, trivial⟩

/-- The first waiting time is `1` in both configurations. -/
theorem waitingTime_one_eq {M : ℕ → Set (ℝ × ℝ)} (hM : M 0 = {(0, 1)}) :
    waitingTime lineDist 1 M 1 = 1 := by
  change ⨅ p ∈ arrivals lineDist 1 M 0, ENNReal.ofReal p.2 = 1
  rw [arrivals_zero hM, iInf_singleton]
  simp

/-- Site `3` has type at least `1` at time `5` in the reachable configuration. -/
theorem three_mem_covered_reachable : (3 : ℝ) ∈ covered lineDist 1 reachable 1 5 := by
  rw [mem_covered_succ, arrivals_zero rfl]
  refine ⟨(0, 1), rfl, by norm_num, ?_⟩
  norm_num [lineDist]

/-- Site `3` does not have type at least `1` at time `2` in the unreachable configuration. -/
theorem three_not_mem_covered_unreachable : (3 : ℝ) ∉ covered lineDist 1 unreachable 1 2 := by
  rw [mem_covered_succ, arrivals_zero rfl]
  rintro ⟨q, hq, -, hd⟩
  rw [mem_singleton_iff] at hq
  subst hq
  norm_num [lineDist] at hd

/-- The second mutation event of the reachable configuration is `(3, 5)`. -/
theorem arrivals_one_reachable : arrivals lineDist 1 reachable 1 = {(3, 5)} := by
  ext p
  constructor
  · rintro ⟨hp, -, -⟩
    exact hp
  · intro hp
    rw [mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, by norm_num, three_mem_covered_reachable⟩

/-- The unreachable configuration has no second mutation event. -/
theorem arrivals_one_unreachable : arrivals lineDist 1 unreachable 1 = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hp, -, hc⟩
  change p ∈ ({(3, 2)} : Set (ℝ × ℝ)) at hp
  rw [mem_singleton_iff] at hp
  subst hp
  exact three_not_mem_covered_unreachable hc

/-- The waiting time for two mutations is `5` in the reachable configuration. -/
theorem waitingTime_two_reachable : waitingTime lineDist 1 reachable 2 = 5 := by
  change ⨅ p ∈ arrivals lineDist 1 reachable 1, ENNReal.ofReal p.2 = 5
  rw [arrivals_one_reachable, iInf_singleton]
  simp

/-- The waiting time for two mutations is `∞` in the unreachable configuration. -/
theorem waitingTime_two_unreachable : waitingTime lineDist 1 unreachable 2 = ⊤ := by
  change ⨅ p ∈ arrivals lineDist 1 unreachable 1, ENNReal.ofReal p.2 = ⊤
  rw [arrivals_one_unreachable, iInf_emptyset]

/-! ### Comparison times -/

/-- The first opportunity at or after time `1` of the single point `(0, 1)` is at time `1`. -/
theorem nextPointFrom_one : nextPointFrom ({(0, 1)} : Set (ℝ × ℝ)) 1 = 1 := by
  simp [nextPointFrom]

/-- The single point `(0, 1)` has no opportunity at or after time `2`. -/
theorem nextPointFrom_two : nextPointFrom ({(0, 1)} : Set (ℝ × ℝ)) 2 = ⊤ := by
  simp [nextPointFrom]

/-- The single point `(0, 1)` has no opportunity strictly after time `1`. -/
theorem nextPointAfter_one : nextPointAfter ({(0, 1)} : Set (ℝ × ℝ)) 1 = ⊤ := by
  simp [nextPointAfter]

/-- The single point `(0, 1)` has its opportunity strictly after time `0` at time `1`. -/
theorem nextPointAfter_zero : nextPointAfter ({(0, 1)} : Set (ℝ × ℝ)) 0 = 1 := by
  simp [nextPointAfter]

/-- In the unreachable configuration the instant-sweep comparison reaches type `2` at time `2`,
although the waiting time is `∞`. -/
theorem instantSweepTime_unreachable : instantSweepTime unreachable 2 = 2 := by
  simp [instantSweepTime, nextPointFrom, unreachable]

/-- The instant-sweep comparison is strictly less than the waiting time in the unreachable
configuration. -/
theorem instantSweepTime_lt_waitingTime_unreachable :
    instantSweepTime unreachable 2 < waitingTime lineDist 1 unreachable 2 := by
  rw [instantSweepTime_unreachable, waitingTime_two_unreachable]
  exact ENNReal.ofNat_lt_top

/-- With delay `2` the delayed comparison of the reachable configuration reaches type `2` at time
`5`, the waiting time. -/
theorem delayedSweepTime_reachable_two : delayedSweepTime reachable 2 2 = 5 := by
  have h : (1 : ℝ≥0∞) + 2 < 5 := by norm_num
  simp [delayedSweepTime, nextPointFrom, nextPointAfter, reachable, h]

/-- With delay `4` the delayed comparison of the reachable configuration never reaches type `2`:
its only opportunity is at time `5 = 1 + 4`, not after it. -/
theorem delayedSweepTime_reachable_four : delayedSweepTime reachable 4 2 = ⊤ := by
  have h : ¬ ((1 : ℝ≥0∞) + 4 < 5) := by norm_num
  simp [delayedSweepTime, nextPointFrom, nextPointAfter, reachable, h]

/-! ### The torus -/

/-- The point of the unit circle represented by `1 / 2`. -/
noncomputable def half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

theorem norm_half : ‖half‖ = 1 / 2 := by
  have h := AddCircle.norm_half_period_eq (p := (1 : ℝ))
  simpa [half] using h

/-- On the circle of length `1` the point `1 / 2` is at distance `1 / 2` from `0`. -/
theorem torusDist_half : torusDist 1 1 (fun _ => half) 0 = 1 / 2 := by
  simp [torusDist, norm_half]

/-- On the circle of length `1` the points represented by `1 / 2` and `-1 / 2` coincide. -/
theorem torusDist_half_neg_half :
    torusDist 1 1 (fun _ => half) (fun _ => ((-1 / 2 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  have h : half - ((-1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [half, ← AddCircle.coe_sub]
    norm_num
  simp [torusDist, h]

/-- On the unit square torus the point `(1 / 2, 1 / 2)` is at distance `√2 / 2` from `0`, the
bound `√d |L| / 2` of `torusDist_le` for `d = 2` and `L = 1`. -/
theorem torusDist_half_half : torusDist 1 2 (fun _ => half) 0 = √2 / 2 := by
  change √(∑ _i : Fin 2, ‖half - 0‖ ^ 2) = _
  rw [Fin.sum_univ_two, sub_zero, norm_half,
    show ((1 : ℝ) / 2) ^ 2 + (1 / 2) ^ 2 = 2 * (1 / 2) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Rescaling the circle of length `2` to unit length sends the point `1` to `1 / 2`. -/
theorem torusScale_one :
    torusScale 2 two_ne_zero 1 (fun _ => ((1 : ℝ) : AddCircle (2 : ℝ))) = fun _ => half := by
  simpa [half] using torusScale_apply_coe two_ne_zero (fun _ : Fin 1 => (1 : ℝ))

/-- Rescaling does not fix the point `1` of the circle of length `2`. -/
theorem torusScale_one_ne :
    torusScale 2 two_ne_zero 1 (fun _ => ((1 : ℝ) : AddCircle (2 : ℝ))) ≠
      fun _ => ((1 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [torusScale_one]
  intro h
  have h1 := congrArg norm (congrFun h 0)
  rw [norm_half, AddCircle.coe_period, norm_zero] at h1
  norm_num at h1

/-- The space–time rescaling with side `2` and speed `4` sends `(1, 3)` to `(1 / 2, 6)`. -/
theorem rescaleMap_one_three :
    rescaleMap 2 two_ne_zero 4 1 (fun _ => ((1 : ℝ) : AddCircle (2 : ℝ)), 3) =
      (fun _ => half, 6) := by
  rw [rescaleMap, torusScale_one]
  norm_num

/-- The space–time rescaling with side `2` and speed `4` moves the time `3`. -/
theorem rescaleMap_one_three_ne :
    (rescaleMap 2 two_ne_zero 4 1 (fun _ => ((1 : ℝ) : AddCircle (2 : ℝ)), 3)).2 ≠ 3 := by
  rw [rescaleMap_one_three]
  norm_num

/-! ### Measures -/

/-- The circle of length `1` has measure `1`. -/
theorem circleVolume_one_univ : circleVolume 1 univ = 1 := by
  rw [circleVolume, Measure.map_apply AddCircle.measurable_mk' MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- The circle measure of a negative side is zero. -/
theorem circleVolume_neg_one : circleVolume (-1) univ = 0 := by
  rw [circleVolume_of_nonpos (by norm_num)]
  rfl

/-- On the unit circle times time, the set of times in `[0, 1]` has measure `1`. -/
theorem spaceTimeVolume_Icc : spaceTimeVolume 1 1 (univ ×ˢ Icc 0 1) = 1 := by
  rw [spaceTimeVolume, Measure.prod_prod, ← pi_univ, Measure.pi_pi,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 Icc_subset_Ici_self,
    Real.volume_Icc]
  simp [circleVolume_one_univ]

/-- Negative times have measure zero for the space–time measure. -/
theorem spaceTimeVolume_Iio : spaceTimeVolume 1 1 (univ ×ˢ Iio 0) = 0 := by
  rw [spaceTimeVolume, Measure.prod_prod, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ici, Ico_self, measure_empty, mul_zero]

/-! ### Poisson families -/

/-- The Poisson law of mean `0` is the point mass at `0`. -/
theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [poissonMeasure_singleton]
  cases n with
  | zero => simp
  | succ n =>
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp

/-- A product of point masses at `0` is the point mass at the zero vector. -/
theorem pi_dirac_zero (n : ℕ) :
    Measure.pi (fun _ : Fin n => Measure.dirac (0 : ℝ≥0∞)) = Measure.dirac fun _ => 0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ j, (0 : ℝ≥0∞) ∈ s j
  · rw [indicator_of_mem (by simpa using h)]
    simp [Measure.dirac_apply_of_mem (h _)]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [indicator_of_notMem (by simpa using ⟨j, hj⟩)]
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [Measure.dirac_apply' _ (hs j), indicator_of_notMem hj]

/-- Empty random sets are an independent Poisson family with zero intensities. -/
theorem isIndepPoissonFamily_empty {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsIndepPoissonFamily P (fun (_ : ι) (_ : Ω) => (∅ : Set E)) fun _ => 0 := by
  intro n i A _ _ _
  simp only [empty_inter, encard_empty, ENat.toENNReal_zero, FunLike.coe_zero, Pi.zero_apply,
    ENNReal.toNNReal_zero]
  rw [Measure.map_const, measure_univ, one_smul, poissonMeasure_zero,
    Measure.map_dirac' (.of_discrete), Nat.cast_zero, pi_dirac_zero]

/-- Empty random sets are no independent Poisson family once some intensity gives a measurable
set a positive finite mass. -/
theorem not_isIndepPoissonFamily_empty {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : ι → Measure E} (i₀ : ι) {A : Set E}
    (hA : MeasurableSet A) (h0 : ν i₀ A ≠ 0) (htop : ν i₀ A ≠ ⊤) :
    ¬ IsIndepPoissonFamily P (fun (_ : ι) (_ : Ω) => (∅ : Set E)) ν := by
  intro h
  have h1 := h 1 (fun _ => i₀) (fun _ => A) (fun _ => hA) (fun _ => htop)
    fun j j' hne _ => absurd (Subsingleton.elim j j') hne
  simp only [empty_inter, encard_empty, ENat.toENNReal_zero] at h1
  rw [Measure.map_const, measure_univ, one_smul] at h1
  have h2 := congrArg (fun m : Measure (Fin 1 → ℝ≥0∞) =>
    m (univ.pi fun _ : Fin 1 => ({0} : Set ℝ≥0∞))) h1
  rw [Measure.dirac_apply_of_mem (by simp), Measure.pi_pi, Fin.prod_univ_one,
    Measure.map_apply (.of_discrete) (measurableSet_singleton 0)] at h2
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [hpre, poissonMeasure_singleton] at h2
  have hm : (0 : ℝ) < (ν i₀ A).toNNReal := NNReal.coe_pos.2 (ENNReal.toNNReal_pos h0 htop)
  have hexp : Real.exp (-((ν i₀ A).toNNReal : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 : ENNReal.ofReal (Real.exp (-((ν i₀ A).toNNReal : ℝ))) < 1 :=
    (ENNReal.ofReal_lt_one).2 hexp
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h2
  rw [← h2] at h3
  exact lt_irrefl _ h3

/-- The model with zero rates and no opportunities. -/
theorem isMutationModel_zero :
    IsMutationModel (Measure.dirac ()) 1 1 1 (fun _ => 0) fun _ _ => ∅ := by
  have h := isIndepPoissonFamily_empty (ι := Fin 1) (E := Torus 1 1 × ℝ) (Measure.dirac ())
  simpa [IsMutationModel] using h

/-- No opportunities do not fit rate `1`. -/
theorem not_isMutationModel_one :
    ¬ IsMutationModel (Measure.dirac ()) 1 1 1 (fun _ => 1) fun _ _ => ∅ := by
  refine not_isIndepPoissonFamily_empty (Measure.dirac ()) (0 : Fin 1)
    (A := univ ×ˢ Icc (0 : ℝ) 1) (MeasurableSet.univ.prod measurableSet_Icc) ?_ ?_ <;>
    simp [spaceTimeVolume_Icc]

/-! ### Iterated volume integrals -/

/-- The iterated volume bound starts at `1`. -/
theorem volumeBound_zero_eq : volumeBound 1 1 (fun _ => 1) 0 3 = 1 := rfl

/-- With `γ = d = 1` and unit rates, one iteration at `t = 1` gives `∫_0^1 (1 - u) du = 1 / 2`. -/
theorem volumeBound_one_one : volumeBound 1 1 (fun _ => 1) 1 1 = 1 / 2 := by
  rw [volumeBound_eq]
  norm_num [Nat.factorial]

/-- The same iteration is not `1`. -/
theorem volumeBound_one_one_ne : volumeBound 1 1 (fun _ => 1) 1 1 ≠ 1 := by
  rw [volumeBound_one_one]
  norm_num

/-- With `γ = 2`, `d = 1`, rates `c_0 = 3`, `c_1 = 5` and `t = 1`, two iterations give
`(1!)^2 · 2^2 · 3 · 5 / 4! = 5 / 2`. -/
theorem volumeBound_two : volumeBound 2 1 (fun i => if i = 0 then 3 else 5) 2 1 = 5 / 2 := by
  rw [volumeBound_eq]
  norm_num [Finset.prod_range_succ, Nat.factorial]

/-- The integrated bound with `γ = 2`, `d = 1`, rates `c_0 = 3`, `c_1 = 5` and `t = 1` for
`j = 1` is `(1!) · 2 · 3 · 5 / 3! = 5`. -/
theorem integral_volumeBound_two :
    ∫ u in (0 : ℝ)..1, (fun i : ℕ => if i = 0 then (3 : ℝ) else 5) 1 *
        volumeBound 2 1 (fun i => if i = 0 then 3 else 5) 1 u = 5 := by
  refine (integral_volumeBound 2 1 (fun i => if i = 0 then (3 : ℝ) else 5) 1 1).trans ?_
  norm_num [Finset.prod_range_succ, Nat.factorial]

end DomainsTest.Biology.CancerGenomics.SpatialMutationWaitingTimes
