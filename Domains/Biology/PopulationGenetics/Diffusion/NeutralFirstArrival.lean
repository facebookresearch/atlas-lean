/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime
import Domains.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.Fixation
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Basic

/-!
# Mean first-arrival time of a neutral allele

Let `X` solve the neutral Wright–Fisher martingale problem (`IsWrightFisherSolution 0`, time in
units of `2N` generations) under a probability measure `P`, with `X 0 = p` almost surely, and let
`0 < p < x < 1`. Write `T_y = hittingAfter X {y} 0` for the first time `t ≥ 0` at which `X t = y`
(`⊤` if there is none). The allele reaches `x` before it is lost with probability `p / x`; the time
`T_x` is integrable on that event; and its conditional mean given the event is
`2 ((1 - x) / x · log (1 - x) - (1 - p) / p · log (1 - p))` (Kimura and Ohta 1973), which tends to
`2 (1 + (1 - x) / x · log (1 - x))` as `p ↓ 0`.

## Main result

* `neutral_mean_first_arrival_time`: the four statements above.

## Method

Let `T = T_x ∧ T_0`. It is a stopping time, as the first visit of the continuous adapted path to
the closed set `{0, x}` (proved here for closed sets, in continuous time), and it is finite almost
surely because the path is absorbed at `0` or `1` (`ae_exists_absorbed`). Before `T` the path
stays in `(0, x)`, and at `T` it is at `x` exactly on the event `T_x < T_0`.

* The frequency `X` is a martingale with continuous paths. Optional stopping at the bounded times
  `T ∧ n` and `s` (`stoppedValue_ae_eq_condExp_of_le_of_continuous`), integrated over an event of
  `ℱ s` on which `T ≥ s`, and bounded convergence as `n → ∞` give `P(T_x < T_0) = p / x` and
  `x P(T_x < T_0, T > s) = E[X_s; T > s]` for every `s`.
* The function `w(y) = (2 / x) ((y / x) ((1 - x) log (1 - x) + x) - (1 - y) log (1 - y) - y)`
  vanishes at `0` and `x` and satisfies `y (1 - y) w''(y) / 2 = -y / x` for `y < 1`. A `C²` function
  equal to `w` on `(-∞, (1 + x) / 2]` (a smooth cutoff removes the singularity at `1`) is a test
  function of the martingale problem. Optional stopping at `T ∧ n`, bounded convergence and
  monotone convergence give `E ∫_0^T X_r dr = x w(p)`.
* By Fubini, `x E[T; T_x < T_0] = ∫_0^∞ x P(T_x < T_0, T > r) dr = ∫_0^∞ E[X_r; T > r] dr`, which is
  `E ∫_0^T X_r dr = x w(p)`. Dividing by `P(T_x < T_0) = p / x` gives the conditional mean
  `x w(p) / p`.

The past enters only through the events `{T > s} ∈ ℱ s`: no Markov property or uniqueness in law
is used.

## References

* M. Kimura and T. Ohta, *The age of a neutral mutant persisting in a finite population*,
  Genetics 75 (1973), 199–212, p. 207 and Appendix.
* R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  Example 7.11.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped NNReal ENNReal
open MathlibExt.Biology.PopulationGenetics.Diffusion (generator)

/-! ### The Green function of the stopped diffusion -/

-- `w(y) = (2 / x) ((y / x) ((1 - x) log (1 - x) + x) - (1 - y) log (1 - y) - y)`: it vanishes at
-- `0` and `x`, and `y (1 - y) w''(y) / 2 = -y / x` for `y < 1`.
private noncomputable def green (x y : ℝ) : ℝ :=
  2 / x * (y / x * ((1 - x) * log (1 - x) + x) - (1 - y) * log (1 - y) - y)

-- A smooth cutoff that is `0` up to `(1 + x) / 2` and `1` from `(3 + x) / 4` on.
private noncomputable def cutoff (x y : ℝ) : ℝ :=
  smoothTransition ((y - (1 + x) / 2) / ((1 - x) / 4))

-- A `C²` function on all of `ℝ` equal to `green x` below `(1 + x) / 2`.
private noncomputable def greenSmooth (x y : ℝ) : ℝ :=
  2 / x * (y / x * ((1 - x) * log (1 - x) + x) - (1 - cutoff x y) * ((1 - y) * log (1 - y)) - y)

private theorem cutoff_of_le {x y : ℝ} (hx : x < 1) (hy : y ≤ (1 + x) / 2) : cutoff x y = 0 := by
  apply smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

private theorem cutoff_of_ge {x y : ℝ} (hx : x < 1) (hy : (3 + x) / 4 ≤ y) : cutoff x y = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem hasDerivAt_one_sub (y : ℝ) : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
  simpa using (hasDerivAt_id' y).const_sub 1

private theorem contDiff_greenSmooth {x : ℝ} (hx : x < 1) : ContDiff ℝ 2 (greenSmooth x) := by
  have hcut : ContDiff ℝ 2 (cutoff x) :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hmid : ContDiff ℝ 2 fun y => (1 - cutoff x y) * ((1 - y) * log (1 - y)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases lt_or_ge y 1 with hy | hy
    · have hlog : ContDiffAt ℝ 2 (fun z : ℝ => log (1 - z)) y :=
        (contDiffAt_log.2 (sub_pos.2 hy).ne').comp y (contDiffAt_const.sub contDiffAt_id)
      exact (contDiffAt_const.sub hcut.contDiffAt).mul
        ((contDiffAt_const.sub contDiffAt_id).mul hlog)
    · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 y]
          fun y => (1 - cutoff x y) * ((1 - y) * log (1 - y)) := by
        filter_upwards [lt_mem_nhds (show (3 + x) / 4 < y by linarith)] with z hz
        rw [cutoff_of_ge hx hz.le]
        ring
      exact contDiffAt_const.congr_of_eventuallyEq hev.symm
  unfold greenSmooth
  exact contDiff_const.mul (((contDiff_id.div_const _).mul contDiff_const).sub hmid |>.sub
    contDiff_id)

private theorem greenSmooth_eq_green {x y : ℝ} (hx : x < 1) (hy : y ≤ (1 + x) / 2) :
    greenSmooth x y = green x y := by
  simp only [greenSmooth, green, cutoff_of_le hx hy, sub_zero, one_mul]

private theorem greenSmooth_eventuallyEq {x y : ℝ} (hx : x < 1) (hy : y < (1 + x) / 2) :
    greenSmooth x =ᶠ[𝓝 y] green x := by
  filter_upwards [gt_mem_nhds hy] with z hz
  exact greenSmooth_eq_green hx hz.le

-- The derivative of `green x` below `1`.
private theorem hasDerivAt_green {x y : ℝ} (hy : y < 1) :
    HasDerivAt (green x) (2 / x * (((1 - x) * log (1 - x) + x) / x + log (1 - y))) y := by
  have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy).ne'
  have h3 : HasDerivAt (fun y => (1 - y) * log (1 - y))
      (-1 * log (1 - y) + (1 - y) * (-1 / (1 - y))) y :=
    (hasDerivAt_one_sub y).mul ((hasDerivAt_one_sub y).log hy1)
  have h : HasDerivAt (green x) (2 / x * (1 / x * ((1 - x) * log (1 - x) + x) -
      (-1 * log (1 - y) + (1 - y) * (-1 / (1 - y))) - 1)) y := by
    have h1 : HasDerivAt (fun y : ℝ => y / x * ((1 - x) * log (1 - x) + x))
        (1 / x * ((1 - x) * log (1 - x) + x)) y := by
      simpa using ((hasDerivAt_id' y).div_const x).mul_const ((1 - x) * log (1 - x) + x)
    exact ((h1.sub h3).sub (hasDerivAt_id' y)).const_mul (2 / x)
  convert h using 1
  field_simp
  ring

private theorem generator_greenSmooth {x y : ℝ} (hx : x < 1) (hy : y < (1 + x) / 2) :
    generator 0 (greenSmooth x) y = -(y / x) := by
  have hy1 : y < 1 := by linarith
  have hy1' : 1 - y ≠ 0 := (sub_pos.2 hy1).ne'
  have hD : deriv (greenSmooth x) =ᶠ[𝓝 y]
      fun z => 2 / x * (((1 - x) * log (1 - x) + x) / x + log (1 - z)) := by
    filter_upwards [(greenSmooth_eventuallyEq hx hy).eventuallyEq_nhds,
      gt_mem_nhds hy1] with z hz hz1
    rw [hz.deriv_eq, (hasDerivAt_green hz1).deriv]
  have h4 : HasDerivAt (fun z => 2 / x * (((1 - x) * log (1 - x) + x) / x + log (1 - z)))
      (2 / x * (0 + -1 / (1 - y))) y :=
    ((hasDerivAt_const y _).add ((hasDerivAt_one_sub y).log hy1')).const_mul (2 / x)
  rw [generator, hD.deriv_eq, h4.deriv]
  field_simp
  ring

private theorem green_zero (x : ℝ) : green x 0 = 0 := by simp [green]

private theorem green_self {x : ℝ} (hx : x ≠ 0) : green x x = 0 := by
  simp only [green]
  field_simp
  ring

-- The mean first-arrival time is `x w(p) / p`.
private theorem mul_green_div {x p : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) :
    x * green x p / p = 2 * ((1 - x) / x * log (1 - x) - (1 - p) / p * log (1 - p)) := by
  simp only [green]
  field_simp
  ring

-- The limit `p ↓ 0` of the mean first-arrival time.
private theorem tendsto_meanFirstArrival (x : ℝ) :
    Tendsto (fun p => 2 * ((1 - x) / x * log (1 - x) - (1 - p) / p * log (1 - p))) (𝓝[>] 0)
      (𝓝 (2 * (1 + (1 - x) / x * log (1 - x)))) := by
  have hd : HasDerivAt (fun p : ℝ => log (1 - p)) (-1) 0 := by
    simpa using (hasDerivAt_one_sub (0 : ℝ)).log (by norm_num)
  have hslope : Tendsto (fun p : ℝ => p⁻¹ * log (1 - p)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hd.tendsto_slope_zero_right
  have hone : Tendsto (fun p : ℝ => 1 - p) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun p : ℝ => 1 - p) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun p : ℝ => (1 - p) / p * log (1 - p)) (𝓝[>] 0) (𝓝 (-1)) := by
    have := hone.mul hslope
    simp only [one_mul] at this
    refine this.congr' (eventually_of_mem self_mem_nhdsWithin fun p _ => ?_)
    dsimp only
    rw [div_eq_mul_inv, mul_assoc]
  have := (hprod.const_sub ((1 - x) / x * log (1 - x))).const_mul 2
  convert this using 2
  ring

/-! ### First hitting times of closed sets -/

-- The general criterion is the planned page af_22a6c0e721abd4fd2b8a424a, "Hitting times of closed
-- sets by continuous adapted processes are stopping times", whose proof the open draft #19893
-- expands; these private lemmas can be replaced by a Lean statement of it once one exists.

section HittingClosed

open Metric

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [PseudoEMetricSpace E] {u : ι → Ω → E} {C : Set E}
  {n : ι} {ω : Ω}

-- A finite hitting time of a closed set by a continuous path is attained.
private theorem hittingAfter_mem_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    (h : hittingAfter u C n ω ≠ ⊤) : u (hittingAfter u C n ω).untopA ω ∈ C := by
  classical
  have hex : ∃ j, n ≤ j ∧ u j ω ∈ C := by
    by_contra hno
    push Not at hno
    exact h (hittingAfter_eq_top_iff.2 hno)
  have hS : IsClosed {i | n ≤ i ∧ u i ω ∈ C} := isClosed_Ici.inter (hC.preimage hu)
  have hmem := hS.csInf_mem hex ⟨n, fun _ hj => hj.1⟩
  rw [hittingAfter, ite_eq_left hex]
  simpa only [WithTop.untopA, WithTop.untopD_coe] using hmem.2

-- The hitting time of a closed set by a continuous path is at most `t` exactly when the path is
-- in the set at some time of `[n, t]`.
private theorem hittingAfter_le_iff_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    {t : ι} : hittingAfter u C n ω ≤ t ↔ ∃ j ∈ Icc n t, u j ω ∈ C := by
  constructor
  · intro h
    have htop : hittingAfter u C n ω ≠ ⊤ := fun h' => by simp [h'] at h
    have hle := le_hittingAfter (u := u) (s := C) (n := n) ω
    refine ⟨(hittingAfter u C n ω).untopA, ?_, hittingAfter_mem_of_isClosed hu hC htop⟩
    lift hittingAfter u C n ω to ι using htop with i' hi'
    simp only [WithTop.untopA, WithTop.untopD_coe]
    exact ⟨mod_cast hle, mod_cast h⟩
  · rintro ⟨j, hj, hjC⟩
    exact (hittingAfter_le_of_mem hj.1 hjC).trans (mod_cast hj.2)

-- The first visit of a continuous adapted process to a closed set is a stopping time, for every
-- filtration. For `n ≤ t`, the path is in `C` during `[n, t]` exactly when, for every `k`, it is
-- within `1 / (k + 1)` of `C` at `t` or at a point in `[n, t]` of a countable dense set: one
-- direction uses the continuity of the path at a visiting time, the other the minimum of
-- `i ↦ infEDist (u i) C` on the compact interval `[n, t]`.
private theorem isStoppingTime_hittingAfter_of_isClosed [DenselyOrdered ι]
    [TopologicalSpace.SeparableSpace ι] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ℱ : Filtration ι m} (hu : Adapted ℱ u) (hcont : ∀ ω, Continuous fun i => u i ω)
    (hC : IsClosed C) (n : ι) : IsStoppingTime ℱ (hittingAfter u C n) := by
  intro t
  by_cases hnt : n ≤ t
  swap
  · have hempty : {ω | hittingAfter u C n ω ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hnt (mod_cast (le_hittingAfter (u := u) (s := C) (n := n) ω).trans h)
    rw [hempty]
    exact @MeasurableSet.empty _ (ℱ t)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  set D' : Set ι := insert t (D ∩ Icc n t) with hD'
  have hD'c : D'.Countable := (hDc.mono inter_subset_left).insert t
  have hD'sub : D' ⊆ Icc n t := by
    rintro q (rfl | hq)
    · exact ⟨hnt, le_rfl⟩
    · exact hq.2
  have heq : {ω | hittingAfter u C n ω ≤ t} =
      ⋂ k : ℕ, ⋃ q ∈ D', {ω | u q ω ∈ thickening (1 / ((k : ℝ) + 1)) C} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [hittingAfter_le_iff_of_isClosed (hcont ω) hC]
    constructor
    · rintro ⟨j, hj, hjC⟩ k
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hW : IsOpen {i | u i ω ∈ thickening (1 / ((k : ℝ) + 1)) C} :=
        isOpen_thickening.preimage (hcont ω)
      have hjW : u j ω ∈ thickening (1 / ((k : ℝ) + 1)) C := self_subset_thickening hε C hjC
      rcases eq_or_lt_of_le hj.2 with hjt | hjt
      · exact ⟨t, mem_insert t _, hjt ▸ hjW⟩
      · obtain ⟨b, hjb, hb⟩ := exists_Ico_subset_of_mem_nhds (hW.mem_nhds hjW) ⟨t, hjt⟩
        obtain ⟨q, hqD, hq⟩ := hDd.exists_between (lt_min hjb hjt)
        refine ⟨q, mem_insert_of_mem t ⟨hqD, hj.1.trans hq.1.le, hq.2.le.trans
          (min_le_right _ _)⟩, hb ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩⟩
    · intro h
      have hφ : Continuous fun i => infEDist (u i ω) C := continuous_infEDist.comp (hcont ω)
      obtain ⟨j, hj, hmin⟩ := (isCompact_Icc (a := n) (b := t)).exists_isMinOn
        ⟨n, le_rfl, hnt⟩ hφ.continuousOn
      refine ⟨j, hj, ?_⟩
      have hzero : infEDist (u j ω) C = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
        obtain ⟨q, hqD, hq⟩ := h k
        have h1 : infEDist (u j ω) C ≤ infEDist (u q ω) C := hmin (hD'sub hqD)
        have h2 : infEDist (u q ω) C < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          mem_thickening_iff_infEDist_lt.1 hq
        have h3 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ (ε : ENNReal) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk.le
        rw [zero_add]
        exact (h1.trans h2.le).trans h3
      rw [← hC.closure_eq]
      exact mem_closure_iff_infEDist_zero.2 hzero
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hD'c fun q hq => ?_
  exact ℱ.mono (hD'sub hq).2 _ ((hu q) isOpen_thickening.measurableSet)

end HittingClosed

/-! ### Paths stopped at the first visit to `0` or `x` -/

section Path

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {x p : ℝ}

-- Before the first visit to `0` or `x`, a path started at `p ∈ (0, x)` stays in `(0, x)`.
private theorem mem_Ioo_of_lt (hpx : p < x) (hcont : Continuous fun t => X t ω)
    (hI : ∀ t, X t ω ∈ Icc (0 : ℝ) 1) (h0 : X 0 ω = p) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω)) :
    X t ω ∈ Ioo 0 x := by
  have htx : (t : WithTop ℝ≥0) < hittingAfter X {x} 0 ω := ht.trans_le (min_le_left _ _)
  have ht0 : (t : WithTop ℝ≥0) < hittingAfter X {0} 0 ω := ht.trans_le (min_le_right _ _)
  have hne_x : X t ω ≠ x := notMem_of_lt_hittingAfter htx (zero_le (a := t))
  have hne_0 : X t ω ≠ 0 := notMem_of_lt_hittingAfter ht0 (zero_le (a := t))
  refine ⟨lt_of_le_of_ne (hI t).1 (Ne.symm hne_0), lt_of_le_of_ne ?_ hne_x⟩
  by_contra hgt
  have hgt : x < X t ω := lt_of_not_ge hgt
  obtain ⟨s, hs, hsx⟩ : ∃ s ∈ Icc 0 t, X s ω = x :=
    intermediate_value_Icc (zero_le (a := t)) hcont.continuousOn ⟨h0 ▸ hpx.le, hgt.le⟩
  have hle : hittingAfter X {x} 0 ω ≤ s := hittingAfter_le_of_mem (zero_le (a := s)) hsx
  exact (htx.trans_le (hle.trans (mod_cast hs.2))).false

private theorem apply_hittingAfter (hcont : Continuous fun t => X t ω) {y : ℝ}
    (h : hittingAfter X {y} 0 ω ≠ ⊤) : X (hittingAfter X {y} 0 ω).untopA ω = y :=
  hittingAfter_mem_of_isClosed hcont isClosed_singleton h

-- At the first visit to `0` or `x`, the path is at `x` exactly on the event `T_x < T_0`.
private theorem apply_min_hittingAfter (hcont : Continuous fun t => X t ω)
    (h : min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω) ≠ ⊤) :
    X (min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω)).untopA ω =
      if hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω then x else 0 := by
  split_ifs with hlt
  · rw [min_eq_left hlt.le] at h ⊢
    exact apply_hittingAfter hcont h
  · rw [min_eq_right (le_of_not_gt hlt)] at h ⊢
    exact apply_hittingAfter hcont h

-- A path stopped at the first visit to `0` or `x` stays in `[0, x]`.
private theorem mem_Icc_of_le (hpx : p < x) (hcont : Continuous fun t => X t ω)
    (hI : ∀ t, X t ω ∈ Icc (0 : ℝ) 1) (h0 : X 0 ω = p) (hx : 0 ≤ x) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω)) :
    X t ω ∈ Icc 0 x := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact Ioo_subset_Icc_self (mem_Ioo_of_lt hpx hcont hI h0 hlt)
  · have hne : min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω) ≠ ⊤ := heq ▸ WithTop.coe_ne_top
    have h := apply_min_hittingAfter hcont hne
    rw [← heq] at h
    simp only [WithTop.untopA, WithTop.untopD_coe] at h
    rw [h]
    split_ifs
    · exact ⟨hx, le_rfl⟩
    · exact ⟨le_rfl, hx⟩

-- A path started at `p ∈ (0, x)` that is eventually `0` or eventually `1` visits `0` or `x`.
private theorem min_hittingAfter_ne_top (hpx : p < x) (hx1 : x < 1)
    (hcont : Continuous fun t => X t ω) (h0 : X 0 ω = p)
    (habs : ∃ t₀ : ℝ≥0, (∀ t ≥ t₀, X t ω = 0) ∨ (∀ t ≥ t₀, X t ω = 1)) :
    min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω) ≠ ⊤ := by
  obtain ⟨t₀, h | h⟩ := habs
  · have hle : hittingAfter X {0} 0 ω ≤ t₀ :=
      hittingAfter_le_of_mem (zero_le (a := t₀)) (h t₀ le_rfl)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top ((min_le_right _ _).trans hle)
  · obtain ⟨s, hs, hsx⟩ : ∃ s ∈ Icc 0 t₀, X s ω = x :=
      intermediate_value_Icc (zero_le (a := t₀)) hcont.continuousOn
        ⟨h0 ▸ hpx.le, (h t₀ le_rfl).symm ▸ hx1.le⟩
    have hle : hittingAfter X {x} 0 ω ≤ s := hittingAfter_le_of_mem (zero_le (a := s)) hsx
    exact ne_top_of_le_ne_top WithTop.coe_ne_top ((min_le_left _ _).trans hle)

end Path

/-! ### Optional stopping for continuous martingales -/

section Stopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

-- A bounded stopped value of a continuous martingale is integrable.
private theorem integrable_stoppedValue (hM : Martingale M ℱ μ)
    (hcont : ∀ ω, Continuous fun t => M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {n : ℝ≥0} (hτn : ∀ ω, τ ω ≤ n) : Integrable (stoppedValue M τ) μ :=
  integrable_condExp.congr
    (stoppedValue_ae_eq_condExp_of_le_of_continuous hM hcont hτ hτ le_rfl hτn).symm

-- Optional stopping, integrated over an event of `ℱ s` on which `τ ≥ s`.
private theorem setIntegral_stoppedValue_eq (hM : Martingale M ℱ μ)
    (hcont : ∀ ω, Continuous fun t => M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {s n : ℝ≥0} (hsn : s ≤ n) (hτn : ∀ ω, τ ω ≤ n) {B : Set Ω} (hB : MeasurableSet[ℱ s] B)
    (hBτ : ∀ ω ∈ B, (s : WithTop ℝ≥0) ≤ τ ω) :
    ∫ ω in B, stoppedValue M τ ω ∂μ = ∫ ω in B, M s ω ∂μ := by
  have hτ' : IsStoppingTime ℱ fun ω => max (τ ω) s := hτ.max_const s
  have hτ'n : ∀ ω, max (τ ω) (s : WithTop ℝ≥0) ≤ n := fun ω => max_le (hτn ω) (mod_cast hsn)
  have hOS := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hcont (isStoppingTime_const ℱ s)
    hτ' (fun ω => le_max_right _ _) hτ'n
  rw [IsStoppingTime.measurableSpace_const] at hOS
  have hm : ℱ s ≤ mΩ := ℱ.le s
  have hint := integrable_stoppedValue hM hcont hτ' hτ'n
  have hBm : MeasurableSet B := hm _ hB
  calc ∫ ω in B, stoppedValue M τ ω ∂μ
      = ∫ ω in B, stoppedValue M (fun ω => max (τ ω) s) ω ∂μ := by
        refine setIntegral_congr_fun hBm fun ω hω => ?_
        simp only [stoppedValue, max_eq_left (hBτ ω hω)]
    _ = ∫ ω in B, (μ[stoppedValue M (fun ω => max (τ ω) s) | ℱ s]) ω ∂μ :=
        (setIntegral_condExp hm hint hB).symm
    _ = ∫ ω in B, M s ω ∂μ := by
        refine setIntegral_congr_ae hBm (hOS.mono fun ω h _ => ?_)
        rw [← h]
        simp only [stoppedValue, WithTop.untopA, WithTop.untopD_coe]

end Stopping

/-! ### The first visit to `0` or `x` -/

section FirstArrival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {x p : ℝ}

open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess

-- The first time `T = T_x ∧ T_0` at which the path is at `0` or at `x`.
private noncomputable def exitTime (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  min (hittingAfter X {x} 0 ω) (hittingAfter X {0} 0 ω)

-- The event `T_x < T_0` that the allele reaches `x` before it is lost.
private def arrival (X : ℝ≥0 → Ω → ℝ) (x : ℝ) : Set Ω :=
  {ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω}

omit [IsProbabilityMeasure μ] in
private theorem isStoppingTime_hittingAfter (hX : IsWrightFisherSolution 0 ℱ μ X) (y : ℝ) :
    IsStoppingTime ℱ (hittingAfter X {y} 0) :=
  isStoppingTime_hittingAfter_of_isClosed
    hX.2.2.1.adapted hX.2.1 isClosed_singleton 0

omit [IsProbabilityMeasure μ] in
private theorem isStoppingTime_exitTime (hX : IsWrightFisherSolution 0 ℱ μ X) (x : ℝ) :
    IsStoppingTime ℱ (exitTime X x) :=
  (isStoppingTime_hittingAfter hX x).min (isStoppingTime_hittingAfter hX 0)

omit [IsProbabilityMeasure μ] in
private theorem measurableSet_arrival (hX : IsWrightFisherSolution 0 ℱ μ X) (x : ℝ) :
    MeasurableSet (arrival X x) :=
  measurableSet_lt (isStoppingTime_hittingAfter hX x).measurable'
    (isStoppingTime_hittingAfter hX 0).measurable'

-- Almost every path starts at `p` and visits `0` or `x`.
private theorem ae_good (hX : IsWrightFisherSolution 0 ℱ μ X) (h0 : ∀ᵐ ω ∂μ, X 0 ω = p)
    (hpx : p < x) (hx1 : x < 1) : ∀ᵐ ω ∂μ, X 0 ω = p ∧ exitTime X x ω ≠ ⊤ := by
  filter_upwards [h0, ae_exists_absorbed hX] with ω hω habs
  exact ⟨hω, min_hittingAfter_ne_top hpx hx1 (hX.2.1 ω) hω habs⟩

-- The stopped path at `T` is `x` on the event `T_x < T_0` and `0` off it.
private theorem ae_stoppedValue_exitTime (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) :
    ∀ᵐ ω ∂μ, stoppedValue X (exitTime X x) ω = (arrival X x).indicator (fun _ => x) ω := by
  filter_upwards [ae_good hX h0 hpx hx1] with ω hω
  rw [stoppedValue, exitTime, apply_min_hittingAfter (hX.2.1 ω) hω.2]
  by_cases h : hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω
  · simp [arrival, h]
  · simp [arrival, h]

-- Along the integer times `n`, `T ∧ n` is eventually `T`.
private theorem eventually_min_eq {T : WithTop ℝ≥0} (hT : T ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, min T ((n : ℝ≥0) : WithTop ℝ≥0) = T := by
  lift T to ℝ≥0 using hT with t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop N] with n hn
  exact min_eq_left (mod_cast hN.trans (mod_cast hn))

omit [IsProbabilityMeasure μ] in
private theorem stronglyProgressive (hX : IsWrightFisherSolution 0 ℱ μ X) :
    IsStronglyProgressive ℱ X :=
  hX.2.2.1.isStronglyProgressive_of_continuous hX.2.1

-- Passing to the limit `n → ∞` in `∫_B X_{T ∧ n}`.
private theorem tendsto_setIntegral_stoppedValue (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (B : Set Ω) :
    Tendsto (fun n : ℕ => ∫ ω in B, stoppedValue X
        (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂μ) atTop
      (𝓝 (∫ ω in B, stoppedValue X (exitTime X x) ω ∂μ)) := by
  have hT := isStoppingTime_exitTime hX x
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const 1) (fun n => ae_of_all _ fun ω => ?_) ?_
  · have hτ := hT.min_const (n : ℝ≥0)
    exact ((measurable_stoppedValue (stronglyProgressive hX) hτ).mono
      hτ.measurableSpace_le le_rfl).aestronglyMeasurable
  · have := hX.1 ((min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA) ω
    simp only [stoppedValue, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [this.1], this.2⟩
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_good hX h0 hpx hx1] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_min_eq hω.2] with n hn
    simp only [stoppedValue, hn]

-- `∫_B X_T = x P(B ∩ {T_x < T_0})`.
private theorem setIntegral_stoppedValue_exitTime (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) {B : Set Ω} (hB : MeasurableSet B) :
    ∫ ω in B, stoppedValue X (exitTime X x) ω ∂μ = x * μ.real (arrival X x ∩ B) := by
  rw [setIntegral_congr_ae hB ((ae_stoppedValue_exitTime hX h0 hpx hx1).mono fun ω h _ => h),
    integral_indicator (measurableSet_arrival hX x), setIntegral_const, smul_eq_mul, mul_comm,
    Measure.real, Measure.restrict_apply (measurableSet_arrival hX x), Measure.real]

-- Optional stopping for `X` at `T ∧ n` on an event `B ∈ ℱ s` on which `T > s`.
private theorem setIntegral_stoppedValue_min (hX : IsWrightFisherSolution 0 ℱ μ X) {s : ℝ≥0}
    {n : ℕ} (hsn : s ≤ n) {B : Set Ω} (hB : MeasurableSet[ℱ s] B)
    (hBT : ∀ ω ∈ B, (s : WithTop ℝ≥0) ≤ exitTime X x ω) :
    ∫ ω in B, stoppedValue X (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂μ =
      ∫ ω in B, X s ω ∂μ :=
  setIntegral_stoppedValue_eq
    (MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.martingale_of_neutral
      hX) hX.2.1 ((isStoppingTime_exitTime hX x).min_const (n : ℝ≥0)) hsn
    (fun _ => min_le_right _ _) hB fun ω hω => le_min (hBT ω hω) (mod_cast hsn)

-- **The probability of reaching `x` before `0`.** `P(T_x < T_0) = p / x`.
private theorem measureReal_arrival (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (hx : 0 < x) :
    μ.real (arrival X x) = p / x := by
  have hconst : ∀ n : ℕ, ∫ ω, stoppedValue X
      (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂μ = p := by
    intro n
    have h := setIntegral_stoppedValue_min (x := x) hX (s := 0) (n := n) (zero_le (a := (n : ℝ≥0)))
      MeasurableSet.univ fun _ _ => by simp
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [h, integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlim := tendsto_setIntegral_stoppedValue hX h0 hpx hx1 univ
  simp only [setIntegral_univ, hconst] at hlim
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [← setIntegral_univ, setIntegral_stoppedValue_exitTime hX h0 hpx hx1 MeasurableSet.univ,
    inter_univ] at heq
  rw [heq]
  field_simp

-- **Reaching `x` first, given the past.** For every `s`,
-- `x P(T_x < T_0, T > s) = ∫_{T > s} X_s`.
private theorem mul_measureReal_arrival_inter (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (s : ℝ≥0) :
    x * μ.real (arrival X x ∩ {ω | (s : WithTop ℝ≥0) < exitTime X x ω}) =
      ∫ ω in {ω | (s : WithTop ℝ≥0) < exitTime X x ω}, X s ω ∂μ := by
  have hT := isStoppingTime_exitTime hX x
  have hB : MeasurableSet[ℱ s] {ω | (s : WithTop ℝ≥0) < exitTime X x ω} := hT.measurableSet_gt s
  have hlim := tendsto_setIntegral_stoppedValue hX h0 hpx hx1
    {ω | (s : WithTop ℝ≥0) < exitTime X x ω}
  rw [setIntegral_stoppedValue_exitTime hX h0 hpx hx1 (ℱ.le s _ hB)] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge s
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (setIntegral_stoppedValue_min hX (hN.trans (mod_cast hn)) hB fun ω hω => hω.le).symm

/-! ### The time integral up to the first visit -/

-- The generator of a `C²` function is continuous.
private theorem continuous_generator {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (generator 0 f) := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hd : Continuous (deriv f) := h1.continuous
  have hdd : Continuous (deriv (deriv f)) := h1.continuous_deriv le_rfl
  unfold generator
  fun_prop

omit [IsProbabilityMeasure μ] in
-- The processes of the martingale problem have continuous paths.
private theorem continuous_dynkin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {ω : Ω}
    (hcont : Continuous fun t => X t ω) :
    Continuous fun t : ℝ≥0 => f (X t ω) - f (X 0 ω) -
      ∫ r in (0 : ℝ)..(t : ℝ), generator 0 f (X (Real.toNNReal r) ω) := by
  have hg : Continuous fun r : ℝ => generator 0 f (X (Real.toNNReal r) ω) :=
    (continuous_generator hf).comp (hcont.comp continuous_real_toNNReal)
  have hprim : Continuous fun b : ℝ => ∫ r in (0 : ℝ)..b, generator 0 f (X (Real.toNNReal r) ω) :=
    intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  exact ((hf.continuous.comp hcont).sub continuous_const).sub (hprim.comp NNReal.continuous_coe)

-- `∫_0^t X_r dr`, the time integral of the path.
private noncomputable def occupation (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), X (Real.toNNReal r) ω

private theorem untopA_min_coe (t n : ℝ≥0) :
    (min (t : WithTop ℝ≥0) (n : WithTop ℝ≥0)).untopA = min t n := by
  rw [← WithTop.coe_min]
  simp only [WithTop.untopA, WithTop.untopD_coe]

private theorem untopA_le_of_le {τ T : WithTop ℝ≥0} (hτ : τ ≠ ⊤) (h : τ ≤ T) :
    (τ.untopA : WithTop ℝ≥0) ≤ T := by
  rw [WithTop.untopA_eq_untop hτ, WithTop.coe_untop]
  exact h

omit [IsProbabilityMeasure μ] in
-- Dynkin's formula for `greenSmooth x` along a path stopped at `T ∧ n`.
private theorem ae_stoppedValue_dynkin (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (hx : 0 < x) (n : ℕ) :
    ∀ᵐ ω ∂μ, stoppedValue (fun t ω => greenSmooth x (X t ω) - greenSmooth x (X 0 ω) -
        ∫ r in (0 : ℝ)..(t : ℝ), generator 0 (greenSmooth x) (X (Real.toNNReal r) ω))
        (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω =
      greenSmooth x (stoppedValue X (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω)
        - greenSmooth x p +
        occupation X (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω / x := by
  filter_upwards [h0] with ω hω
  set τ := (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA with hτ
  have hne : min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hτle : (τ : WithTop ℝ≥0) ≤ exitTime X x ω := untopA_le_of_le hne (min_le_left _ _)
  have hint : ∫ r in (0 : ℝ)..(τ : ℝ), generator 0 (greenSmooth x) (X (Real.toNNReal r) ω) =
      ∫ r in (0 : ℝ)..(τ : ℝ), -(X (Real.toNNReal r) ω / x) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg τ)] at hr
    have hrτ : Real.toNNReal r ≤ τ := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hmem := mem_Icc_of_le hpx (hX.2.1 ω) (fun t => hX.1 t ω) hω hx.le
      (t := Real.toNNReal r) ((mod_cast hrτ : ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) ≤ τ).trans
        hτle)
    exact generator_greenSmooth hx1 (by linarith [hmem.2])
  simp only [stoppedValue, ← hτ, hω, hint, intervalIntegral.integral_neg,
    intervalIntegral.integral_div, occupation]
  ring

-- The expected time integral up to `T ∧ n`.
private theorem integral_occupation_min (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (hx : 0 < x) (n : ℕ) :
    Integrable (fun ω => occupation X
        (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω) μ ∧
      ∫ ω, occupation X (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω ∂μ =
        x * (greenSmooth x p - ∫ ω, greenSmooth x
          (stoppedValue X (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω) ∂μ) := by
  have hf := contDiff_greenSmooth hx1
  have hM := hX.2.2.2 (greenSmooth x) hf
  have hMcont := fun ω => continuous_dynkin (X := X) hf (hX.2.1 ω)
  have hτ := (isStoppingTime_exitTime hX x).min_const (n : ℝ≥0)
  have hτn : ∀ ω, min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≤ (n : ℝ≥0) :=
    fun ω => min_le_right _ _
  have hMint := integrable_stoppedValue hM hMcont hτ hτn
  have hM0 := setIntegral_stoppedValue_eq hM hMcont hτ (s := 0) (zero_le (a := (n : ℝ≥0))) hτn
    MeasurableSet.univ fun _ _ => by simp
  rw [setIntegral_univ, setIntegral_univ] at hM0
  simp only [sub_self, NNReal.coe_zero, intervalIntegral.integral_same, integral_zero] at hM0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hfX : Integrable (fun ω => greenSmooth x
      (stoppedValue X (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω)) μ := by
    refine Integrable.of_bound (hf.continuous.measurable.comp ((measurable_stoppedValue
      (stronglyProgressive hX) hτ).mono hτ.measurableSpace_le le_rfl)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _ (hX.1 _ ω))
  have hocc : (fun ω => occupation X
      (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω) =ᵐ[μ]
      fun ω => x * (stoppedValue (fun t ω => greenSmooth x (X t ω) - greenSmooth x (X 0 ω) -
          ∫ r in (0 : ℝ)..(t : ℝ), generator 0 (greenSmooth x) (X (Real.toNNReal r) ω))
          (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω -
        greenSmooth x (stoppedValue X
          (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω) + greenSmooth x p) := by
    filter_upwards [ae_stoppedValue_dynkin hX h0 hpx hx1 hx n] with ω h
    rw [h]
    field_simp
    ring
  have hsub : Integrable (fun ω => stoppedValue (fun t ω => greenSmooth x (X t ω) -
      greenSmooth x (X 0 ω) -
        ∫ r in (0 : ℝ)..(t : ℝ), generator 0 (greenSmooth x) (X (Real.toNNReal r) ω))
        (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω -
      greenSmooth x (stoppedValue X
        (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω)) μ := hMint.sub hfX
  have hint := ((hsub.add (integrable_const (greenSmooth x p))).const_mul x).congr hocc.symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hocc, integral_const_mul, integral_add hsub (integrable_const _),
    integral_sub hMint hfX, hM0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

omit [IsProbabilityMeasure μ] in
private theorem occupation_nonneg (hX : IsWrightFisherSolution 0 ℱ μ X) (t : ℝ≥0) (ω : Ω) :
    0 ≤ occupation X t ω :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ => (hX.1 _ ω).1

omit [IsProbabilityMeasure μ] in
private theorem occupation_mono (hX : IsWrightFisherSolution 0 ℱ μ X) (ω : Ω) :
    Monotone fun t => occupation X t ω := by
  intro s t hst
  have hcont : Continuous fun r : ℝ => X (Real.toNNReal r) ω :=
    (hX.2.1 ω).comp continuous_real_toNNReal
  exact intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg s) (mod_cast hst)
    (ae_of_all _ fun _ => (hX.1 _ ω).1) (hcont.intervalIntegrable _ _)

-- **The expected time integral up to the first visit.** `E ∫_0^T X_r dr = x w(p)`, and
-- `w(p) ≥ 0`.
private theorem lintegral_occupation_exitTime (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (hx : 0 < x) :
    ∫⁻ ω, ENNReal.ofReal (occupation X (exitTime X x ω).untopA ω) ∂μ =
      ENNReal.ofReal (x * greenSmooth x p) ∧ 0 ≤ greenSmooth x p := by
  have hf := contDiff_greenSmooth hx1
  have hT := isStoppingTime_exitTime hX x
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hf0 : greenSmooth x 0 = 0 := by
    rw [greenSmooth_eq_green hx1 (by linarith), green_zero]
  have hfx : greenSmooth x x = 0 := by
    rw [greenSmooth_eq_green hx1 (by linarith), green_self hx.ne']
  -- `E w(X_{T ∧ n}) → E w(X_T) = 0`
  have hlimf : Tendsto (fun n : ℕ => ∫ ω, greenSmooth x (stoppedValue X
      (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω) ∂μ) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun _ => C)
      (F := fun (n : ℕ) ω => greenSmooth x (stoppedValue X
        (fun ω => min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω))
      (f := fun ω => greenSmooth x (stoppedValue X (exitTime X x) ω))
      (fun n => (hf.continuous.measurable.comp ((measurable_stoppedValue
        (stronglyProgressive hX) (hT.min_const (n : ℝ≥0))).mono
          (hT.min_const (n : ℝ≥0)).measurableSpace_le le_rfl)).aestronglyMeasurable)
      (integrable_const C) (fun n => ae_of_all _ fun ω => hC _ (hX.1 _ ω)) (by
        filter_upwards [ae_good hX h0 hpx hx1] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_min_eq hω.2] with n hn
        simp only [stoppedValue, hn])
    have hzero : ∫ ω, greenSmooth x (stoppedValue X (exitTime X x) ω) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_stoppedValue_exitTime hX h0 hpx hx1] with ω hω
      rw [hω]
      by_cases h : ω ∈ arrival X x
      · simp only [Pi.zero_apply]
        rw [indicator_of_mem h, hfx]
      · simp only [Pi.zero_apply]
        rw [indicator_of_notMem h, hf0]
    rwa [hzero] at hlim
  -- `E ∫_0^{T ∧ n} X_r dr → x w(p)`
  have hlimI : Tendsto (fun n : ℕ => ∫ ω, occupation X
      (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω ∂μ) atTop
      (𝓝 (x * greenSmooth x p)) := by
    simp only [fun n => (integral_occupation_min hX h0 hpx hx1 hx n).2]
    simpa using (hlimf.const_sub (greenSmooth x p)).const_mul x
  have hnonneg : 0 ≤ greenSmooth x p := by
    have h := ge_of_tendsto' hlimI fun n => integral_nonneg fun ω => occupation_nonneg hX _ ω
    exact (mul_nonneg_iff_of_pos_left hx).1 h
  refine ⟨?_, hnonneg⟩
  -- monotone convergence
  have hmono := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun (n : ℕ) ω => ENNReal.ofReal (occupation X
      (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω))
    (F := fun ω => ENNReal.ofReal (occupation X (exitTime X x ω).untopA ω))
    (fun n => (integral_occupation_min hX h0 hpx hx1 hx n).1.aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun ω => by
      intro m n hmn
      refine ENNReal.ofReal_le_ofReal (occupation_mono hX ω ?_)
      rcases eq_or_ne (exitTime X x ω) ⊤ with htop | htop
      · simp only [htop, min_eq_right le_top, WithTop.untopA, WithTop.untopD_coe]
        exact_mod_cast hmn
      · lift exitTime X x ω to ℝ≥0 using htop with t
        rw [untopA_min_coe, untopA_min_coe]
        exact min_le_min_left t (mod_cast hmn))
    (by
      filter_upwards [ae_good hX h0 hpx hx1] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_min_eq hω.2] with n hn
      simp only [hn])
  have hofReal : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (occupation X
      (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω) ∂μ =
      ENNReal.ofReal (∫ ω, occupation X
        (min (exitTime X x ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω ∂μ) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (integral_occupation_min hX h0 hpx hx1 hx n).1
      (ae_of_all _ fun ω => occupation_nonneg hX _ ω)).symm
  simp only [hofReal] at hmono
  exact tendsto_nhds_unique hmono (ENNReal.tendsto_ofReal hlimI)

/-! ### Fubini: the mean of `T` on the event `T_x < T_0` -/

-- The event `T > r`, for a real time `r`.
private def after (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (r : ℝ) : Set Ω :=
  {ω | ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) < exitTime X x ω}

omit [IsProbabilityMeasure μ] in
-- Integrating over the times `r > 0` before `T` gives an integral over `(0, T)`.
private theorem lintegral_Ioi_indicator_after {ω : Ω} {t : ℝ≥0} (ht : exitTime X x ω = t)
    (G : ℝ → Ω → ℝ≥0∞) :
    ∫⁻ r in Ioi 0, (after X x r).indicator (G r) ω = ∫⁻ r in Ioo 0 (t : ℝ), G r ω := by
  have hEq : EqOn (fun r => (after X x r).indicator (G r) ω) ((Iio (t : ℝ)).indicator
      fun r => G r ω) (Ioi 0) := by
    intro r hr
    simp only [indicator, after, mem_ofPred_eq, ht, WithTop.coe_lt_coe,
      Real.toNNReal_lt_iff_lt_coe (le_of_lt hr), mem_Iio]
  rw [setLIntegral_congr_fun measurableSet_Ioi hEq, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]


omit [IsProbabilityMeasure μ] in
private theorem measurable_X (hX : IsWrightFisherSolution 0 ℱ μ X) (t : ℝ≥0) :
    Measurable (X t) :=
  ((hX.2.2.1 t).mono (ℱ.le t)).measurable

omit [IsProbabilityMeasure μ] in
private theorem measurable_X_prod (hX : IsWrightFisherSolution 0 ℱ μ X) :
    Measurable fun q : Ω × ℝ => X (Real.toNNReal q.2) q.1 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (r : ℝ) (ω : Ω) => X (Real.toNNReal r) ω)
    (fun ω => (hX.2.1 ω).comp continuous_real_toNNReal) fun r => measurable_X hX _
  exact h.comp measurable_swap

omit [IsProbabilityMeasure μ] in
private theorem measurableSet_after_prod (hX : IsWrightFisherSolution 0 ℱ μ X) :
    MeasurableSet {q : Ω × ℝ | ((Real.toNNReal q.2 : ℝ≥0) : WithTop ℝ≥0) < exitTime X x q.1} :=
  measurableSet_lt (measurable_real_toNNReal.comp measurable_snd).withTop_coe
    ((isStoppingTime_exitTime hX x).measurable'.comp measurable_fst)

omit [IsProbabilityMeasure μ] in
private theorem measurableSet_after (hX : IsWrightFisherSolution 0 ℱ μ X) (r : ℝ) :
    MeasurableSet (after X x r) :=
  measurableSet_lt measurable_const (isStoppingTime_exitTime hX x).measurable'

omit [IsProbabilityMeasure μ] in
private theorem measurable_uncurry_after (hX : IsWrightFisherSolution 0 ℱ μ X)
    (G : Ω × ℝ → ℝ≥0∞) (hG : Measurable G) :
    Measurable (Function.uncurry fun ω r => (after X x r).indicator (fun ω => G (ω, r)) ω) := by
  have h : (Function.uncurry fun ω r => (after X x r).indicator (fun ω => G (ω, r)) ω) =
      {q : Ω × ℝ | ((Real.toNNReal q.2 : ℝ≥0) : WithTop ℝ≥0) < exitTime X x q.1}.indicator G := by
    funext q
    simp only [Function.uncurry, indicator, after, mem_ofPred_eq, Prod.mk.eta]
    split_ifs <;> rfl
  rw [h]
  exact hG.indicator (measurableSet_after_prod hX)

-- **Fubini.** `x E[T; T_x < T_0] = E ∫_0^T X_r dr`.
private theorem mul_lintegral_exitTime_arrival (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hpx : p < x) (hx1 : x < 1) (hx : 0 < x) :
    ENNReal.ofReal x * ∫⁻ ω in arrival X x, ENNReal.ofReal ((exitTime X x ω).untopA : ℝ) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (occupation X (exitTime X x ω).untopA ω) ∂μ := by
  have hL : ∫⁻ ω in arrival X x, ENNReal.ofReal ((exitTime X x ω).untopA : ℝ) ∂μ =
      ∫⁻ ω in arrival X x, (∫⁻ r in Ioi 0, (after X x r).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        ∂μ := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_good hX h0 hpx hx1] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω.2
    rw [lintegral_Ioi_indicator_after ht.symm (fun _ _ => (1 : ℝ≥0∞)), setLIntegral_const,
      one_mul, Real.volume_Ioo, sub_zero, ← ht]
    simp only [WithTop.untopA, WithTop.untopD_coe]
  have hR : ∫⁻ ω, ENNReal.ofReal (occupation X (exitTime X x ω).untopA ω) ∂μ =
      ∫⁻ ω, (∫⁻ r in Ioi 0, (after X x r).indicator
        (fun ω => ENNReal.ofReal (X (Real.toNNReal r) ω)) ω) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good hX h0 hpx hx1] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω.2
    have hcont : Continuous fun r : ℝ => X (Real.toNNReal r) ω :=
      (hX.2.1 ω).comp continuous_real_toNNReal
    rw [lintegral_Ioi_indicator_after ht.symm (fun r ω => ENNReal.ofReal (X (Real.toNNReal r) ω)),
      setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun r => (hX.1 _ ω).1), ← ht]
    simp only [occupation, WithTop.untopA, WithTop.untopD_coe,
      intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  rw [hL, hR, lintegral_lintegral_swap ((measurable_uncurry_after hX (fun _ => 1)
      measurable_const).aemeasurable),
    lintegral_lintegral_swap ((measurable_uncurry_after hX
      (fun q => ENNReal.ofReal (X (Real.toNNReal q.2) q.1))
      (measurable_X_prod hX).ennreal_ofReal).aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have hB := measurableSet_after hX (x := x) r
  rw [lintegral_indicator hB, lintegral_indicator hB, setLIntegral_const, one_mul,
    Measure.restrict_apply hB]
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((Integrable.of_bound (measurable_X hX _).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hX.1 (Real.toNNReal r) ω).1], (hX.1 _ ω).2⟩)).restrict)
      (ae_of_all _ fun ω => (hX.1 _ ω).1)]
  have hE := mul_measureReal_arrival_inter hX h0 hpx hx1 (Real.toNNReal r)
  simp only [after] at hE ⊢
  rw [← hE, ENNReal.ofReal_mul hx.le, inter_comm, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

-- The three statements for one solution.
private theorem first_arrival_of_solution (hX : IsWrightFisherSolution 0 ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hp : 0 < p) (hpx : p < x) (hx1 : x < 1) :
    μ.real (arrival X x) = p / x ∧
      IntegrableOn (fun ω => ((hittingAfter X {x} 0 ω).untopA : ℝ)) (arrival X x) μ ∧
      ∫ ω, ((hittingAfter X {x} 0 ω).untopA : ℝ) ∂μ[|arrival X x] =
        2 * ((1 - x) / x * log (1 - x) - (1 - p) / p * log (1 - p)) := by
  have hx : 0 < x := hp.trans hpx
  have hA := measurableSet_arrival hX x
  have hprob := measureReal_arrival hX h0 hpx hx1 hx
  obtain ⟨hocc, hnn⟩ := lintegral_occupation_exitTime hX h0 hpx hx1 hx
  have hmul := mul_lintegral_exitTime_arrival hX h0 hpx hx1 hx
  rw [hocc, ENNReal.ofReal_mul hx.le] at hmul
  have hlin : ∫⁻ ω in arrival X x, ENNReal.ofReal ((exitTime X x ω).untopA : ℝ) ∂μ =
      ENNReal.ofReal (greenSmooth x p) :=
    (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top).1 hmul
  have hlin' : ∫⁻ ω in arrival X x, ENNReal.ofReal ((hittingAfter X {x} 0 ω).untopA : ℝ) ∂μ =
      ENNReal.ofReal (greenSmooth x p) := by
    rw [← hlin]
    refine setLIntegral_congr_fun hA fun ω hω => ?_
    have hω' : hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω := hω
    simp only [exitTime, min_eq_left hω'.le]
  have hmeas : Measurable fun ω => ((hittingAfter X {x} 0 ω).untopA : ℝ) :=
    (isStoppingTime_hittingAfter hX x).measurable'.untopA.coe_nnreal_real
  have hint : IntegrableOn (fun ω => ((hittingAfter X {x} 0 ω).untopA : ℝ)) (arrival X x) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => NNReal.coe_nonneg _), hlin']
    exact ENNReal.ofReal_lt_top
  have hsetint : ∫ ω in arrival X x, ((hittingAfter X {x} 0 ω).untopA : ℝ) ∂μ =
      greenSmooth x p := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => NNReal.coe_nonneg _)
      hmeas.aestronglyMeasurable, hlin', ENNReal.toReal_ofReal hnn]
  refine ⟨hprob, hint, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, hsetint, ENNReal.toReal_inv,
    ← measureReal_def, hprob, greenSmooth_eq_green hx1 (by linarith), smul_eq_mul, inv_div,
    ← mul_green_div hx.ne' hp.ne']
  ring

end FirstArrival

/-! ### The main result -/

open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess in
/-- **Mean first-arrival time of a neutral allele.** Let $0 < x < 1$. Let $X$ be a solution of
the Wright–Fisher martingale problem with $\sigma = 0$, the neutral Wright–Fisher diffusion with
time in units of $2N$ generations, under a probability measure $P_p$ with $X_0 = p$ almost surely,
where $0 < p < x$, and write $T_y = \inf\{t \ge 0 : X_t = y\}$ (with $T_y = \infty$ when the
frequency never equals $y$). Then:

1. the allele reaches frequency $x$ before it is lost with probability $P_p(T_x < T_0) = p / x$;

2. $T_x$, which is finite on the event $\{T_x < T_0\}$, is integrable on it;

3. the mean first-arrival time at $x$ of an allele that reaches $x$ before it is lost is

    $$E_p[T_x \mid T_x < T_0] =
    2\Bigl(\frac{1 - x}{x}\log(1 - x) - \frac{1 - p}{p}\log(1 - p)\Bigr),$$

    which, with time read in units of $2N$ generations, is the source's $4N$ times the bracket in
    generations;

4. as $p \downarrow 0$ it tends to $2\bigl(1 + \frac{1 - x}{x}\log(1 - x)\bigr)$: for every
    family of probability measures $P_p$, filtrations and processes $X^p$ on one measurable space,
    one for each $0 < p < x$, such that $X^p$ solves the martingale problem with $\sigma = 0$ under
    $P_p$ with $X^p_0 = p$ almost surely,
    $E_p[T^p_x \mid T^p_x < T^p_0] \to 2\bigl(1 + \frac{1 - x}{x}\log(1 - x)\bigr)$ as
    $p \downarrow 0$, where $T^p_y$ is the first time $X^p$ equals $y$.

Source's version: Kimura and Ohta give the probability $p / x$ that an allele at frequency $p$
reaches the higher frequency $x$ before it is lost or fixed, and they give (15),
$4N_e\{\frac{1 - x}{x}\log_e(1 - x) - \frac{1 - p}{p}\log_e(1 - p)\}$, as the average number of
generations until a neutral allele reaches frequency $x$ for the first time starting from a lower
frequency $p$, without writing the conditioning on reaching $x$ before loss, and its limit (16) as
$p \to 0$; (15) is the neutral case (A2) of their general formula (A1). Durrett gives
$P_x(T_z < T_y) = (x - y)/(z - y)$ for martingale diffusions. The integrability of $T_x$ on
$\{T_x < T_0\}$ is derived here.

Source: M. Kimura and T. Ohta, "The age of a neutral mutant persisting in a finite population",
Genetics 75 (1973), 199–212, https://doi.org/10.1093/genetics/75.1.199, read in the PubMed
Central scan (PMC1212997): the probability $p / x$, (15) and (16), p. 207; (A1) and (A2),
pp. 211–212. R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
https://doi.org/10.1007/978-0-387-78168-6, read in the author's copy of the second edition:
Example 7.11, p. 264. -/
theorem neutral_mean_first_arrival_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
        {p : ℝ}, 0 < p → p < x → IsWrightFisherSolution 0 ℱ μ X → (∀ᵐ ω ∂μ, X 0 ω = p) →
      μ.real {ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω} = p / x ∧
      IntegrableOn (fun ω => ((hittingAfter X {x} 0 ω).untopA : ℝ))
        {ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω} μ ∧
      ∫ ω, ((hittingAfter X {x} 0 ω).untopA : ℝ)
          ∂μ[|{ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω}] =
        2 * ((1 - x) / x * log (1 - x) - (1 - p) / p * log (1 - p))) ∧
    ∀ (P : ℝ → Measure Ω) (ℱ : ℝ → Filtration ℝ≥0 mΩ) (X : ℝ → ℝ≥0 → Ω → ℝ),
      (∀ p ∈ Ioo 0 x, IsProbabilityMeasure (P p) ∧ IsWrightFisherSolution 0 (ℱ p) (P p) (X p) ∧
        ∀ᵐ ω ∂(P p), X p 0 ω = p) →
      Tendsto (fun p => ∫ ω, ((hittingAfter (X p) {x} 0 ω).untopA : ℝ)
          ∂(P p)[|{ω | hittingAfter (X p) {x} 0 ω < hittingAfter (X p) {0} 0 ω}])
        (𝓝[>] 0) (𝓝 (2 * (1 + (1 - x) / x * log (1 - x)))) := by
  have hsingle : ∀ {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
      {X : ℝ≥0 → Ω → ℝ} {p : ℝ}, 0 < p → p < x → IsWrightFisherSolution 0 ℱ μ X →
      (∀ᵐ ω ∂μ, X 0 ω = p) →
      μ.real {ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω} = p / x ∧
      IntegrableOn (fun ω => ((hittingAfter X {x} 0 ω).untopA : ℝ))
        {ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω} μ ∧
      ∫ ω, ((hittingAfter X {x} 0 ω).untopA : ℝ)
          ∂μ[|{ω | hittingAfter X {x} 0 ω < hittingAfter X {0} 0 ω}] =
        2 * ((1 - x) / x * log (1 - x) - (1 - p) / p * log (1 - p)) :=
    fun hp hpx hX h0 => first_arrival_of_solution hX h0 hp hpx hx1
  refine ⟨hsingle, fun P ℱ X hPX => ?_⟩
  refine (tendsto_meanFirstArrival x).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx0] with p hp
  obtain ⟨hprob, hX, h0⟩ := hPX p hp
  exact (hsingle hp.1 hp.2 hX h0).2.2.symm


end Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
