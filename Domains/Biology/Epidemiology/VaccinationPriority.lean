/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Vaccine allocation for a group of vanishing size

M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3.
The group indices are abstract and all times and doses are in fixed common units. Theorem 1
uses an initially susceptible fraction strictly between zero and one; Theorem 2 sets it equal
to one and requires a positive initial protection difference. This file proves feasibility,
the final-size comparison from separate endpoint estimates, and the uniform-gap and limit
arguments from policy-transfer and dose-use estimates. It does not derive those estimates from
the six-compartment differential equations, nor infer a protective benefit from size alone.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.VaccinationPriority

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {ι : Type*} [Fintype ι]

/-- Cumulative doses from time zero, used at nonnegative times (equation (13)). -/
noncomputable def doses (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, u s

/-- The rate, supply and group-size constraints of (17) and (20), with local integrability
so that cumulative doses are actual integrals. -/
structure Feasible (N : ι → ℝ) (A B : ℝ → ℝ) (U : ι → ℝ → ℝ) : Prop where
  integrable : ∀ i t, 0 ≤ t → IntervalIntegrable (U i) volume 0 t
  nonneg : ∀ i t, 0 ≤ t → 0 ≤ U i t
  rate : ∀ t, 0 ≤ t → ∑ i, U i t ≤ A t
  supply : ∀ t, 0 ≤ t → ∑ i, doses (U i) t ≤ B t
  size : ∀ i t, 0 ≤ t → doses (U i) t ≤ N i

/-- Equations (32)–(33): use the original total rate for `v` until the cumulative total
passes `ε`. Afterwards omit the original doses for `v`, rather than vaccinating it twice. -/
noncomputable def redirect [DecidableEq ι] (v : ι) (ε : ℝ) (U : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  if (∑ j, doses (U j) t) ≤ ε then (if i = v then ∑ j, U j t else 0)
  else (if i = v then 0 else U i t)

/-- Delayed coverage in (31): at a fixed time `τ`, a fraction strictly below `α` has
received a dose in the distinguished group despite more than `w` total doses. -/
def delayedCoverage (v : ι) (α τ w ε : ℝ) (U : ι → ℝ → ℝ) : Prop :=
  doses (U v) τ < α * ε ∧ w < ∑ i, doses (U i) τ

private theorem cutoff {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (F : ℝ → ℝ)
    (h0 : F 0 = 0) (hc : ContinuousOn F (Icc 0 T)) (hm : MonotoneOn F (Icc 0 T)) :
    ∃ c ∈ Icc 0 T, F c ≤ ε ∧ ∀ s ∈ Icc 0 T, F s ≤ ε ↔ s ≤ c := by
  let K := {s ∈ Icc 0 T | F s ≤ ε}
  have hK : IsCompact K := (isCompact_Icc : IsCompact (Icc 0 T)).of_isClosed_subset
    (isClosed_Icc.isClosed_le hc continuousOn_const) (fun _ h => h.1)
  obtain ⟨c, hcK, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨⟨le_rfl, hT⟩, h0.le.trans hε⟩⟩
  exact ⟨c, hcK.1, hcK.2, fun s hs => ⟨fun h => hmax ⟨hs, h⟩,
    fun h => (hm hs hcK.1 h).trans hcK.2⟩⟩

private theorem policyCutoff {N : ι → ℝ} {A B : ℝ → ℝ} {U : ι → ℝ → ℝ}
    (h : Feasible N A B U) {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ∃ c ∈ Icc 0 T, (∑ i, doses (U i) c) ≤ ε ∧
      ∀ s ∈ Icc 0 T, (∑ i, doses (U i) s) ≤ ε ↔ s ≤ c := by
  apply cutoff hε hT
  · simp [doses]
  · apply continuousOn_finsetSum
    intro i _
    change ContinuousOn (fun s => ∫ x in (0 : ℝ)..s, U i x) (Icc 0 T)
    simpa only [uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval' (h.integrable i T hT) left_mem_uIcc)
  · intro s hs t ht hst
    apply Finset.sum_le_sum
    intro i _
    have hstInt := (h.integrable i s hs.1).symm.trans (h.integrable i t ht.1)
    have hpos := intervalIntegral.integral_nonneg (μ := volume) hst
      (fun x hx => h.nonneg i x (hs.1.trans hx.1))
    have hadd := intervalIntegral.integral_add_adjacent_intervals (h.integrable i s hs.1) hstInt
    dsimp [doses]
    linarith

private theorem sumRateInt {N : ι → ℝ} {A B : ℝ → ℝ} {U : ι → ℝ → ℝ}
    (h : Feasible N A B U) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => ∑ i, U i s) volume 0 t := by
  have H := IntervalIntegrable.sum Finset.univ (fun i _ => h.integrable i t ht)
  rwa [← show (fun s => ∑ i, U i s) = ∑ i, U i from
    funext fun s => (Finset.sum_apply ..).symm] at H

variable [DecidableEq ι]

private theorem redirectedIntegrable {N : ι → ℝ} {A B : ℝ → ℝ} {U : ι → ℝ → ℝ}
    (h : Feasible N A B U) (v i : ι) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    IntervalIntegrable (redirect v ε U i) volume 0 t := by
  obtain ⟨c, _, _, hc⟩ := policyCutoff h hε ht
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  by_cases hi : i = v
  · subst i
    have H := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (sumRateInt h ht)).indicator
      (t := Iic c) measurableSet_Iic
    exact H.congr_fun (fun s hs => by simp [redirect, indicator_apply, hc s hs]) measurableSet_Icc
  · have hiInt := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (h.integrable i t ht)
    have H := hiInt.indicator (t := Ioi c) measurableSet_Ioi
    apply H.congr_fun _ measurableSet_Icc
    intro s hs
    by_cases hsc : s ≤ c <;> simp [redirect, indicator_apply, hi, hc s hs, hsc, not_lt_of_ge]

private theorem redirectRateLe (v : ι) (ε : ℝ) (U : ι → ℝ → ℝ) (t : ℝ)
    (h : 0 ≤ U v t) : ∑ i, redirect v ε U i t ≤ ∑ i, U i t := by
  by_cases hcut : (∑ j, doses (U j) t) ≤ ε
  · simp [redirect, hcut]
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = v <;> simp [redirect, hcut, hi, h]

/-- The redirection of (32)–(33) respects the same rate, supply and group-size limits.
In particular the rate at equality in (32) does not cause cumulative doses to overshoot. -/
theorem Feasible.redirect {N : ι → ℝ} {A B : ℝ → ℝ} {U : ι → ℝ → ℝ}
    (h : Feasible N A B U) (v : ι) (hv : 0 ≤ N v) :
    Feasible N A B (VaccinationPriority.redirect v (N v) U) := by
  let V := VaccinationPriority.redirect v (N v) U
  have hV := fun i t ht => redirectedIntegrable h v i hv (t := t) ht
  refine ⟨hV, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    unfold VaccinationPriority.redirect
    split <;> split <;> first | exact le_rfl | exact h.nonneg _ _ ht |
      exact Finset.sum_nonneg (fun j _ => h.nonneg j t ht)
  · intro t ht
    exact (redirectRateLe v (N v) U t (h.nonneg v t ht)).trans (h.rate t ht)
  · intro t ht
    change ∑ i, doses (V i) t ≤ B t
    apply le_trans _ (h.supply t ht)
    unfold doses
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hV i t ht),
      ← intervalIntegral.integral_finsetSum (fun i _ => h.integrable i t ht)]
    apply intervalIntegral.integral_mono_on ht _ (sumRateInt h ht)
    · intro s hs
      exact redirectRateLe v (N v) U s (h.nonneg v s hs.1)
    · have H := IntervalIntegrable.sum Finset.univ (fun i _ => hV i t ht)
      rwa [← show (fun s => ∑ i, V i s) = ∑ i, V i from
        funext fun s => (Finset.sum_apply ..).symm] at H
  · intro i t ht
    by_cases hi : i = v
    · subst i
      obtain ⟨c, hc, hcN, hcut⟩ := policyCutoff h hv ht
      apply le_trans _ hcN
      unfold doses
      rw [← intervalIntegral.integral_finsetSum (fun i _ => h.integrable i c hc.1),
        ← intervalIntegral.integral_indicator (μ := volume) hc]
      refine (intervalIntegral.integral_congr ?_).le
      intro s hs
      simp [VaccinationPriority.redirect, indicator_apply, hcut s (uIcc_of_le ht ▸ hs)]
    · apply le_trans _ (h.size i t ht)
      exact intervalIntegral.integral_mono_on ht (hV i t ht) (h.integrable i t ht) fun s hs => by
        unfold VaccinationPriority.redirect
        split
        · simpa only [ite_eq_right hi] using h.nonneg i s hs.1
        · exact le_rfl

/-- The two nonnegative terminal recovered counts in a group, distinguished by vaccination
status at infection (equation (21)). These are endpoints, not a trajectory model. -/
structure FinalSize where
  unvaccinated : ℝ≥0
  breakthrough : ℝ≥0

/-- Terminal burden for one group with relative weight `κ` for breakthrough cases. -/
noncomputable def FinalSize.burden (x : FinalSize) (κ : ℝ) : ℝ :=
  x.unvaccinated + κ * x.breakthrough

/-- Contribution of the groups other than `v` to the rescaled objective. -/
noncomputable def background (v : ι) (p κ : ι → ℝ) (x : ι → FinalSize) : ℝ :=
  ∑ i ∈ Finset.univ.erase v, p i * (x i).burden (κ i)

/-- Equations (21), (24): the distinguished group's weight is `1 / ε`; the other
weights are fixed. This rescaled objective is used only at positive `ε`. -/
noncomputable def objective (v : ι) (ε : ℝ) (p κ : ι → ℝ) (x : ι → FinalSize) : ℝ :=
  (x v).burden (κ v) / ε + background v p κ x

/-- Final-size comparison in the proof of Theorem 1 (A85, A136, A162–A167). Suppose the
original policy, compared with redirection, has excess unvaccinated final size and excess
*total* final size in the distinguished group of at least `a ε` and `b ε`, respectively,
for fixed positive `a, b` and all sufficiently small positive `ε`. If the other groups'
weighted difference tends to zero, then the redirected policy has strictly smaller rescaled
burden, including at either endpoint of `0 ≤ κ v ≤ 1`. The hypotheses are on distinct
final counts; no sign on the breakthrough difference by itself is required. -/
theorem eventually_objective_lt (v : ι) (p κ : ι → ℝ) (x y : ℝ → ι → FinalSize)
    (hk : κ v ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * ε ≤
      ((x ε v).unvaccinated : ℝ) - (y ε v).unvaccinated)
    (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b * ε ≤
      (((x ε v).unvaccinated : ℝ) + (x ε v).breakthrough) -
      (((y ε v).unvaccinated : ℝ) + (y ε v).breakthrough))
    (hbg : Tendsto (fun ε => background v p κ (x ε) - background v p κ (y ε))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), objective v ε p κ (y ε) < objective v ε p κ (x ε) := by
  have hm : 0 < min a b := lt_min ha hb
  filter_upwards [self_mem_nhdsWithin, hu, ht, hbg.eventually_const_lt (neg_lt_zero.mpr hm)]
    with ε hε hU hT hB
  change 0 < ε at hε
  have hu' := (mul_le_mul_of_nonneg_right (min_le_left a b) hε.le).trans hU
  have ht' := (mul_le_mul_of_nonneg_right (min_le_right a b) hε.le).trans hT
  have hgain : min a b ≤ ((x ε v).burden (κ v) - (y ε v).burden (κ v)) / ε := by
    apply (le_div_iff₀ hε).2
    unfold FinalSize.burden
    linarith only [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hk.2),
      mul_le_mul_of_nonneg_left ht' hk.1]
  rw [sub_div] at hgain
  unfold objective
  linarith

/-- The available rate `χ` in equation (38) for rate cap `A` and cumulative supply `B`.
Equality uses the supply-limited branch. The application assumes the paper's regularity
for these functions; values of the derivative at finitely many corners do not affect doses.

This follows equation (38) of *Asymptotic analysis of optimal vaccination policies*, which
compares the cumulative rate cap `∫₀ᵗ A` with `B`. The maximal-effort rule of Theorem 2 of
M. J. Penn and C. A. Donnelly, *Optimality of Maximal-Effort Vaccination*, Bulletin of
Mathematical Biology 85 (2023), article 73, doi:10.1007/s11538-023-01179-8 (proved in
Appendix A, with existence in Lemma B.11), compares the cumulative effort `∫₀ᵗ χ` instead, and
the two can differ once supply binds and then loosens: for `A = 1 / 4` and `B t` equal to
`t / 8` on `[0, 2]`, `(2 t - 3) / 4` on `[2, 3]` and `3 / 4` afterwards, this rate gives
cumulative doses `1 / 2` from time `3` on, while the feasible schedule at rate `1 / 8` on
`[0, 2]` and `1 / 4` on `[2, 4]` delivers `3 / 4` by time `4`. -/
noncomputable def availableRate (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  if doses A t < B t then A t else min (A t) (deriv B t)

private theorem eventually_no_fixed_drop (m : ℝ → ℝ) (bad : ℝ → Prop) {K : ℝ}
    (hK : 0 < K) (hm : ∀ e > 0, 0 ≤ m e)
    (hd : ∀ e > 0, bad e → ∀ᶠ d in 𝓝[>] (0 : ℝ), m d + K ≤ m e) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ¬ bad e := by
  by_contra h
  have hf : ∃ᶠ e in 𝓝[>] (0 : ℝ), bad e := h
  let S := m '' {e : ℝ | 0 < e ∧ bad e}
  have hne : S.Nonempty := by
    obtain ⟨e, he, hb⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
    exact ⟨m e, e, ⟨hb, he⟩, rfl⟩
  have hlow : BddBelow S := ⟨0, fun _ ⟨e, he, hval⟩ => hval ▸ hm e he.1⟩
  obtain ⟨_, ⟨e, he, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < sInf S + K from lt_add_of_pos_right _ hK)
  have hpos' : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hbad, hpos, hdrop⟩ := (hf.and_eventually (hpos'.and (hd e he.1 he.2))).exists
  have hfloor := csInf_le hlow (show m d ∈ S from ⟨d, ⟨hpos, hbad⟩, rfl⟩)
  linarith

/-- Uniform exclusion in Theorem 2, equation (42), from B226 and B229. At each positive
size `e`, let `m e` be a nonnegative lower bound for the costs of all feasible policies.
Fix the time and thresholds in `delayedCoverage`. The transfer hypothesis applies only if a
feasible delayed policy attains `m e`: at all sufficiently small sizes there is a feasible
comparison policy of no greater cost, whose redirection saves at least the same `K > 0`.
The cutoff may depend on the attaining policy; `K` does not. Eventually *every* feasible
delayed policy costs strictly more than `m e`. Attainment of the lower bound is not assumed. -/
theorem eventually_strict_gap (v : ι) (A B : ℝ → ℝ) (N : ℝ → ι → ℝ)
    (H : ℝ → (ι → ℝ → ℝ) → ℝ) (m : ℝ → ℝ) (α τ w : ℝ)
    (hm : ∀ e > 0, 0 ≤ m e)
    (hmin : ∀ e > 0, ∀ V, Feasible (N e) A B V → m e ≤ H e V)
    (hsize : ∀ᶠ d in 𝓝[>] (0 : ℝ), N d v = d) {K : ℝ} (hK : 0 < K)
    (htransfer : ∀ e > 0, ∀ V, Feasible (N e) A B V → delayedCoverage v α τ w e V → H e V = m e →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ P, Feasible (N d) A B P ∧ H d P ≤ H e V ∧
        H d (redirect v d P) + K ≤ H d P) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ V, Feasible (N e) A B V →
      delayedCoverage v α τ w e V → m e < H e V := by
  let bad e := ∃ V, Feasible (N e) A B V ∧ delayedCoverage v α τ w e V ∧ H e V = m e
  have hdrop (e : ℝ) (he : 0 < e) (hb : bad e) : ∀ᶠ d in 𝓝[>] (0 : ℝ), m d + K ≤ m e := by
    obtain ⟨V, hV, hdelay, hcost⟩ := hb
    filter_upwards [self_mem_nhdsWithin, hsize, htransfer e he V hV hdelay hcost]
      with d hd hs ⟨P, hP, hu, hg⟩
    change 0 < d at hd
    have hR := hP.redirect v (hs.ge.trans' hd.le)
    rw [hs] at hR
    linarith only [hmin d hd _ hR, hu, hg, hcost]
  filter_upwards [self_mem_nhdsWithin, eventually_no_fixed_drop m bad hK hm hdrop] with e he hb
  intro V hV hdelay
  exact lt_of_le_of_ne (hmin e he V hV) (fun heq => hb ⟨V, hV, hdelay, heq.symm⟩)

omit [DecidableEq ι] in
/-- Fixed-time implication of Theorem 2 (B233–B237). At a time of positive integrated
availability, the specified family `U` eventually is feasible, uses the capped total, and has
cost `m ε`. If every feasible schedule meeting each fixed delay test eventually costs strictly
more than `m ε`, uniformly over those schedules, then the coverage of `U` tends to one as
`ε` decreases to zero. Here `m ε` is the selected schedule's value, not necessarily a lower
bound on feasible costs. This result neither assumes nor constructs a globally optimal family. -/
theorem tendsto_coverage_of_gap (v : ι) (A B : ℝ → ℝ) (N : ℝ → ι → ℝ)
    (H : ℝ → (ι → ℝ → ℝ) → ℝ) (m : ℝ → ℝ) (U : ℝ → ι → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < doses (availableRate A B) t)
    (hsize : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε v = ε)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Feasible (N ε) A B (U ε))
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), H ε (U ε) = m ε)
    (huse : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ i, doses (U ε i) t = min (doses (availableRate A B) t) 1)
    (hgap : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ w > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ V, Feasible (N ε) A B V → delayedCoverage v α t w ε V → m ε < H ε V) :
    Tendsto (fun ε => doses (U ε v) t / ε) (𝓝[>] 0) (𝓝 1) := by
  have hm := lt_min hpos (zero_lt_one' ℝ)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨α, hα, hα1⟩ := exists_between (max_lt hl zero_lt_one)
    have hα0 := (le_max_right l 0).trans_lt hα
    filter_upwards [self_mem_nhdsWithin, hfeas, hmin, huse,
      hgap α ⟨hα0, hα1⟩ _ (half_pos hm)] with ε hε hF hM hU hG
    change 0 < ε at hε
    apply lt_of_lt_of_le ((le_max_left l 0).trans_lt hα) ((le_div_iff₀ hε).mpr ?_)
    by_contra! hdelay
    exact (not_lt_of_ge hM.le) (hG (U ε) hF ⟨hdelay, (half_lt_self hm).trans_le hU.ge⟩)
  · intro l hl
    filter_upwards [self_mem_nhdsWithin, hsize, hfeas] with ε hε hs hF
    change 0 < ε at hε
    apply lt_of_le_of_lt ((div_le_one hε).mpr ?_) hl
    exact (hF.size v t ht).trans hs.le

omit [DecidableEq ι] in
/-- A single selection of optimal schedules for all observation times, as in (43). Unlike
the fixed-time implication, `m ε` here bounds every feasible cost from below and, for each
positive size, is attained by some feasible schedule using the capped total at every time
(B233). Select one such family first: it is optimal at every positive size and its coverage
tends to one at every time of positive integrated availability. The threshold in (42) may
depend on the observation time and delay thresholds; convergence is pointwise in time. -/
theorem exists_optimal_coverage_limit (v : ι) (A B : ℝ → ℝ) (N : ℝ → ι → ℝ)
    (H : ℝ → (ι → ℝ → ℝ) → ℝ) (m : ℝ → ℝ)
    (hsize : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε v = ε)
    (hlower : ∀ ε > 0, ∀ V, Feasible (N ε) A B V → m ε ≤ H ε V)
    (hex : ∀ ε > 0, ∃ V, Feasible (N ε) A B V ∧ H ε V = m ε ∧
      ∀ t ≥ 0, ∑ i, doses (V i) t = min (doses (availableRate A B) t) 1)
    (hgap : ∀ τ > 0, ∀ α ∈ Ioo (0 : ℝ) 1, ∀ w > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ V, Feasible (N ε) A B V → delayedCoverage v α τ w ε V → m ε < H ε V) :
    ∃ U : ℝ → ι → ℝ → ℝ, (∀ ε > 0, Feasible (N ε) A B (U ε) ∧
      ∀ V, Feasible (N ε) A B V → H ε (U ε) ≤ H ε V) ∧
      ∀ t ≥ 0, 0 < doses (availableRate A B) t →
        Tendsto (fun ε => doses (U ε v) t / ε) (𝓝[>] 0) (𝓝 1) := by
  classical
  let U ε := if h : 0 < ε then (hex ε h).choose else fun _ _ => 0
  have hU (ε : ℝ) (h : 0 < ε) : Feasible (N ε) A B (U ε) ∧ H ε (U ε) = m ε ∧
      ∀ t ≥ 0, ∑ i, doses (U ε i) t = min (doses (availableRate A B) t) 1 := by
    simpa [U, h] using (hex ε h).choose_spec
  refine ⟨U, fun ε he => ⟨(hU ε he).1, fun V hV => (hU ε he).2.1.le.trans (hlower ε he V hV)⟩,
    fun t ht hpos => ?_⟩
  have ht' : 0 < t := lt_of_le_of_ne ht (fun h => by simp [← h, doses] at hpos)
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact tendsto_coverage_of_gap v A B N H m U ht hpos hsize
    (he.mono fun ε h => (hU ε h).1) (he.mono fun ε h => (hU ε h).2.1)
    (he.mono fun ε h => (hU ε h).2.2 t ht) (hgap t ht')

end Domains.Biology.Epidemiology.VaccinationPriority
