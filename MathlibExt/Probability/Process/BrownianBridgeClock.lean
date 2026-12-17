/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ConditionalExpectation
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.Distributions.GaussianConditioning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Brownian clock of the pinned unit bridge

All conditioning below uses the history of the bridge itself. The original Brownian
filtration is not the appropriate one for the pinned process, which uses the value at time one.
At clock time $u=t/(1-t)$ the normalized bridge is Brownian motion. Its fresh increment is
independent of the bridge history; undoing the scale gives the full Gaussian transition law.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*}

/-- **Pinned unit Brownian bridge.** For any real process $W$, set $Y_t=W_t-tW_1$ on
$0\le t\le1$. This gives the unit bridge from zero to zero when $W$ is standard Brownian motion;
$Y_1=0$ pathwise and $Y_0=W_0$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§8.4, (8.4.3), p. 412](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=420). -/
@[expose] public def pinnedUnitBridge (W : ℝ≥0 → Ω → ℝ) (t : Iic (1 : ℝ≥0)) (ω : Ω) : ℝ :=
  W t ω - ((t : ℝ≥0) : ℝ) * W 1 ω

namespace BridgeClock

noncomputable section

private abbrev I := Iio (1 : ℝ≥0)
private def phi (u : ℝ≥0) : ℝ≥0 := u / (1 + u)
private lemma phi_lt (u : ℝ≥0) : phi u < 1 := (div_lt_one (by positivity)).2 (by simp)
private def psi (t : I) : ℝ≥0 := t.val / (1 - t.val)
private def point (u : ℝ≥0) : I := ⟨phi u, phi_lt u⟩
private abbrev Y (W : ℝ≥0 → Ω → ℝ) (t : I) := pinnedUnitBridge W ⟨t, t.property.le⟩
private abbrev M (W : ℝ≥0 → Ω → ℝ) (t : I) (ω : Ω) := Y W t ω / (1 - ((t : ℝ≥0) : ℝ))
private abbrev Z (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :=
  (1 + (u : ℝ)) * (W (phi u) ω - (phi u : ℝ) * W 1 ω)

private lemma psi_mono : Monotone psi := by
  intro s t h
  unfold psi
  apply (div_le_div_iff₀ (tsub_pos_of_lt (show s.val < (1 : ℝ≥0) from s.property))
    (tsub_pos_of_lt (show t.val < (1 : ℝ≥0) from t.property))).2
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_mul, NNReal.coe_sub t.property.le, NNReal.coe_sub s.property.le,
    NNReal.coe_one]
  have h' : ((s : ℝ≥0) : ℝ) ≤ ((t : ℝ≥0) : ℝ) := h
  linarith

private lemma coe_psi (t : I) : (psi t : ℝ) = ((t : ℝ≥0) : ℝ) / (1 - ((t : ℝ≥0) : ℝ)) := by
  simp only [psi, NNReal.coe_div, NNReal.coe_sub t.property.le, NNReal.coe_one]

private lemma phi_psi (t : I) : phi (psi t) = t := by
  apply NNReal.eq
  have ht : ((t : ℝ≥0) : ℝ) < 1 := t.property
  simp only [phi, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, coe_psi]
  field_simp [sub_ne_zero_of_ne ht.ne']; ring

private lemma psi_point (u : ℝ≥0) : psi (point u) = u := by
  apply NNReal.eq; rw [coe_psi]
  simp only [point, phi, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
  field_simp; ring

private lemma time_change (W : ℝ≥0 → Ω → ℝ) (t : I) : Z W (psi t) = M W t := by
  funext ω; dsimp only [Z, M, Y, pinnedUnitBridge]
  rw [phi_psi, coe_psi]
  have ht : ((t : ℝ≥0) : ℝ) < 1 := t.property
  field_simp [sub_ne_zero_of_ne ht.ne']; ring

variable [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Brownian motion recovered from a unit bridge.** If $W$ is real Brownian motion and
$Y_t=W_t-tW_1$, then $Z_u=(1+u)Y_{u/(1+u)}$ is Brownian motion on $0\le u<\infty$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§8.4, (8.4.3) and Exercise 8.4.2, pp. 412, 416](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424),
for the pinned bridge and the Brownian-to-bridge change of time and scale. Its inverse is
proved here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.from_pinnedUnitBridge
    (hW : IsBrownianReal W P) :
    IsBrownianReal (fun (u : ℝ≥0) ω ↦ (1 + (u : ℝ)) * pinnedUnitBridge W
      ⟨u / (1 + u), (div_le_one (by positivity)).2 (by simp)⟩ ω) P := by
  change IsBrownianReal (Z W) P
  constructor
  · -- Invert time, shift by one, and invert again; at zero the processes agree almost surely.
    apply ((hW.toIsPreBrownianReal.inv.shift 1).inv).congr
    intro u
    obtain rfl | hu := eq_or_ne u 0
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hz
      simp [Z, phi, hz]
    · have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
      have htime : 1 / (1 + 1 / u) = phi u := by
        unfold phi; apply NNReal.eq
        simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add]
        field_simp; ring
      refine ae_of_all _ fun ω ↦ ?_
      change (u : ℝ) * (((1 + 1 / u : ℝ≥0) : ℝ) * W (1 / (1 + 1 / u)) ω -
        ((1 : ℝ≥0) : ℝ) * W (1 / 1) ω) = Z W u ω
      rw [htime]; simp only [Z, phi, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
        div_one, one_mul]
      field_simp; ring
  · filter_upwards [hW.cont] with ω hpath
    have hp : Continuous phi := continuous_id.div₀ (continuous_const.add continuous_id)
      (fun t : ℝ≥0 ↦ by change 1 + t ≠ 0; positivity)
    exact (continuous_const.add NNReal.continuous_coe).mul ((hpath.comp hp).sub
      ((NNReal.continuous_coe.comp hp).mul continuous_const))

omit [MeasurableSpace Ω] in
private lemma unscale (W : ℝ≥0 → Ω → ℝ) (t : I) (ω : Ω) :
    Y W t ω = (1 - ((t : ℝ≥0) : ℝ)) * Z W (psi t) ω := by
  rw [time_change]; change _ = _ * (_ / _)
  have ht : ((t : ℝ≥0) : ℝ) < 1 := t.property
  field_simp [sub_ne_zero_of_ne ht.ne']

private lemma ym (hm : ∀ t, Measurable (W t)) (t : I) : Measurable (Y W t) :=
  (hm _).sub (measurable_const.mul (hm _))

private abbrev hist (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) :=
  Filtration.natural (Y W) (fun t ↦ (ym hm t).stronglyMeasurable)

private lemma independent_clock_increment (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {s t : I} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (M W t - M W s) inferInstance) (hist W hm s) P := by
  have hZ : IsBrownianReal (Z W) P := hW.from_pinnedUnitBridge
  have hZm (u) : Measurable (Z W u) :=
    measurable_const.mul ((hm _).sub (measurable_const.mul (hm _)))
  rw [← time_change W t, ← time_change W s]
  apply indep_of_indep_of_le_right (hZ.toIsPreBrownianReal.indep_natural hZm _ _ (psi_mono hst))
  apply iSup₂_le; intro r hrs; apply Measurable.comap_le
  have h : Measurable[Filtration.natural (Z W) (fun a ↦ (hZm a).stronglyMeasurable) (psi s)]
      (Z W (psi r)) := ((Filtration.stronglyAdapted_natural
        (fun a ↦ (hZm a).stronglyMeasurable)) (psi r)).measurable.mono
          ((Filtration.natural _ _).mono (psi_mono hrs)) le_rfl
  exact (show Y W r = fun ω ↦ (1 - ((r : ℝ≥0) : ℝ)) * Z W (psi r) ω from funext (unscale W r)) ▸
    measurable_const.mul h

/-- **The normalized Brownian bridge is a martingale with unbounded second moments.**
Let $W$ be standard real Brownian motion with measurable coordinates, and put $Y_t=W_t-tW_1$.
For $0\le t<1$, $M_t=Y_t/(1-t)$ is a martingale in the natural filtration of $Y$. Its law is
$N(0,t/(1-t))$ and $E[M_t^2]=t/(1-t)$, so it is not bounded in $L^2$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§8.4, Exercise 8.4.4, p. 416](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424),
which asks for the martingale property and lack of a uniform $L^2$ bound. The marginal law
and exact second moment are made explicit here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.pinnedUnitBridge_martingale
    (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    let Y (t : Iio (1 : ℝ≥0)) := pinnedUnitBridge W ⟨t, t.property.le⟩
    let M (t : Iio (1 : ℝ≥0)) (ω : Ω) := Y t ω / (1 - ((t : ℝ≥0) : ℝ))
    let ℱ := Filtration.natural Y (fun t ↦
      ((hm t).sub (measurable_const.mul (hm 1))).stronglyMeasurable)
    Martingale M ℱ P ∧
      (∀ t : Iio (1 : ℝ≥0), HasLaw (M t) (gaussianReal 0 (t.val / (1 - t.val))) P ∧
        (∫ ω, (M t ω) ^ 2 ∂P) = ((t : ℝ≥0) : ℝ) / (1 - ((t : ℝ≥0) : ℝ))) ∧
      ¬ BddAbove (Set.range (fun t : Iio (1 : ℝ≥0) ↦ ∫ ω, (M t ω) ^ 2 ∂P)) := by
  intro _ _ _
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 1).isProbabilityMeasure
  have hZ : IsBrownianReal (Z W) P := hW.from_pinnedUnitBridge
  have hLaw (t : I) : HasLaw (M W t) (gaussianReal 0 (psi t)) P :=
    time_change W t ▸ hZ.hasLaw_eval _
  have hmean (t : I) : (∫ ω, M W t ω ∂P) = 0 := by
    rw [(hLaw t).integral_eq, integral_id_gaussianReal]
  have hInt (t : I) : Integrable (M W t) P := (time_change W t) ▸ hZ.integrable_eval _
  have hsecond (t : I) : (∫ ω, (M W t ω) ^ 2 ∂P) = (psi t : ℝ) := by
    have hv := (hLaw t).variance_eq
    rwa [variance_eq_integral (hLaw t).aemeasurable, hmean, variance_id_gaussianReal,
      show (fun ω ↦ (M W t ω - 0) ^ 2) = (fun ω ↦ (M W t ω) ^ 2) by simp] at hv
  have hAd : StronglyAdapted (hist W hm) (M W) := fun t ↦
    (((Filtration.stronglyAdapted_natural (fun i ↦ (ym hm i).stronglyMeasurable)) t).measurable.div
      measurable_const).stronglyMeasurable
  refine ⟨⟨hAd, ?_⟩, fun t ↦ ⟨hLaw t, (hsecond t).trans (coe_psi t)⟩, ?_⟩
  · intro s t hst
    have hind := independent_clock_increment hW hm hst
    have hdiff : Measurable (M W t - M W s) := ((ym hm _).div measurable_const).sub
      ((ym hm _).div measurable_const)
    have hc := condExp_indep_eq hdiff.comap_le ((hist W hm).le s)
      (comap_measurable (M W t - M W s)).stronglyMeasurable hind
    have hz : (∫ ω, (M W t - M W s) ω ∂P) = 0 := by
      simp only [Pi.sub_apply, integral_sub (hInt t) (hInt s), hmean, sub_zero]
    rw [hz] at hc
    have hd := (condExp_sub (hInt t) (hInt s) (hist W hm s)).symm.trans hc
    rw [condExp_of_stronglyMeasurable ((hist W hm).le s) (hAd s) (hInt s)] at hd
    exact hd.mono fun ω h ↦ sub_eq_zero.1 h
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have h := hc (Set.mem_range_self (point n))
    change (∫ ω, (M W (point n) ω) ^ 2 ∂P) ≤ c at h
    rw [hsecond, psi_point] at h; exact hn.not_ge h

/-- **Gaussian Markov transition of the unit Brownian bridge.** Let $Y_t=W_t-tW_1$ for standard
real Brownian motion $W$ with measurable coordinates. For $0\le s\le t<1$, the law of $Y_t$
conditional on the entire bridge history through $s$ is Gaussian with mean
$Y_s(1-t)/(1-s)$ and variance $(t-s)(1-t)/(1-s)$. Equivalently, for every Borel $f$ with
$E|f(Y_t)|<\infty$, the conditional expectation of $f(Y_t)$ is its integral against this law.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§8.4, (8.4.4), p. 412](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=420)
and [Exercise 8.4.3, p. 416](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424),
for the finite-dimensional densities and the finite-history Markov exercise;
the variance here follows the covariance computation preceding (8.4.7). The full-history
identity for integrable Borel payoffs includes the degenerate case $s=t$. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.pinnedUnitBridge_transition
    (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) {s t : Iio (1 : ℝ≥0)} (hst : s ≤ t)
    (f : ℝ → ℝ) (hf : Measurable f) :
    let Y (u : Iio (1 : ℝ≥0)) := pinnedUnitBridge W ⟨u, u.property.le⟩
    let ℱ := Filtration.natural Y (fun u ↦
      ((hm u).sub (measurable_const.mul (hm 1))).stronglyMeasurable)
    let c := (1 - ((t : ℝ≥0) : ℝ)) / (1 - ((s : ℝ≥0) : ℝ))
    let v := (t.val - s.val) * (1 - t.val) / (1 - s.val)
    Integrable (fun ω ↦ f (Y t ω)) P → P[fun ω ↦ f (Y t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ ∫ y, f y ∂gaussianReal (c * Y s ω) v := by
  intro _ _ c v hInt
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 1).isProbabilityMeasure
  let F := hist W hm
  let H (ω : Ω) (i : Set.Iic s) := Y W i.val ω
  let a := 1 - ((t : ℝ≥0) : ℝ)
  let D (ω : Ω) := a * ((M W t - M W s) ω)
  have hH : Measurable H := measurable_pi_iff.2 fun _ ↦ ym hm _
  have hD : Measurable D := measurable_const.mul (((ym hm t).div measurable_const).sub
    ((ym hm s).div measurable_const))
  have hF : MeasurableSpace.comap H MeasurableSpace.pi = F s :=
    (Filtration.natural_eq_comap _ _ s).symm
  have hi : IndepFun H D P := by
    rw [IndepFun_iff_Indep, hF]; apply indep_of_indep_of_le_right
      (independent_clock_increment hW hm hst).symm
    exact (measurable_const.mul (comap_measurable (M W t - M W s))).comap_le
  have hZ : IsBrownianReal (Z W) P := hW.from_pinnedUnitBridge
  have hN := hZ.hasLaw_sub (psi t) (psi s)
  rw [time_change W t, time_change W s] at hN
  have hnoise : HasLaw D (gaussianReal 0 v) P := by
    have hl := gaussianReal_const_mul hN a
    have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * nndist (psi t).val (psi s).val = v := by
      apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_mk, coe_nndist, Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr (show (psi s).val ≤ (psi t).val from psi_mono hst))]
      change a ^ 2 * ((psi t : ℝ) - (psi s : ℝ)) = (v : ℝ)
      rw [coe_psi, coe_psi]
      simp only [v, a, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub (show s.val ≤ t.val from hst),
        NNReal.coe_sub s.property.le, NNReal.coe_sub t.property.le, NNReal.coe_one]
      have hs : ((s : ℝ≥0) : ℝ) < 1 := s.property
      have ht : ((t : ℝ≥0) : ℝ) < 1 := t.property
      field_simp [sub_ne_zero_of_ne hs.ne', sub_ne_zero_of_ne ht.ne']; ring
    rw [mul_zero, hvar] at hl; exact hl
  let signal (z : Set.Iic s → ℝ) := c * z ⟨s, le_rfl⟩
  have hmSig : Measurable signal := measurable_const.mul (measurable_pi_apply _)
  have hx : (fun ω ↦ signal (H ω) + D ω) = Y W t := by
    funext ω
    change c * Y W s ω + a * (M W t ω - M W s ω) = Y W t ω
    dsimp only [c, a, M]
    have hs : ((s : ℝ≥0) : ℝ) < 1 := s.property
    have ht : ((t : ℝ≥0) : ℝ) < 1 := t.property
    field_simp [sub_ne_zero_of_ne hs.ne', sub_ne_zero_of_ne ht.ne']; ring
  have hk := MetaMathlibExt.condDistrib_add_of_indepFun hH hD hi hmSig
  rw [hx, hnoise.map_eq] at hk
  have h := condExp_ae_eq_integral_condDistrib hH (ym hm t).aemeasurable hf.stronglyMeasurable hInt
  rw [hF] at h
  refine h.trans ?_
  filter_upwards [ae_of_ae_map hH.aemeasurable hk] with ω he
  rw [he, MetaMathlibExt.noiseKernel_apply]
  have hl := gaussianReal_const_add (HasLaw.id (μ := gaussianReal 0 v)) (signal (H ω))
  simpa only [id_eq, zero_add] using congrArg (fun μ : Measure ℝ ↦ ∫ y, f y ∂μ) hl.map_eq

end
end BridgeClock
end ProbabilityTheory
