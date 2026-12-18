/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.OpinionDrivenSIS
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LinearizedInstability

/-!
# Second transcritical bifurcation in the opinion-driven SIS model

`WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted.transcritical_at_betaStar` proves the
local branch and equilibrium classification at the second threshold, instability below it,
and Lyapunov stability and convergence above it. The proof extends the opinion nullcline
through zero, inverts its transmissibility parametrization, and uses planar linearization.
The statement retains the original parameter set's two-root hypothesis.

## Main results

* `WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted.transcritical_at_betaStar`.

## References

* M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
  arXiv:2410.12993, §IV-A, Theorem IV.3.
-/

namespace WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted

open Set Filter Topology
open Domains.Biology.Epidemiology.OpinionDrivenSIS
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Dynamics.PlanarStability

private theorem analyticAt_artanh (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    AnalyticAt ℝ Real.artanh x := by
  have hden : 1 - x ≠ 0 := by linarith [hx.2]
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hq : AnalyticAt ℝ (fun y : ℝ => (1 + y) / (1 - y)) x :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hden
  have ha : AnalyticAt ℝ (fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y))) x :=
    analyticAt_const.mul (hq.log hpos)
  apply ha.congr
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩).symm

private theorem hasDerivAt_artanh_zero : HasDerivAt Real.artanh 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  simpa only [slope_fun_def_field, Real.artanh_zero, sub_zero] using Real.tendsto_artanh_div_self

private noncomputable def artanhRatio : ℝ → ℝ := dslope Real.artanh 0

private theorem artanhRatio_zero : artanhRatio 0 = 1 := by
  rw [artanhRatio, dslope_same, hasDerivAt_artanh_zero.deriv]

private theorem artanhRatio_of_ne (x : ℝ) (hx : x ≠ 0) :
    artanhRatio x = Real.artanh x / x := by
  simp [artanhRatio, dslope_of_ne _ hx, slope, div_eq_mul_inv, mul_comm]

private theorem analyticAt_artanhRatio (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    AnalyticAt ℝ artanhRatio x := (analyticAt_artanh x hx).dslope 0

private theorem artanhRatio_even (x : ℝ) : artanhRatio (-x) = artanhRatio x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [artanhRatio_of_ne _ (neg_ne_zero.mpr hx), artanhRatio_of_ne _ hx,
      Real.artanh_neg_eq_neg_artanh, neg_div_neg_eq]

private theorem hasDerivAt_artanhRatio_zero : HasDerivAt artanhRatio 0 0 := by
  have hd := (analyticAt_artanhRatio 0 (by norm_num)).differentiableAt.hasDerivAt
  have hdneg : HasDerivAt artanhRatio (deriv artanhRatio 0) (-0) := by simpa using hd
  have hn := hdneg.comp 0 (hasDerivAt_neg (0 : ℝ))
  have he : HasDerivAt artanhRatio (deriv artanhRatio 0 * -1) 0 := by
    simpa only [neg_zero, Function.comp_def, artanhRatio_even] using hn
  have hz : deriv artanhRatio 0 = 0 := by linarith [hd.unique he]
  simpa only [hz] using hd

private noncomputable def branchParameter (P : Params) (x : ℝ) : ℝ :=
  P.delta * P.kp / ((1 + x) * (P.kp - artanhRatio x + P.kx * x ^ 2 + P.u0))

private theorem branchParameter_zero (P : Params) : branchParameter P 0 = P.betaStar := by
  simp [branchParameter, artanhRatio_zero, Params.betaStar]

private theorem hasStrictDerivAt_branchParameter_zero (P : Params)
    (hA : 1 < P.kp + P.u0) : HasStrictDerivAt (branchParameter P) (-P.betaStar) 0 := by
  have hA0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hden : (1 + (0 : ℝ)) * (P.kp - artanhRatio 0 + P.kx * 0 ^ 2 + P.u0) ≠ 0 := by
    simpa [artanhRatio_zero] using hA0.ne'
  have ha := analyticAt_artanhRatio 0 (by norm_num)
  have hq : AnalyticAt ℝ (branchParameter P) 0 :=
    analyticAt_const.div ((analyticAt_const.add analyticAt_id).mul
      (((analyticAt_const.sub ha).add (analyticAt_const.mul (analyticAt_id.pow 2))).add
        analyticAt_const)) hden
  have hd := ((hasDerivAt_const 0 P.kp).sub hasDerivAt_artanhRatio_zero).add
    ((hasDerivAt_const 0 P.kx).mul (hasDerivAt_pow 2 (0 : ℝ)))
  have he := (hasDerivAt_const 0 (P.delta * P.kp)).div
    (((hasDerivAt_const 0 1).add (hasDerivAt_id 0)).mul (hd.add (hasDerivAt_const 0 P.u0))) hden
  have he' : HasDerivAt (branchParameter P) (-P.betaStar) 0 := by
    convert he using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, artanhRatio_zero,
        Params.betaStar]
      norm_num
      field_simp [hA0.ne']
  exact hq.contDiffAt.hasStrictDerivAt he' (by norm_num : (1 : WithTop ℕ∞) ≠ 0)

private theorem exists_local_branch (P : Params) (hδ : 0 < P.delta)
    (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) :
    ∃ ε > 0, ∃ a > 0, ∃ xb : ℝ → ℝ,
      ContinuousOn xb (Ioo (P.betaStar - ε) (P.betaStar + ε)) ∧ xb P.betaStar = 0 ∧
      (∀ b ∈ Ioo (P.betaStar - ε) P.betaStar, 0 < xb b) ∧
      (∀ b ∈ Ioo P.betaStar (P.betaStar + ε), xb b < 0) ∧
      ∀ b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε),
        |xb b| < a ∧ branchParameter P (xb b) = b ∧
        ∀ x : ℝ, |x| < a → branchParameter P x = b → x = xb b := by
  have hkp : 0 < P.kp := by linarith
  have hA0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hbs : 0 < P.betaStar := div_pos (mul_pos hδ hkp) hA0
  have hd := hasStrictDerivAt_branchParameter_zero P hA
  have hne : -P.betaStar ≠ 0 := neg_ne_zero.mpr hbs.ne'
  let e := (hd.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph (branchParameter P)
  have he0 : (0 : ℝ) ∈ e.source :=
    (hd.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
  have heb : P.betaStar ∈ e.target := by
    have hh := e.map_source he0
    change branchParameter P 0 ∈ e.target at hh
    simpa only [branchParameter_zero] using hh
  let xb : ℝ → ℝ := e.symm
  have hxb0 : xb P.betaStar = 0 := by
    rw [← branchParameter_zero P]
    exact e.left_inv he0
  have hds : ContinuousAt (dslope (branchParameter P) 0) 0 :=
    continuousAt_dslope_same.mpr hd.hasDerivAt.differentiableAt
  have hds0 : dslope (branchParameter P) 0 0 < 0 := by
    rw [dslope_same, hd.hasDerivAt.deriv]
    exact neg_neg_of_pos hbs
  have hsource : {x : ℝ | x ∈ e.source ∧ dslope (branchParameter P) 0 x < 0} ∈ 𝓝 0 :=
    inter_mem (e.open_source.mem_nhds he0) (hds.eventually (gt_mem_nhds hds0))
  obtain ⟨a₀, ha₀, hball⟩ := Metric.mem_nhds_iff.mp hsource
  let a := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have hasource (x : ℝ) (hx : |x| < a) : x ∈ e.source ∧ dslope (branchParameter P) 0 x < 0 :=
    hball (by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hx.trans_le (min_le_left _ _))
  have hxbc : ContinuousAt xb P.betaStar := e.continuousAt_symm heb
  have hbnear : {b : ℝ | b ∈ e.target ∧ |xb b| < a} ∈ 𝓝 P.betaStar := by
    have hh : ∀ᶠ b in 𝓝 P.betaStar, |xb b| < a := by
      have hc : ContinuousAt (fun b => |xb b|) P.betaStar := hxbc.abs
      have hval : |xb P.betaStar| < a := by simpa [hxb0] using ha
      exact hc.eventually (gt_mem_nhds hval)
    exact inter_mem (e.open_target.mem_nhds heb) hh
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hbnear
  have hbmem (b : ℝ) (hb : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε)) :
      b ∈ e.target ∧ |xb b| < a := by
    apply hεball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  have heq (b : ℝ) (hb : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε)) :
      branchParameter P (xb b) = b := e.right_inv (hbmem b hb).1
  have hslope (b : ℝ) (hb : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε)) :
      xb b * dslope (branchParameter P) 0 (xb b) = b - P.betaStar := by
    have hh := sub_smul_dslope (branchParameter P) 0 (xb b)
    simpa only [sub_zero, smul_eq_mul, heq b hb, branchParameter_zero] using hh
  refine ⟨ε, hε, a, ha, xb, e.continuousOn_symm.mono (fun b hb => (hbmem b hb).1), hxb0,
    ?_, ?_, ?_⟩
  · intro b hb
    have hb' : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε) :=
      ⟨hb.1, hb.2.trans (lt_add_of_pos_right _ hε)⟩
    have hh := hslope b hb'
    have hneg := (hasource (xb b) (hbmem b hb').2).2
    nlinarith [hb.2]
  · intro b hb
    have hb' : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε) :=
      ⟨(sub_lt_self _ hε).trans hb.1, hb.2⟩
    have hh := hslope b hb'
    have hneg := (hasource (xb b) (hbmem b hb').2).2
    nlinarith [hb.1]
  · intro b hb
    refine ⟨(hbmem b hb).2, heq b hb, ?_⟩
    intro x hx he
    exact e.injOn (hasource x hx).1 (e.map_target (hbmem b hb).1) (he.trans (heq b hb).symm)

private theorem rootFunction_zero_iff_branchParameter (P : Params) (hδ : 0 < P.delta)
    (hkp : 0 < P.kp) (b x : ℝ) (hb : 0 < b) (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    (P.withBeta b).rootFunction x = 0 ↔ branchParameter P x = b := by
  let D := (1 + x) * (P.kp - artanhRatio x + P.kx * x ^ 2 + P.u0)
  have hn : P.delta * P.kp ≠ 0 := (mul_pos hδ hkp).ne'
  have hf : (P.withBeta b).rootFunction x =
      (P.delta * P.kp - b * D) / (P.kp * b * (1 + x)) := by
    simp only [Params.rootFunction, Params.opinionNullcline, Params.withBeta]
    rw [← artanhRatio_of_ne x hx]
    dsimp [D]
    field_simp
    ring
  have hden : P.kp * b * (1 + x) ≠ 0 := mul_ne_zero (mul_ne_zero hkp.ne' hb.ne') hx1
  rw [hf, div_eq_zero_iff, or_iff_left hden]
  change P.delta * P.kp - b * D = 0 ↔ P.delta * P.kp / D = b
  constructor
  · intro h
    have hD : D ≠ 0 := by
      intro hz
      rw [hz, mul_zero, sub_zero] at h
      exact hn h
    rw [div_eq_iff hD]
    linarith
  · intro h
    have hD : D ≠ 0 := by
      intro hz
      rw [hz, div_zero] at h
      exact hb.ne' h.symm
    have hh := (div_eq_iff hD).mp h
    linarith

private theorem exists_equilibrium_radius (P : Params) (hδ : 0 < P.delta)
    (hτ : 0 < P.tau) (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (a : ℝ) (ha : 0 < a) :
    ∃ r > 0, ∀ b : ℝ, 0 < b → ∀ xb : ℝ,
      branchParameter P xb = b →
      (∀ x : ℝ, |x| < a → branchParameter P x = b → x = xb) →
      ∀ z : Fin 2 → ℝ, ‖z - (P.withBeta P.betaStar).iee‖ < r →
        ((P.withBeta b).field z = 0 ↔
          z = (P.withBeta b).iee ∨ z = (P.withBeta b).oee xb) := by
  have hkp : 0 < P.kp := by linarith
  have hA0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hbs : 0 < P.betaStar := div_pos (mul_pos hδ hkp) hA0
  have hδbs : P.delta < P.betaStar := by
    rw [Params.betaStar, lt_div_iff₀ hA0]
    nlinarith
  have hpstar : 0 < 1 - P.delta / P.betaStar := by
    rw [sub_pos, div_lt_one hbs]
    exact hδbs
  let r := min a (min (1 / 2) (1 - P.delta / P.betaStar)) / 2
  have hr : 0 < r := half_pos (lt_min ha (lt_min (by norm_num) hpstar))
  have hra : r < a := by
    dsimp [r]
    linarith [min_le_left a (min (1 / 2) (1 - P.delta / P.betaStar))]
  have hrp : r < 1 - P.delta / P.betaStar := by
    have hh := (min_le_right a (min (1 / 2) (1 - P.delta / P.betaStar))).trans
      (min_le_right (1 / 2) (1 - P.delta / P.betaStar))
    dsimp [r]
    linarith
  refine ⟨r, hr, ?_⟩
  intro b hb xb hxb huniq z hz
  have hz0 : |z 0 - (1 - P.delta / P.betaStar)| < r := by
    have hh := (norm_le_pi_norm (z - (P.withBeta P.betaStar).iee) 0).trans_lt hz
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Params.iee, Params.withBeta,
      Matrix.cons_val_zero] using hh
  have hz1 : |z 1| < a := by
    have hh := (norm_le_pi_norm (z - (P.withBeta P.betaStar).iee) 1).trans_lt hz
    have hh' : |z 1| < r := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, Params.iee, Params.withBeta,
        Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using hh
    exact hh'.trans hra
  have hp : z 0 ≠ 0 := by
    have hh := (abs_lt.mp hz0).1
    linarith
  constructor
  · intro hf
    by_cases hx : z 1 = 0
    · left
      have hi := (field_eq_zero_iff (P.withBeta b) z).mp hf
      have he : z 0 = 1 - P.delta / b := by
        have hh := hi.1
        simp only [Params.infectionRate, Params.withBeta, hx, add_zero, mul_one] at hh
        have hfac : z 0 * (b * (1 - z 0) - P.delta) = 0 := by linarith
        have hg := (mul_eq_zero.mp hfac).resolve_left hp
        field_simp
        linarith
      ext i
      fin_cases i
      · exact he
      · exact hx
    · have hs := (field_eq_zero_iff_of_ne_zero (P.withBeta b) hb.ne' hτ.ne' hkp.ne' hp hx).mp hf
      have hq := (rootFunction_zero_iff_branchParameter P hδ hkp b (z 1) hb hx
        (by linarith [hs.1.1])).mp hs.2.1
      have he := huniq (z 1) hz1 hq
      right
      ext i
      fin_cases i
      · change z 0 = (P.withBeta b).nullclinePrevalence xb
        simpa only [he] using hs.2.2
      · exact he
  · rintro (he | he)
    · rw [he]
      exact field_iee (P.withBeta b) hb.ne'
    · by_cases hx : xb = 0
      · rw [he, hx]
        have hee : (P.withBeta b).oee 0 = (P.withBeta b).iee := by
          simp only [Params.oee, Params.nullclinePrevalence, Params.iee, add_zero, mul_one]
        rw [hee]
        exact field_iee (P.withBeta b) hb.ne'
      · have hxz : z 1 = xb := congrFun he 1
        have hxbound : |xb| < 1 := by
          have hh := (norm_le_pi_norm (z - (P.withBeta P.betaStar).iee) 1).trans_lt hz
          have hh' : |xb| < r := by
            simpa only [Real.norm_eq_abs, Pi.sub_apply, Params.iee, Params.withBeta,
              Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, hxz] using hh
          have hr1 : r < 1 := by
            have hh := (min_le_right a (min (1 / 2) (1 - P.delta / P.betaStar))).trans
              (min_le_left (1 / 2) (1 - P.delta / P.betaStar))
            dsimp [r]
            linarith
          exact hh'.trans hr1
        have hxI : xb ∈ Ioo (-1) 1 := abs_lt.mp hxbound
        have hf := (rootFunction_zero_iff_branchParameter P hδ hkp b xb hb hx
          (by linarith [hxI.1])).mpr hxb
        apply (field_eq_zero_iff_of_ne_zero (P.withBeta b) hb.ne' hτ.ne' hkp.ne' hp
          (hxz ▸ hx)).mpr
        refine ⟨hxz ▸ hxI, hxz ▸ hf, ?_⟩
        simpa only [Params.oee, Matrix.cons_val_zero, hxz] using congrFun he 0

private noncomputable def fieldJacobian (P : Params) (z : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.beta * (1 + z 1) * (1 - 2 * z 0) - P.delta, P.beta * (1 - z 0) * z 0;
    (1 - Real.tanh (P.urgency (z 0) (z 1) * z 1) ^ 2) * P.kp * z 1 / P.tau,
    (-1 + (1 - Real.tanh (P.urgency (z 0) (z 1) * z 1) ^ 2) *
      (P.urgency (z 0) (z 1) + 2 * P.kx * z 1 ^ 2)) / P.tau]

private theorem hasFDerivAt_field (P : Params) (z : Fin 2 → ℝ) :
    HasFDerivAt P.field (LinearMap.toContinuousLinearMap (Matrix.toLin' (fieldJacobian P z)))
      z := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (fun y => P.field y 0) _ _
    change HasFDerivAt (fun y : Fin 2 → ℝ => P.infectionRate (y 0) (y 1)) _ _
    unfold Params.infectionRate
    convert ((((hY.const_add 1).const_mul P.beta).fun_mul (hX.const_sub 1)).fun_mul hX).fun_sub
      (hX.const_mul P.delta) using 1
    ext v
    simp [fieldJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun y => P.field y 1) _ _
    change HasFDerivAt (fun y : Fin 2 → ℝ => P.opinionRate (y 0) (y 1)) _ _
    simp only [Params.opinionRate, Params.urgency, div_eq_mul_inv]
    have hg := (((hX.const_mul P.kp).fun_add ((hY.pow 2).const_mul P.kx)).add_const
      P.u0).fun_mul hY
    have ht := (Real.hasDerivAt_tanh _).comp_hasFDerivAt z hg
    convert (hY.fun_neg.fun_add ht).mul_const P.tau⁻¹ using 1
    all_goals try rfl
    ext v
    simp [fieldJacobian, Params.urgency, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

private theorem artanhRatio_deriv_identity (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    (1 - x ^ 2) * (artanhRatio x + x * deriv artanhRatio x) = 1 := by
  have hprod (y : ℝ) : y * artanhRatio y = Real.artanh y := by
    simpa only [artanhRatio, sub_zero, smul_eq_mul, Real.artanh_zero] using
      sub_smul_dslope Real.artanh 0 y
  have hd := (analyticAt_artanhRatio x hx).differentiableAt.hasDerivAt
  have ht := (Real.hasDerivAt_tanh (x * artanhRatio x)).comp x ((hasDerivAt_id x).mul hd)
  have heq : (fun y => Real.tanh (y * artanhRatio y)) =ᶠ[𝓝 x] (fun y => y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [hprod, Real.tanh_artanh hy]
  have hh := (ht.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id x)
  simpa only [hprod, Real.tanh_artanh hx, one_mul, id_eq] using hh

private noncomputable def branchPrevalence (P : Params) (x : ℝ) : ℝ :=
  (P.withBeta (branchParameter P x)).nullclinePrevalence x

private noncomputable def reducedJacobian (P : Params) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-branchParameter P x * (1 + x) * branchPrevalence P x,
    branchParameter P x * (1 - branchPrevalence P x) * branchPrevalence P x;
    P.kp * x * (1 - x ^ 2) / P.tau,
    -x * (1 - x ^ 2) * (deriv artanhRatio x - 2 * P.kx * x) / P.tau]

private theorem fieldJacobian_eq_reduced (P : Params) (hδ : 0 < P.delta)
    (hkp : 0 < P.kp) (x : ℝ) (hx0 : x ≠ 0) (hx : x ∈ Ioo (-1) 1)
    (hb : 0 < branchParameter P x) :
    fieldJacobian (P.withBeta (branchParameter P x))
      ((P.withBeta (branchParameter P x)).oee x) = reducedJacobian P x := by
  let b := branchParameter P x
  let p := branchPrevalence P x
  have hbx : b * (1 + x) ≠ 0 := mul_ne_zero hb.ne' (by linarith [hx.1])
  have hp : p = 1 - P.delta / (b * (1 + x)) := rfl
  have hinf : b * (1 + x) * (1 - p) = P.delta := by
    rw [hp, sub_sub_cancel, mul_comm, div_mul_cancel₀ _ hbx]
  have hr := (rootFunction_zero_iff_branchParameter P hδ hkp b x hb hx0
    (by linarith [hx.1])).mpr rfl
  have hu : P.urgency p x = artanhRatio x := by
    simp only [Params.rootFunction, Params.opinionNullcline, Params.withBeta] at hr
    rw [← artanhRatio_of_ne x hx0] at hr
    have hδp : P.delta / (b * (1 + x)) = 1 - p := by linarith [hp]
    rw [hδp] at hr
    unfold Params.urgency
    field_simp at hr
    nlinarith
  have ht : Real.tanh (P.urgency p x * x) = x := by
    rw [hu, artanhRatio_of_ne x hx0, div_mul_cancel₀ _ hx0, Real.tanh_artanh hx]
  have hid := artanhRatio_deriv_identity x hx
  ext i j
  fin_cases i <;> fin_cases j
  · change b * (1 + x) * (1 - 2 * p) - P.delta = -b * (1 + x) * p
    linear_combination hinf
  · rfl
  · change (1 - Real.tanh (P.urgency p x * x) ^ 2) * P.kp * x / P.tau =
      P.kp * x * (1 - x ^ 2) / P.tau
    rw [ht]
    ring
  · change (-1 + (1 - Real.tanh (P.urgency p x * x) ^ 2) *
      (P.urgency p x + 2 * P.kx * x ^ 2)) / P.tau =
        -x * (1 - x ^ 2) * (deriv artanhRatio x - 2 * P.kx * x) / P.tau
    rw [ht, hu]
    congr 1
    nlinarith [hid]

private noncomputable def determinantCoefficient (P : Params) (x : ℝ) : ℝ :=
  branchParameter P x * branchPrevalence P x * (1 - x ^ 2) / P.tau *
    ((1 + x) * (deriv artanhRatio x - 2 * P.kx * x) - P.kp * (1 - branchPrevalence P x))

private theorem det_reducedJacobian (P : Params) (x : ℝ) :
    (reducedJacobian P x).det = x * determinantCoefficient P x := by
  rw [reducedJacobian, Matrix.det_fin_two_of]
  unfold determinantCoefficient
  ring

private theorem exists_stability_radius (P : Params) (hδ : 0 < P.delta)
    (hτ : 0 < P.tau) (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) :
    ∃ a > 0, ∀ x : ℝ, |x| < a →
      x ∈ Ioo (-1) 1 ∧ 0 < branchParameter P x ∧
      0 < branchPrevalence P x ∧ branchPrevalence P x < 1 ∧
      (reducedJacobian P x).trace < 0 ∧ determinantCoefficient P x < 0 := by
  have hkp : 0 < P.kp := by linarith
  have hA0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hbs : 0 < P.betaStar := div_pos (mul_pos hδ hkp) hA0
  have hδbs : P.delta < P.betaStar := by
    rw [Params.betaStar, lt_div_iff₀ hA0]
    nlinarith
  have hpstar : 0 < 1 - P.delta / P.betaStar := by
    rw [sub_pos, div_lt_one hbs]
    exact hδbs
  have hpstar1 : 1 - P.delta / P.betaStar < 1 := by
    have hh := div_pos hδ hbs
    linarith
  have hbcont : ContinuousAt (branchParameter P) 0 :=
    (hasStrictDerivAt_branchParameter_zero P hA).hasDerivAt.continuousAt
  have hpcont : ContinuousAt (branchPrevalence P) 0 :=
    continuousAt_const.sub (continuousAt_const.div
      (hbcont.mul (continuousAt_const.add continuousAt_id))
      (by simpa only [branchParameter_zero, add_zero, mul_one, Params.withBeta] using hbs.ne'))
  have hdcont : ContinuousAt (deriv artanhRatio) 0 :=
    (analyticAt_artanhRatio 0 (by norm_num)).deriv.continuousAt
  have htcont : ContinuousAt (fun x => (reducedJacobian P x).trace) 0 := by
    simp only [reducedJacobian, Matrix.trace_fin_two_of]
    fun_prop
  have hccont : ContinuousAt (determinantCoefficient P) 0 := by
    unfold determinantCoefficient
    fun_prop
  have hp0 : branchPrevalence P 0 = 1 - P.delta / P.betaStar := by
    simp [branchPrevalence, Params.nullclinePrevalence, Params.withBeta, branchParameter_zero]
  have hd0 : deriv artanhRatio 0 = 0 := hasDerivAt_artanhRatio_zero.deriv
  have ht0 : (reducedJacobian P 0).trace < 0 := by
    simpa [reducedJacobian, Matrix.trace_fin_two_of, branchParameter_zero, hp0]
      using neg_neg_of_pos (mul_pos hbs hpstar)
  have hc0 : determinantCoefficient P 0 < 0 := by
    simp only [determinantCoefficient, branchParameter_zero, hp0, hd0]
    norm_num
    positivity
  have he : ∀ᶠ x in 𝓝 (0 : ℝ),
      x ∈ Ioo (-1) 1 ∧ 0 < branchParameter P x ∧
      0 < branchPrevalence P x ∧ branchPrevalence P x < 1 ∧
      (reducedJacobian P x).trace < 0 ∧ determinantCoefficient P x < 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1),
      hbcont.eventually (lt_mem_nhds (by simpa only [branchParameter_zero] using hbs)),
      hpcont.eventually (Ioo_mem_nhds (by simpa only [hp0] using hpstar)
        (by simpa only [hp0] using hpstar1)), htcont.eventually (gt_mem_nhds ht0),
      hccont.eventually (gt_mem_nhds hc0)] with x hx hb hp ht hc
    exact ⟨hx, hb, hp.1, hp.2, ht, hc⟩
  obtain ⟨a, ha, hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨a, ha, fun x hx => hs ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hx

private theorem branch_stability (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (x : ℝ) (hx0 : x ≠ 0) (hx : x ∈ Ioo (-1) 1)
    (hb : 0 < branchParameter P x) (hp : 0 < branchPrevalence P x)
    (hp1 : branchPrevalence P x < 1) (ht : (reducedJacobian P x).trace < 0)
    (hc : determinantCoefficient P x < 0) :
    (0 < x → ¬ IsLyapunovStable (P.withBeta (branchParameter P x)).field
      ((P.withBeta (branchParameter P x)).oee x)) ∧
    (x < 0 → IsLocallyExponentiallyStable (P.withBeta (branchParameter P x)).field
      ((P.withBeta (branchParameter P x)).oee x)) := by
  let Q := P.withBeta (branchParameter P x)
  have hf : Q.field (Q.oee x) = 0 := by
    apply (field_eq_zero_iff_of_ne_zero Q hb.ne' hτ.ne' hkp.ne' hp.ne' hx0).mpr
    refine ⟨hx, ?_, rfl⟩
    exact (rootFunction_zero_iff_branchParameter P hδ hkp (branchParameter P x) x hb hx0
      (by linarith [hx.1])).mpr rfl
  have hJ : HasFDerivAt Q.field
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (reducedJacobian P x))) (Q.oee x) := by
    have hh := hasFDerivAt_field Q (Q.oee x)
    rwa [fieldJacobian_eq_reduced P hδ hkp x hx0 hx hb] at hh
  constructor
  · intro hxpos
    have hdet : (reducedJacobian P x).det < 0 := by
      rw [det_reducedJacobian]
      exact mul_neg_of_pos_of_neg hxpos hc
    have hs : ∀ᶠ y in 𝓝 (Q.oee x), ∃ z : ℝ → Fin 2 → ℝ,
        z 0 = y ∧ IsForwardSolution Q.field z := by
      have hp' : (Q.oee x) 0 ∈ Ioo 0 1 := ⟨hp, hp1⟩
      have hx' : (Q.oee x) 1 ∈ Ioo (-1) 1 := hx
      filter_upwards [(continuous_apply 0).continuousAt.eventually
        (Ioo_mem_nhds hp'.1 hp'.2), (continuous_apply 1).continuousAt.eventually
        (Ioo_mem_nhds hx'.1 hx'.2)] with y hy0 hy1
      obtain ⟨z, hz0, hzf, _⟩ := exists_isForwardSolution Q hδ.le hτ
        (mem_stateSquare.mpr ⟨⟨hy0.1.le, hy0.2.le⟩, ⟨hy1.1.le, hy1.2.le⟩⟩)
      exact ⟨z, hz0, hzf⟩
    exact LinearizedInstability.not_isLyapunovStable_of_hasFDerivAt hf (contDiff_field Q) hJ
      ((exists_spectrum_re_pos_iff _).mpr (Or.inr hdet)) hs
  · intro hxneg
    apply LinearizedStability.globalSolution_decay_of_hasFDerivAt hf hJ
    apply (isHurwitz_iff_trace_neg_and_det_pos _).mpr
    refine ⟨ht, ?_⟩
    rw [det_reducedJacobian]
    exact mul_pos_of_neg_of_neg hxneg hc

private theorem local_asymptotic_of_exponential (f : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (xs : Fin 2 → ℝ) (h : IsLocallyExponentiallyStable f xs) :
    IsLyapunovStable f xs ∧ ∃ ρ > 0, ∀ z : ℝ → Fin 2 → ℝ,
      IsForwardSolution f z → ‖z 0 - xs‖ < ρ → Tendsto z atTop (𝓝 xs) := by
  refine ⟨h.isLyapunovStable, ?_⟩
  obtain ⟨ρ, C, α, hρ, _, hα, hdec⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  intro z hz hz0
  have hmul : Tendsto (fun t : ℝ => α * t) atTop atTop :=
    tendsto_id.const_mul_atTop hα
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(α * t)) * ‖z 0 - xs‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hexp.const_mul C).mul_const ‖z 0 - xs‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (z t - xs))
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hdec z hz hz0 t ht) hlim

/-- **Second transcritical bifurcation at `β̄ = β̄*`.** Let `δ > 0`, `τ_x > 0`, `0 ≤ k_x < 1 / 3`,
`0 ≤ u_0 < 1`, `k_p + u_0 > 1` and `β̄* = δ k_p / (k_p - 1 + u_0) < 1`, and suppose that, at the
transmissibility `β̄` of `P`, the roots of `f₂` in `(-1, 1) \ {0}` are exactly `x*₋ ≤ x*₊`. There
are `ε, r > 0` and a function `x_b`, continuous on `(β̄* - ε, β̄* + ε)` with `x_b(β̄*) = 0`,
`x_b(β̄) > 0` for `β̄* - ε < β̄ < β̄*` and `x_b(β̄) < 0` for `β̄* < β̄ < β̄* + ε`, such that for
every `β̄ ∈ (β̄* - ε, β̄* + ε)`:

* the equilibria `z` with `‖z - (1 - δ / β̄*, 0)‖ < r` are exactly the IEE `(1 - δ / β̄, 0)` and
  the opinionated state `(1 - δ / (β̄ (1 + x_b(β̄))), x_b(β̄))`;
* for `β̄ < β̄*` the opinionated state is not Lyapunov stable;
* for `β̄ > β̄*` the opinionated state (the risk-averse `OEE⁻`) is locally asymptotically stable:
  it is Lyapunov stable, and every forward solution starting close enough to it converges to it.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.3. -/
public theorem transcritical_at_betaStar (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkx0 : 0 ≤ P.kx) (hkx : P.kx < 1 / 3) (hu0 : 0 ≤ P.u0) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs1 : P.betaStar < 1)
    (hroots : ∃ xm xp : ℝ, xm ≤ xp ∧ P.opinionatedRoots = {xm, xp}) :
    ∃ ε > 0, ∃ r > 0, ∃ xb : ℝ → ℝ,
      ContinuousOn xb (Ioo (P.betaStar - ε) (P.betaStar + ε)) ∧ xb P.betaStar = 0 ∧
      (∀ b ∈ Ioo (P.betaStar - ε) P.betaStar, 0 < xb b) ∧
      (∀ b ∈ Ioo P.betaStar (P.betaStar + ε), xb b < 0) ∧
      ∀ b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε),
        (∀ z : Fin 2 → ℝ, ‖z - (P.withBeta P.betaStar).iee‖ < r →
          ((P.withBeta b).field z = 0 ↔
            z = (P.withBeta b).iee ∨ z = (P.withBeta b).oee (xb b))) ∧
        (b < P.betaStar → ¬ IsLyapunovStable (P.withBeta b).field ((P.withBeta b).oee (xb b))) ∧
        (P.betaStar < b →
          IsLyapunovStable (P.withBeta b).field ((P.withBeta b).oee (xb b)) ∧
          ∃ ρ > 0, ∀ z : ℝ → Fin 2 → ℝ, IsForwardSolution (P.withBeta b).field z →
            ‖z 0 - (P.withBeta b).oee (xb b)‖ < ρ →
              Tendsto z atTop (𝓝 ((P.withBeta b).oee (xb b))))
 := by
  obtain ⟨xm, xp, horder, hroots⟩ := hroots
  have hkp : 0 < P.kp := by linarith
  have hA0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hbs : 0 < P.betaStar := div_pos (mul_pos hδ hkp) hA0
  obtain ⟨ε₀, hε₀, a, ha, xb, hcont, hzero, hpos, hneg, hbranch⟩ :=
    exists_local_branch P hδ hu1 hA
  obtain ⟨r₀, hr₀, hclass⟩ := exists_equilibrium_radius P hδ hτ hu1 hA a ha
  have hxm : xm ∈ P.opinionatedRoots := by rw [hroots]; simp
  have hxp : xp ∈ P.opinionatedRoots := by rw [hroots]; simp
  let r := min r₀ (min |xm| |xp|)
  have hr : 0 < r := lt_min hr₀ (lt_min (abs_pos.mpr hxm.2.1) (abs_pos.mpr hxp.2.1))
  have hrle : r ≤ r₀ := min_le_left _ _
  obtain ⟨s₀, hs₀, hst₀⟩ := exists_stability_radius P hδ hτ hu1 hA
  let s := min s₀ ((1 / 3 - P.kx) / (1 + P.kx + P.u0))
  have hs : 0 < s := lt_min hs₀ (div_pos (sub_pos.mpr hkx) (by linarith))
  have hst (x : ℝ) (hx : |x| < s) := hst₀ x (hx.trans_le (min_le_left _ _))
  have hxc : ContinuousAt xb P.betaStar := hcont.continuousAt
    (Ioo_mem_nhds (sub_lt_self _ hε₀) (lt_add_of_pos_right _ hε₀))
  have hnear : ∀ᶠ b in 𝓝 P.betaStar, |xb b| < s ∧ 0 < b := by
    filter_upwards [(hxc.abs).eventually (gt_mem_nhds (by simpa only [hzero, abs_zero] using hs)),
      Ioi_mem_nhds hbs] with b hx hb
    exact ⟨hx, hb⟩
  obtain ⟨η, hη, hηnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let ε := min ε₀ (min η (1 - P.betaStar))
  have hε : 0 < ε := lt_min hε₀ (lt_min hη (sub_pos.mpr hβs1))
  have hε₀le : ε ≤ ε₀ := min_le_left _ _
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hmem (b : ℝ) (hb : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε)) :
      b ∈ Ioo (P.betaStar - ε₀) (P.betaStar + ε₀) := by
    constructor <;> linarith [hb.1, hb.2]
  have hclose (b : ℝ) (hb : b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε)) :
      |xb b| < s ∧ 0 < b := by
    apply hηnear
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  refine ⟨ε, hε, r, hr, xb, hcont.mono (fun b hb => hmem b hb), hzero, ?_, ?_, ?_⟩
  · intro b hb
    apply hpos b
    exact ⟨by linarith [hb.1], hb.2⟩
  · intro b hb
    apply hneg b
    exact ⟨hb.1, by linarith [hb.2]⟩
  · intro b hb
    have hbr := hbranch b (hmem b hb)
    have hc := hclose b hb
    have hstable := hst (xb b) hc.1
    refine ⟨fun z hz => hclass b hc.2 (xb b) hbr.2.1 hbr.2.2 z (hz.trans_le hrle), ?_, ?_⟩
    · intro hbelow
      have hxpos := hpos b ⟨(hmem b hb).1, hbelow⟩
      have hh := (branch_stability P hδ hτ hkp (xb b) hxpos.ne' hstable.1
        hstable.2.1 hstable.2.2.1 hstable.2.2.2.1 hstable.2.2.2.2.1
        hstable.2.2.2.2.2).1 hxpos
      simpa only [hbr.2.1] using hh
    · intro habove
      have hxneg := hneg b ⟨habove, (hmem b hb).2⟩
      have hh := (branch_stability P hδ hτ hkp (xb b) hxneg.ne hstable.1
        hstable.2.1 hstable.2.2.1 hstable.2.2.2.1 hstable.2.2.2.2.1
        hstable.2.2.2.2.2).2 hxneg
      have he : IsLocallyExponentiallyStable (P.withBeta b).field
          ((P.withBeta b).oee (xb b)) := by simpa only [hbr.2.1] using hh
      exact local_asymptotic_of_exponential _ _ he

end WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted
