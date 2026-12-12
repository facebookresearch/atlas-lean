/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv



open Filter Set Topology

namespace InformationTheory
namespace ZChannelBias

private noncomputable def optimalBias (x : ℝ) : ℝ :=
  1 / ((1 - x) * (1 + Real.exp (Real.binEntropy x / (1 - x))))

private noncomputable def tilt (x : ℝ) : ℝ :=
  Real.negMulLog x / (1 - x)

private noncomputable def denominator (x : ℝ) : ℝ :=
  1 - x + Real.exp (tilt x)

private theorem bias_eq {x : ℝ} (hx : x < 1) :
    optimalBias x = 1 / denominator x := by
  have hs : 0 < 1 - x := sub_pos.mpr hx
  have hsplit : Real.binEntropy x / (1 - x) =
      tilt x - Real.log (1 - x) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold tilt
    change (_ + (-(1-x)*Real.log (1-x)))/(1-x) = _
    field_simp [hs.ne']; ring
  unfold optimalBias denominator
  rw [hsplit, Real.exp_sub, Real.exp_log hs]
  have hden : (1 - x) * (1 + Real.exp (tilt x) / (1 - x)) =
      1 - x + Real.exp (tilt x) := by
    field_simp [hs.ne']
  rw [hden]

private theorem denominator_pos {x : ℝ} (hx : x < 1) : 0 < denominator x :=
  add_pos (sub_pos.mpr hx) (Real.exp_pos _)

private theorem denominator_cont {x : ℝ} (hx : x < 1) :
    ContinuousAt denominator x := by
  have hs : ContinuousAt (fun t : ℝ => 1 - t) x :=
    continuousAt_const.sub continuousAt_id
  have hu : ContinuousAt tilt x :=
    Real.continuous_negMulLog.continuousAt.div hs (sub_pos.mpr hx).ne'
  exact hs.add (Real.continuous_exp.continuousAt.comp hu)

private theorem one_minus_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  change HasDerivAt (fun t : ℝ => 1-t) (0-1) x at h
  simpa only [zero_sub] using h

-- Its derivative is 1 - 1/x - log x, which is nonpositive by the
-- elementary log bound applied at 1/x.
private noncomputable def logGap (x : ℝ) : ℝ :=
  (1 + x) * (-Real.log x) - 2 * (1 - x)

private theorem logGap_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGap (1 - x⁻¹ - Real.log x) x := by
  have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
    (hasDerivAt_id x).const_add 1
  have hd := (ha.mul (Real.hasDerivAt_log hx.ne').neg).sub
    ((one_minus_deriv x).const_mul 2)
  unfold logGap
  convert hd using 1; simp only [Pi.neg_apply]; field_simp [hx.ne']; ring

private theorem log_comparison {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    2 * (1 - x) ≤ (1 + x) * (-Real.log x) := by
  have ha : AntitoneOn logGap (Ioi (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro t ht
      exact (logGap_deriv ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ioi (0 : ℝ) := interior_subset ht
      exact (logGap_deriv ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioi (0 : ℝ) := interior_subset ht
      rw [(logGap_deriv ht').deriv]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < t from ht'))
      rw [Real.log_inv] at h
      linarith
  have h := ha (show x ∈ Ioi (0 : ℝ) from hx)
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) hx1
  have hz : logGap 1 = 0 := by simp [logGap]
  rw [hz] at h
  exact sub_nonneg.mp h

private theorem tilt_deriv {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt tilt ((-Real.log x - (1 - x)) / (1 - x) ^ 2) x := by
  have hd := (Real.hasDerivAt_negMulLog hx.ne').div (one_minus_deriv x)
    (sub_pos.mpr hx1).ne'
  unfold tilt
  convert hd using 1; simp only [Real.negMulLog_def]; ring

private theorem denominator_deriv_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < deriv denominator x := by
  have hs : 0 < 1 - x := sub_pos.mpr hx1
  have hu : x ≤ tilt x := by
    unfold tilt
    apply (le_div_iff₀ hs).mpr
    calc
      x * (1 - x) ≤ x * (-Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hx]) hx.le
      _ = Real.negMulLog x := by rw [Real.negMulLog_def]; ring
  have hex : 1 + x < Real.exp (tilt x) := by
    have h₁ := Real.add_one_lt_exp hx.ne'
    have h₂ := Real.exp_le_exp.mpr hu
    linarith
  let A := -Real.log x - (1 - x)
  have hquad : (1 - x) ^ 2 ≤ (1 + x) * A := by
    dsimp [A]
    nlinarith only [log_comparison hx hx1.le]
  have hA : 0 < A := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + x) h
    have hsq : 0 < (1 - x) ^ 2 := pow_pos hs 2
    linarith
  have hstrict : (1 - x) ^ 2 < Real.exp (tilt x) * A :=
    hquad.trans_lt (mul_lt_mul_of_pos_right hex hA)
  have hproduct : 1 < Real.exp (tilt x) * (A / (1 - x) ^ 2) := by
    rw [← mul_div_assoc, lt_div_iff₀ (pow_pos hs 2), one_mul]
    exact hstrict
  have hd : HasDerivAt denominator
      (-1 + Real.exp (tilt x) * (A / (1 - x) ^ 2)) x := by
    exact (one_minus_deriv x).add ((Real.hasDerivAt_exp (tilt x)).comp x
      (tilt_deriv hx hx1))
  rw [hd.deriv]
  linarith

private theorem denominator_strict :
    StrictMonoOn denominator (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hm : StrictMonoOn denominator (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (denominator_cont (ht.2.trans_lt hb.2)).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact denominator_deriv_pos (ha.1.trans_lt ht.1) (ht.2.trans hb.2)
  exact hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

private theorem tilt_left_one :
    Tendsto tilt (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hs : Tendsto (slope Real.log 1) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using ((Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE (1 : ℝ)))
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ => x * slope Real.log 1 x)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa only [one_mul] using hid.mul hs
  apply hprod.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x < 1 := hx
  rw [slope_def_field, Real.log_one, sub_zero, tilt, Real.negMulLog_def]
  field_simp [sub_ne_zero.mpr hx'.ne, (sub_pos.mpr hx').ne']; ring

private theorem bias_left_one :
    Tendsto optimalBias (𝓝[<] (1 : ℝ)) (𝓝 (1 / Real.exp 1)) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun x => Real.exp (tilt x)) (𝓝[<] (1 : ℝ))
      (𝓝 (Real.exp 1)) := (Real.continuous_exp.tendsto 1).comp tilt_left_one
  have hd : Tendsto denominator (𝓝[<] (1 : ℝ)) (𝓝 (Real.exp 1)) := by
    unfold denominator
    simpa only [sub_self, zero_add] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).add he
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div hd (Real.exp_pos _).ne'
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (bias_eq (show x < 1 from hx)).symm

private theorem bias_right_zero :
    Tendsto optimalBias (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hd0 : denominator 0 = 2 := by norm_num [denominator, tilt, Real.negMulLog_def]
  have hd : Tendsto denominator (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    rw [← hd0]
    exact (denominator_cont (by norm_num : (0 : ℝ) < 1)).tendsto.mono_left nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div hd (by norm_num : (2 : ℝ) ≠ 0)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  exact (bias_eq hx.2).symm

end ZChannelBias

open ZChannelBias

/-- **The optimal input-one mass decreases with Z-channel crossover.**
For $x\in[0,1)$, let $p_*(x)$ be the displayed Z-channel optimizing-input
formula. Then $p_*$ decreases strictly, starts at $1/2$, is right-continuous
there, and tends to $1/\exp(1)$ as $x$ approaches $1$ from below.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §19.3, p. 380, displays the optimizing Z-channel input and describes its
decrease and endpoint values. The strict comparison between every pair of crossover values
below one and the one-sided limits are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem z_channel_optimal_bias_monotone :
    let opt := fun x : ℝ => 1 / ((1-x)*(1+Real.exp (Real.binEntropy x/(1-x))))
    StrictAntiOn opt (Ico (0 : ℝ) 1) ∧
      opt 0 = 1 / 2 ∧
      Tendsto opt (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      Tendsto opt (𝓝[<] (1 : ℝ)) (𝓝 (1 / Real.exp 1)) := by
  change StrictAntiOn optimalBias _ ∧ optimalBias 0 = _ ∧ Tendsto optimalBias _ _ ∧ _
  refine ⟨?_, ?_, ZChannelBias.bias_right_zero, ZChannelBias.bias_left_one⟩
  · intro a ha b hb hab
    rw [ZChannelBias.bias_eq hb.2, ZChannelBias.bias_eq ha.2]
    exact one_div_lt_one_div_of_lt (ZChannelBias.denominator_pos ha.2)
      (ZChannelBias.denominator_strict ha hb hab)
  · norm_num [optimalBias]

end InformationTheory
