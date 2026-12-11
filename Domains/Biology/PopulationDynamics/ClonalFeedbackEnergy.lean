/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.EnergyDissipation
public import MathlibExt.Analysis.ODE.LinearRelaxation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Entropy dissipation for the clonal feedback system

The variables are the dividing mass in equilibrium units and the affine rescaling
`(1 + K ρ₂ - A) / A` of the mature mass. Both equilibrium coordinates are one.
A logarithmic correction compensates for the loss of relative weight outside the plateau.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace ClonalSelfRenewal

private noncomputable def ent (s : ℝ) := s - 1 - Real.log s

private theorem ent_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ ent s := by
  unfold ent; linarith [Real.log_le_sub_one_of_pos hs]

private theorem ent_coercive {s : ℝ} (hs : 0 < s) : s / 2 ≤ ent s + Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hs.ne' (by norm_num)] at h
  unfold ent; linarith

private theorem ent_deriv {x dx t : ℝ} {f : ℝ → ℝ} (hx : f t = x) (hp : 0 < x)
    (hf : HasDerivWithinAt f dx (Ici 0) t) :
    HasDerivWithinAt (fun s => ent (f s)) (dx - dx / x) (Ici 0) t := by
  subst x
  exact (hf.sub_const 1).sub (hf.log hp.ne')

/-- Suppose `p,d,b` are positive with `b ≤ 1`. Let `x,v,z` be positive on forward times,
with `z` bounded below by a strictly positive constant. Suppose the relative loss rate `e`
is nonpositive and bounded below, `z' = e z`, and `x,v` obey the two displayed rescaled
feedback equations (right derivatives at zero). Then `x,v` are bounded above and `v → 1`.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eqs. (20)–(25); the `log z`
correction and non-strict dissipation argument for positive plateaus are derived here. -/
theorem feedback_bounds_and_mature_limit {p d b m B : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hm : 0 < m) {x v z e : ℝ → ℝ}
    (hx : ∀ t ∈ Ici 0, 0 < x t) (hv : ∀ t ∈ Ici 0, 0 < v t)
    (hz : ∀ t ∈ Ici 0, m ≤ z t) (he : ∀ t ∈ Ici 0, -B ≤ e t ∧ e t ≤ 0)
    (hz' : ∀ t ∈ Ici 0, HasDerivWithinAt z (e t * z t) (Ici 0) t)
    (hx' : ∀ t ∈ Ici 0, HasDerivWithinAt x
      ((p * (1 - v t) / (1 + v t) + e t) * x t) (Ici 0) t)
    (hv' : ∀ t ∈ Ici 0, HasDerivWithinAt v
      (d * (b * (2 * v t / (1 + v t) * x t - 1) - (v t - 1)) - d * b / p * e t * x t)
      (Ici 0) t) : (∃ M, ∀ t ∈ Ici 0, x t ≤ M ∧ v t ≤ M) ∧ Tendsto v atTop (𝓝 1) := by
  let c := p / (2 * d * b)
  have hc : 0 < c := by dsimp [c]; positivity
  let H t := ent (x t) + c * ent (v t) + Real.log (z t)
  let k t := p * (1 + v t - b) / (2 * b * v t * (1 + v t))
  let h t := e t * x t * (1 + 1 / v t) / 2 - k t * (v t - 1) ^ 2
  have hH (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt H (h t) (Ici 0) t := by
    have hx₀ := (hx t ht).ne'
    have hv₀ := (hv t ht).ne'
    have h1 : 1 + v t ≠ 0 := by linarith [hv t ht]
    have hz₀ := (hm.trans_le (hz t ht)).ne'
    convert ((ent_deriv rfl (hx t ht) (hx' t ht)).add
      ((ent_deriv rfl (hv t ht) (hv' t ht)).const_mul c)).add ((hz' t ht).log hz₀) using 1
    dsimp [h, k, c]
    field_simp
    ring
  have h₁ (t : ℝ) (ht : t ∈ Ici 0) : h t ≤ -k t * (v t - 1) ^ 2 := by
    have hneg := mul_nonpos_of_nonpos_of_nonneg (he t ht).2 (hx t ht).le
    have ha : 0 ≤ 1 + 1 / v t := by have := hv t ht; positivity
    dsimp only [h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg ha]
  have hk (t : ℝ) (ht : t ∈ Ici 0) : 0 ≤ k t := by
    have := hv t ht
    dsimp [k]
    exact div_nonneg (mul_nonneg hp.le (by linarith)) (by positivity)
  have hcont : ContinuousOn H (Ici 0) := fun t ht => (hH t ht).continuousWithinAt
  have hmono : AntitoneOn H (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hcont
      (fun t ht => (hH t (interior_subset ht)).mono interior_subset)
    intro t ht
    have ht₀ := interior_subset ht
    exact (h₁ t ht₀).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hk t ht₀)) (sq_nonneg _))
  have hlog (t : ℝ) (ht : t ∈ Ici 0) : Real.log m ≤ Real.log (z t) :=
    Real.log_le_log hm (hz t ht)
  let U := H 0 - Real.log m
  have hu (t : ℝ) (ht : t ∈ Ici 0) : ent (x t) + c * ent (v t) ≤ U := by
    have hh := hmono (show 0 ∈ Ici (0 : ℝ) from le_rfl) ht ht
    change ent (x t) + c * ent (v t) + Real.log (z t) ≤ H 0 at hh
    dsimp only [U]; linarith only [hh, hlog t ht]
  let M := max (2 * (U + Real.log 2)) (2 * (U / c + Real.log 2))
  have hM (t : ℝ) (ht : t ∈ Ici 0) : x t ≤ M ∧ v t ≤ M := by
    have hsum := hu t ht
    constructor
    · apply le_trans _ (le_max_left _ _)
      linarith only [hsum, ent_coercive (hx t ht), mul_nonneg hc.le (ent_nonneg (hv t ht))]
    · apply le_trans _ (le_max_right _ _)
      have hc' : ent (v t) ≤ U / c := (le_div_iff₀ hc).mpr (by
        linarith only [hsum, ent_nonneg (hx t ht), mul_comm c (ent (v t))])
      linarith only [hc', ent_coercive (hv t ht)]
  refine ⟨⟨M, hM⟩, ?_⟩
  have hMp : 0 < M := (hv 0 le_rfl).trans_le (hM 0 le_rfl).2
  let C := p / (2 * b * (1 + M))
  have hC : 0 < C := by dsimp [C]; positivity
  have hCk (t : ℝ) (ht : t ∈ Ici 0) : C ≤ k t := by
    have hvp := hv t ht
    have hvt := (hM t ht).2
    dsimp [C, k]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_left (by linarith only [hb₁] : v t ≤ 1 + v t - b)
      (show 0 ≤ 1 + M by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hvt] : 1 + v t ≤ 1 + M) hvp.le
    nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith only [h₁,h₂] :
      v t * (1 + v t) ≤ (1 + v t - b) * (1 + M)) (show 0 ≤ 2 * b * p by positivity)]
  let V t := d * (b * (2 * v t / (1 + v t) * x t - 1) - (v t - 1)) - d * b / p * e t * x t
  let D t := C * (v t - 1) ^ 2
  let L := d * (b * (2 * M + 1) + (M + 1)) + d * b / p * B * M
  have hV (t : ℝ) (ht : t ∈ Ici 0) : |V t| ≤ L := by
    have hvp := hv t ht
    have hxp := hx t ht
    have hm₁ := (hM t ht).1
    have hm₂ := (hM t ht).2
    have he₀ := he t ht
    have hB : 0 ≤ B := by linarith [he₀.1, he₀.2]
    have hden : 0 < 1 + v t := by linarith
    have hfrac : 2 * v t / (1 + v t) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
    have hf₀ : 0 ≤ 2 * v t / (1 + v t) := by positivity
    have hf₁ := mul_le_mul_of_nonneg_right hfrac hxp.le
    have heB := mul_le_mul_of_nonneg_right he₀.1 hxp.le
    have heZ := mul_nonpos_of_nonpos_of_nonneg he₀.2 hxp.le
    have hcoeff : 0 ≤ d * b / p := by positivity
    dsimp [V, L]
    rw [abs_le]
    constructor <;> nlinarith only [mul_nonneg hf₀ hxp.le,
      mul_le_mul_of_nonneg_left hf₁ (mul_nonneg hd.le hb.le),
      mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ 2 * d * b by positivity),
      mul_le_mul_of_nonneg_left hm₂ hd.le,
      mul_nonneg (mul_nonneg hd.le hb.le) (mul_nonneg hf₀ hxp.le),
      mul_nonneg hd.le hvp.le, mul_nonneg hd.le hMp.le, mul_nonneg hd.le hb.le, hd.le,
      mul_le_mul_of_nonneg_left heB hcoeff, mul_nonpos_of_nonneg_of_nonpos hcoeff heZ,
      mul_le_mul_of_nonneg_left hm₁ (mul_nonneg hcoeff hB),
      mul_nonneg (mul_nonneg hcoeff hB) hMp.le]
  have hL : 0 ≤ L := (abs_nonneg _).trans (hV 0 le_rfl)
  have hLip : LipschitzOnWith ⟨L, hL⟩ v (Ici 0) := by
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hv'
    intro t ht
    exact_mod_cast (show ‖V t‖ ≤ L by simpa [Real.norm_eq_abs] using hV t ht)
  have hD : UniformContinuousOn D (Ici 0) := by
    apply (isCompact_Icc.uniformContinuousOn_of_continuous
      (f := fun y : ℝ => C * (y - 1) ^ 2) (s := Icc 0 M) (by fun_prop)).comp
      hLip.uniformContinuousOn
    exact fun t ht => ⟨(hv t ht).le, (hM t ht).2⟩
  have hlim : Tendsto D atTop (𝓝 0) := by
    apply EnergyDissipation.tendsto_zero hcont
      (fun t ht => (hH t ht.le).hasDerivAt (Ici_mem_nhds ht))
    · refine ⟨Real.log m, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp [H]
      linarith only [hlog t ht, ent_nonneg (hx t ht), mul_nonneg hc.le (ent_nonneg (hv t ht))]
    · intro t _; dsimp [D]; positivity
    · intro t ht
      dsimp [D]
      nlinarith only [h₁ t ht.le, mul_le_mul_of_nonneg_right (hCk t ht.le) (sq_nonneg (v t - 1))]
    · exact hD
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (C * ε ^ 2) (by positivity)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ D t by dsimp [D]; positivity)] at ht
  change C * (v t - 1) ^ 2 < C * ε ^ 2 at ht
  rw [Real.dist_eq, abs_lt]
  have hs := (mul_lt_mul_iff_right₀ hC).mp ht
  constructor <;> nlinarith [sq_nonneg (v t - 1 - ε), sq_nonneg (v t - 1 + ε)]

/-- Suppose `p,d,K > 0`, `1/2 < A < 1`, the dividing and mature masses `X,Y` are positive
and nonnegative respectively, and the logarithmic selection correction `e` is nonpositive
and bounded below. Suppose `z' = e z` with `z` bounded below by a positive number, `X` has
the displayed feedback derivative, and `(X+Y)' = p X - d Y`, all on the forward half-line
with right derivatives at zero. Both masses converge to the positive equilibrium values.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eqs. (20)–(25) and Corollary 2;
positive-plateau version via the corrected energy. -/
theorem feedback_mass_limits {p d K A m B : ℝ} (hp : 0 < p) (hd : 0 < d) (hK : 0 < K)
    (hA : 1 / 2 < A) (hA₁ : A < 1) (hm : 0 < m) {X Y z e : ℝ → ℝ}
    (hX : ∀ t ∈ Ici 0, 0 < X t) (hY : ∀ t ∈ Ici 0, 0 ≤ Y t)
    (hz : ∀ t ∈ Ici 0, m ≤ z t) (he : ∀ t ∈ Ici 0, -B ≤ e t ∧ e t ≤ 0)
    (hz' : ∀ t ∈ Ici 0, HasDerivWithinAt z (e t * z t) (Ici 0) t)
    (hX' : ∀ t ∈ Ici 0, HasDerivWithinAt X
      ((p * (2 * A / (1 + K * Y t) - 1) + e t) * X t) (Ici 0) t)
    (hS' : ∀ t ∈ Ici 0, HasDerivWithinAt (fun s => X s + Y s)
      (p * X t - d * Y t) (Ici 0) t) :
    Tendsto X atTop (𝓝 (d / p * ((2 * A - 1) / K))) ∧
      Tendsto Y atTop (𝓝 ((2 * A - 1) / K)) := by
  let R := (2 * A - 1) / K
  let P := d / p * R
  let b := (2 * A - 1) / A
  let x t := X t / P
  let v t := (1 + K * Y t - A) / A
  have hAp : 0 < A := by linarith
  have ha : 0 < 2 * A - 1 := by linarith
  have hR : 0 < R := div_pos ha hK
  have hP : 0 < P := mul_pos (div_pos hd hp) hR
  have hb : 0 < b := div_pos ha hAp
  have hb₁ : b ≤ 1 := (div_le_one hAp).mpr (by linarith)
  have hv (t : ℝ) (ht : t ∈ Ici 0) : 0 < v t := div_pos (by
    linarith only [hA₁, mul_nonneg hK.le (hY t ht)]) hAp
  have den (t : ℝ) (ht : t ∈ Ici 0) : 1 + K * Y t ≠ 0 := by
    linarith only [mul_nonneg hK.le (hY t ht)]
  have dv (t : ℝ) : 1 + v t = (1 + K * Y t) / A := by dsimp [v]; field_simp; ring
  obtain ⟨⟨M, hM⟩, hvlim⟩ := feedback_bounds_and_mature_limit (x := x) (v := v)
    hp hd hb hb₁ hm (fun t ht => div_pos (hX t ht) hP) hv hz he hz' (by
      intro t ht
      convert (hX' t ht).div_const P using 1
      rw [dv]
      dsimp only [x,v]
      field_simp [den t ht]
      ring) (by
      intro t ht
      have hY' := ((hS' t ht).sub (hX' t ht)).congr_of_mem
        (f₁ := Y) (fun s _ => by simp) ht
      convert (((hY'.const_mul K).const_add 1).sub_const A).div_const A using 1
      rw [dv]
      dsimp [v, x, P, R, b]
      field_simp [den t ht]
      ring)
  have hyform (t : ℝ) : Y t = (v t * A + A - 1) / K := by dsimp [v]; field_simp; ring
  have hyl : Tendsto Y atTop (𝓝 R) := by
    have h := (((hvlim.mul_const A).add_const A).sub_const 1).div_const K
    convert h using 1
    · exact funext hyform
    · dsimp [R]; ring
  refine ⟨?_, hyl⟩
  have hbd : ∀ᶠ t in atTop, |X t + Y t| ≤ M * P + (M * A + A - 1) / K := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [abs_of_nonneg (add_nonneg (hX t ht).le (hY t ht))]
    apply add_le_add ((div_le_iff₀ hP).mp (hM t ht).1)
    rw [hyform]; gcongr; exact (hM t ht).2
  have hsl := LinearRelaxation.tendsto_of_bounded_unstable (p := p) hp hbd
    (hyl.const_mul ((p + d) / p)) (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      convert (hS' t ht.le).hasDerivAt (Ici_mem_nhds ht) using 1
      field_simp
      ring)
  convert hsl.sub hyl using 1
  · funext t; ring
  · congr 1
    dsimp [R]
    field_simp
    ring

end ClonalSelfRenewal
