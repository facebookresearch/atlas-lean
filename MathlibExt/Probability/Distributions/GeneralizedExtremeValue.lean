/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gumbel
public import MathlibExt.Probability.HellySelection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The three shapes of the generalized extreme-value distribution -/

public section

open Real Filter Set ProbabilityTheory
open scoped Topology

namespace WantedExt.Probability.GeneralizedExtremeValue

-- A positive power of the positive part vanishes continuously on the excluded half-line.
private noncomputable abbrev posPower (p x : ℝ) := (max x 0) ^ p

private lemma posPower_spec {p : ℝ} (hp : 0 < p) :
    Monotone (posPower p) ∧ Continuous (posPower p) ∧ Tendsto (posPower p) atTop atTop ∧
    (∀ x ≤ 0, posPower p x = 0) := by
  refine ⟨fun x y h ↦ rpow_le_rpow (le_max_right ..) (max_le_max_right _ h) hp.le,
    (continuous_id.max continuous_const).rpow_const (fun _ ↦ Or.inr hp.le),
    (tendsto_rpow_atTop hp).comp (tendsto_atTop_mono (fun x ↦ le_max_left x 0) tendsto_id), ?_⟩
  intro x hx; simp [posPower, max_eq_right hx, zero_rpow hp.ne']

private lemma glue_limit : Tendsto expNegInvGlue atTop (𝓝 1) := by
  have hl := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  apply (show Tendsto (fun x : ℝ ↦ exp (-x⁻¹)) atTop (𝓝 1) by
    simpa [Function.comp_def] using hl).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [expNegInvGlue, hx.not_ge]

/-- **Three types of normalized maxima.** For real location $\mu$, scale $\sigma>0$ and real
shape $\xi$, there is a distribution function $G$ with the following values at $x$, writing
$z=(x-\mu)/\sigma$. For $\xi\ne0$ and $1+\xi z>0$, its value is
$\exp(-(1+\xi z)^{-1/\xi})$. At shape zero it is the Gumbel CDF $\exp(-e^{-z})$.
For positive shape (Fréchet), $G(x)=0$ when $z\le-1/\xi$; for negative shape (reverse-Weibull),
$G(x)=1$ when $z\ge-1/\xi$. The CDF is nondecreasing and right-continuous, with limits zero at
negative infinity and one at positive infinity.

Sources:
- *QRM Tutorial*, *Extreme value theory*, [§5.1.1, Definition 5.2, slide 5](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=5), for the location-scale family.
- R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008),
  [slides 5–6](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=3), for the three
  shapes and their parameterization. -/
theorem generalizedExtremeValueDistribution (μ σ ξ : ℝ) (hσ : 0 < σ) :
    ∃ G : StieltjesFunction ℝ, ProbabilityTheory.IsDistributionFunction G ∧
      ∀ x : ℝ, let z := (x - μ) / σ
        (ξ ≠ 0 → 0 < 1 + ξ * z →
          G x = Real.exp (-(Real.rpow (1 + ξ * z) (-1 / ξ)))) ∧
        (ξ = 0 → G x = ProbabilityTheory.gumbelCDF μ σ x) ∧
        (0 < ξ → z ≤ -1 / ξ → G x = 0) ∧
        (ξ < 0 → -1 / ξ ≤ z → G x = 1) := by
  let z := fun x ↦ (x - μ) / σ
  let b := fun x ↦ 1 + ξ * z x
  have zc : Continuous z := by dsimp [z]; fun_prop
  have zm : Monotone z := fun _ _ h ↦ div_le_div_of_nonneg_right (sub_le_sub_right h μ) hσ.le
  have zT : Tendsto z atTop atTop := Tendsto.atTop_div_const hσ (by
    simpa only [sub_eq_add_neg, id_eq] using (tendsto_id (α := ℝ) (x := atTop)).atTop_add
      (tendsto_const_nhds (x := -μ)))
  have zB : Tendsto z atBot atBot := Tendsto.atBot_div_const hσ (by
    simpa only [sub_eq_add_neg, id_eq] using (tendsto_id (α := ℝ) (x := atBot)).atBot_add
      (tendsto_const_nhds (x := -μ)))
  have bc : Continuous b := by dsimp [b]; fun_prop
  rcases lt_trichotomy ξ 0 with hn | hz | hp
  · let p := -1 / ξ
    have hpos : 0 < p := div_pos_of_neg_of_neg (by norm_num) hn
    obtain ⟨hm, hc, ht, hzero⟩ := posPower_spec hpos
    let F := fun x ↦ exp (-posPower p (b x))
    have hF : Continuous F := continuous_exp.comp (hc.comp bc).neg
    have hmono : Monotone F := fun x y h ↦ exp_le_exp.mpr (neg_le_neg (hm
      (add_le_add_right (mul_le_mul_of_nonpos_left (zm h) hn.le) _)))
    let G : StieltjesFunction ℝ := ⟨F, hmono, fun _ ↦ hF.continuousAt.continuousWithinAt⟩
    have hB : Tendsto b atBot atTop := tendsto_const_nhds.add_atTop (zB.const_mul_atBot_of_neg hn)
    have hT : Tendsto b atTop atBot := tendsto_const_nhds.add_atBot (zT.const_mul_atTop_of_neg hn)
    have outside {x} (hx : b x ≤ 0) : G x = 1 := by
      change exp (-posPower p (b x)) = 1; simp [hzero _ hx]
    refine ⟨G, ⟨tendsto_exp_neg_atTop_nhds_zero.comp (ht.comp hB), ?_⟩, ?_⟩
    · apply tendsto_const_nhds.congr'; filter_upwards [hT.eventually_le_atBot 0] with x hx
      exact (outside hx).symm
    · intro x; dsimp only; refine ⟨fun _ hx ↦ ?_, fun h ↦ (hn.ne h).elim,
        fun h ↦ (hn.not_gt h).elim, fun _ hx ↦ outside ?_⟩
      · change exp (-((max (b x) 0) ^ p)) = _; rw [max_eq_left hx.le]; rfl
      · have h := (div_le_iff_of_neg hn).mp hx
        dsimp only [b, z]; linarith [mul_comm ξ ((x - μ) / σ)]
  · subst ξ
    let G : StieltjesFunction ℝ := ⟨gumbelCDF μ σ, (strictMono_gumbelCDF μ hσ).monotone,
      fun _ ↦ (show Continuous (gumbelCDF μ σ) by
        unfold gumbelCDF; fun_prop).continuousAt.continuousWithinAt⟩
    have eqG (x : ℝ) : G x = exp (-exp (-z x)) := by
      change exp (-exp (-(x - μ) / σ)) = exp (-exp (-((x - μ) / σ))); rw [neg_div]
    refine ⟨G, ⟨?_, ?_⟩, fun x ↦ ⟨fun h ↦ (h rfl).elim, fun _ ↦ rfl,
      fun h ↦ (lt_irrefl _ h).elim, fun h ↦ (lt_irrefl _ h).elim⟩⟩
    · exact (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp zB))).congr (fun x ↦ (eqG x).symm)
    · have ht := (continuous_exp.continuousAt.tendsto.comp
          (tendsto_exp_neg_atTop_nhds_zero.comp zT).neg)
      apply (show Tendsto (fun x ↦ exp (-exp (-z x))) atTop (𝓝 1) by
        simpa [Function.comp_def] using ht).congr
      exact fun x ↦ (eqG x).symm
  · let p := 1 / ξ
    have hpos : 0 < p := one_div_pos.mpr hp
    obtain ⟨hm, hc, ht, hzero⟩ := posPower_spec hpos
    let F := fun x ↦ expNegInvGlue (posPower p (b x))
    have hF : Continuous F := (expNegInvGlue.contDiff (n := 0)).continuous.comp (hc.comp bc)
    have hmono : Monotone F :=
      expNegInvGlue.monotone.comp (hm.comp ((zm.const_mul hp.le).const_add 1))
    let G : StieltjesFunction ℝ := ⟨F, hmono, fun _ ↦ hF.continuousAt.continuousWithinAt⟩
    have hB : Tendsto b atBot atBot := tendsto_const_nhds.add_atBot (zB.const_mul_atBot hp)
    have hT : Tendsto b atTop atTop := tendsto_const_nhds.add_atTop (zT.const_mul_atTop hp)
    have outside {x} (hx : b x ≤ 0) : G x = 0 := by
      change expNegInvGlue (posPower p (b x)) = 0; rw [hzero _ hx, expNegInvGlue.zero]
    refine ⟨G, ⟨?_, glue_limit.comp (ht.comp hT)⟩, ?_⟩
    · apply tendsto_const_nhds.congr'; filter_upwards [hB.eventually_le_atBot 0] with x hx
      exact (outside hx).symm
    · intro x; dsimp only; refine ⟨fun _ hx ↦ ?_, fun h ↦ (hp.ne' h).elim,
        fun _ hx ↦ outside ?_, fun h ↦ (hp.not_gt h).elim⟩
      · change expNegInvGlue ((max (b x) 0) ^ p) = exp (-((b x) ^ (-1 / ξ)))
        rw [max_eq_left hx.le, expNegInvGlue, ite_eq_right (rpow_pos_of_pos hx p).not_ge,
          neg_div, rpow_neg hx.le]
      · have h := (le_div_iff₀ hp).mp hx; dsimp only [b, z]; linarith [mul_comm ξ ((x - μ) / σ)]

end WantedExt.Probability.GeneralizedExtremeValue
