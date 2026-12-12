/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Endpoint extension under a second-derivative bound

Extend the Lipschitz first derivative, then integrate it and match one interior value. A primitive
of a logarithmically oscillating slope shows why a second derivative need not exist at the endpoint.
-/

public section

open Set Filter Topology
open scoped NNReal

namespace Real

/-- **Extending a function with bounded second derivative and preserving a Lipschitz slope.**
On a nonempty open real interval $(a,b)$, suppose $f$ is twice differentiable and
$|f''(x)|\le K$. There is a $C^1$ function on the whole real line agreeing with $f$ on $(a,b)$
whose derivative is $K$-Lipschitz.

Source: Differentiable extension from $(0,1)$ to $[0,1)$ is posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.3, Exercise 4.3.9(a),
p. 175. The general interval and the global $C^1$ extension with the same bound on the
Lipschitz constant of its derivative are derived here. -/
theorem exists_contDiff_extension_lipschitz_deriv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hd : DifferentiableOn ℝ (deriv f) (Ioo a b))
    {K : ℝ≥0} (hb : ∀ x ∈ Ioo a b, ‖deriv (deriv f) x‖₊ ≤ K) :
    ∃ g : ℝ → ℝ, EqOn g f (Ioo a b) ∧ ContDiff ℝ 1 g ∧ LipschitzWith K (deriv g) := by
  obtain ⟨p, hp, heq⟩ := ((convex_Ioo a b).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_Ioo.mem_nhds hx)) hb).extend_real
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  let g (x : ℝ) := (∫ t in c..x, p t) + f c
  have hg (x : ℝ) : HasDerivAt g (p x) x :=
    (hp.continuous.integral_hasStrictDerivAt c x).hasDerivAt.add_const _
  have hgp : deriv g = p := funext fun x => (hg x).deriv
  have hdiff : Differentiable ℝ g := fun x => (hg x).differentiableAt
  refine ⟨g, isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hdiff.differentiableOn hf
    (hgp ▸ heq.symm) ⟨hac, hcb⟩ (by simp [g]), contDiff_one_iff_deriv.mpr
    ⟨hdiff, hgp ▸ hp.continuous⟩, hgp ▸ hp⟩

/-- **Bounded second derivative gives a differentiable extension at zero.**
If a twice differentiable real function on $(0,1)$ has bounded second derivative there, it agrees
on $(0,1)$ with a function differentiable on $[0,1)$, with the derivative at zero taken from
the right.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.3, Exercise 4.3.9(a),
p. 175. -/
theorem exists_differentiable_extension_of_bounded_second_deriv {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo 0 1)) (hd : DifferentiableOn ℝ (deriv f) (Ioo 0 1))
    (hb : ∃ K : ℝ≥0, ∀ x ∈ Ioo 0 1, ‖deriv (deriv f) x‖₊ ≤ K) :
    ∃ g : ℝ → ℝ, EqOn g f (Ioo 0 1) ∧ DifferentiableOn ℝ g (Ico 0 1) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨g, heq, hg, _⟩ := exists_contDiff_extension_lipschitz_deriv zero_lt_one hf hd hK
  exact ⟨g, heq, (hg.differentiable (by decide)).differentiableOn⟩

private noncomputable def waveSlope (x : ℝ) : ℝ := x * sin (log x)

private theorem continuous_waveSlope : Continuous waveSlope := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy => ?_⟩
    simp only [waveSlope, zero_mul, Real.dist_eq, sub_zero, abs_mul] at hy ⊢
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans_lt hy
  · exact continuousAt_id.mul (continuous_sin.continuousAt.comp (continuousAt_log hx))

private theorem deriv_waveSlope {x : ℝ} (hx : 0 < x) :
    HasDerivAt waveSlope (sin (log x) + cos (log x)) x := by
  unfold waveSlope
  convert (hasDerivAt_id x).fun_mul ((hasDerivAt_sin (log x)).comp x (hasDerivAt_log hx.ne'))
    using 1 <;> simp [id_eq, mul_comm, hx.ne']

private theorem phase_of_limit {L : ℝ} (h : Tendsto (fun x => sin (log x)) (𝓝[>] 0) (𝓝 L))
    (v : ℝ) : sin v = L := by
  have hphase : Tendsto (fun n : ℕ => v - n * (2 * π)) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using tendsto_atBot_add_const_left _ v
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < 2 * π by positivity)))
  have hlim : Tendsto (fun _ : ℕ => sin v) atTop (𝓝 L) := by
    simpa only [Function.comp_def, log_exp, sin_sub_nat_mul_two_pi] using
      h.comp (tendsto_exp_atBot_nhdsGT.comp hphase)
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **The second derivative can fail at the newly included endpoint.**
There is a function differentiable on $[0,1)$ and twice differentiable on $(0,1)$ with bounded
second derivative there. Its first derivative on $[0,1)$ has no right derivative at zero.

Source: Such a counterexample is posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.3, Exercise 4.3.9(b),
p. 175. The primitive of $x\sin(\log x)$ used as witness is derived here. -/
theorem exists_bounded_second_deriv_no_second_deriv_at_zero :
    ∃ g : ℝ → ℝ, DifferentiableOn ℝ g (Ico 0 1) ∧ DifferentiableOn ℝ (deriv g) (Ioo 0 1) ∧
      (∃ K : ℝ≥0, ∀ x ∈ Ioo 0 1, ‖deriv (deriv g) x‖₊ ≤ K) ∧
      ¬ DifferentiableWithinAt ℝ (derivWithin g (Ico 0 1)) (Ico 0 1) 0 := by
  let g (x : ℝ) := ∫ t in 0..x, waveSlope t
  have hD (x : ℝ) := (continuous_waveSlope.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : deriv g = waveSlope := funext fun x => (hD x).deriv
  refine ⟨g, fun x _ => (hD x).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · rw [he]
    exact fun x hx => (deriv_waveSlope hx.1).differentiableAt.differentiableWithinAt
  · refine ⟨2, fun x hx => ?_⟩
    rw [he, (deriv_waveSlope hx.1).deriv]
    apply NNReal.coe_le_coe.mp
    change |sin (log x) + cos (log x)| ≤ 2
    exact (abs_add_le _ _).trans (by linarith [abs_sin_le_one (log x), abs_cos_le_one (log x)])
  · intro hd
    have hwithin : EqOn (derivWithin g (Ico 0 1)) waveSlope (Ico 0 1) :=
      fun x hx => (hD x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 1 x hx)
    have hw := hd.congr hwithin.symm (hwithin (by simp)).symm
    have H := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioo 0 1)).mp
      (hw.hasDerivWithinAt.mono Ioo_subset_Ico_self)
    rw [nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] at H
    have hsin : Tendsto (fun x => sin (log x)) (𝓝[>] 0)
        (𝓝 (derivWithin waveSlope (Ico 0 1) 0)) := by
      apply H.congr'
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp [slope_def_field, waveSlope, hx.ne']
    have h0 := phase_of_limit hsin 0
    have h1 := phase_of_limit hsin (π / 2)
    rw [sin_zero] at h0
    rw [sin_pi_div_two] at h1
    linarith

end Real
