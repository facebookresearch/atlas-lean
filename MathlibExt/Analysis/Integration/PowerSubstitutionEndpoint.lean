/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Endpoint behavior in power substitutions

A smooth substitution on an open interval can have an unbounded Jacobian near an endpoint.
For the substitution $x\mapsto x^a$ with $a>0$ and input $y^b$, the weighted pullback has a
proper tagged Riemann integral exactly when $a(b+1)\ge 1$. For $b>-1$, the integrals from
$\delta$ to one tend to $1/(b+1)$ as $\delta\downarrow 0$. At $b=-1$ the cutoff integral is
$a\log(1/\delta)$ and has no finite limit.
-/

public section

open Set Real Filter MeasureTheory BoxIntegral
open scoped ContDiff Topology

namespace PowerSubstitutionEndpoint

local notation "B" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))
local notation "U" => Ioo (0 : ℝ) 1

private theorem density {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    |deriv (fun t : ℝ => t ^ a) x| * (x ^ a) ^ b = a * x ^ (a * (b + 1) - 1) := by
  rw [(hasDerivAt_rpow_const (Or.inl hx.ne')).deriv, abs_of_pos (mul_pos ha (rpow_pos_of_pos hx _)),
    ← rpow_mul hx.le, mul_assoc, ← rpow_add hx]; congr 2; ring

/-- **The power substitution on the open unit interval and its weighted integrand.**
For $a>0$, $g(x)=x^a$ maps $(0,1)$ bijectively onto itself with smooth inverse $y\mapsto y^{1/a}$.
Both maps are smooth there and $g'(x)>0$. For every real $b$ the transformed density for
$f(y)=y^b$ is $|g'(x)| f(g(x))=a x^{a(b+1)-1}$ on $(0,1)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.6, p. 138, poses substitution on an open bounded Jordan measurable set. The power family
and its density formula are derived here. -/
theorem power_chart {a : ℝ} (ha : 0 < a) :
    let g := fun x : ℝ => x ^ a
    let h := fun y : ℝ => y ^ a⁻¹
    BijOn g U U ∧ LeftInvOn h g U ∧ RightInvOn h g U ∧ ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ h U ∧
      ∀ x ∈ U, 0 < deriv g x ∧ ∀ b : ℝ, |deriv g x| * (g x) ^ b = a * x ^ (a * (b + 1) - 1) := by
  dsimp only
  have maps {c : ℝ} (hc : 0 < c) : MapsTo (fun x : ℝ => x ^ c) U U := fun _ hx =>
    ⟨rpow_pos_of_pos hx.1 _, rpow_lt_one hx.1.le hx.2 hc⟩
  have left {u v : ℝ} (h : u * v = 1) : LeftInvOn (fun x : ℝ => x ^ v) (fun x : ℝ => x ^ u) U :=
    fun x hx => by change (x ^ u) ^ v = x; rw [← rpow_mul hx.1.le, h, rpow_one]
  have hL := left (mul_inv_cancel₀ ha.ne')
  have hR := left (inv_mul_cancel₀ ha.ne')
  refine ⟨⟨maps ha, hL.injOn, fun y hy => ⟨y ^ a⁻¹, maps (inv_pos.mpr ha) hy, hR hy⟩⟩,
    hL, hR, fun x hx => (contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt,
    fun x hx => (contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt, fun x hx => ⟨?_, ?_⟩⟩
  · rw [(hasDerivAt_rpow_const (Or.inl hx.1.ne')).deriv]; exact mul_pos ha (rpow_pos_of_pos hx.1 _)
  · exact fun _ => density ha hx.1

/-- **Exact threshold for a proper tagged integral after a power substitution.**
Fix $a>0$, $b\in\mathbb R$, $g(x)=x^a$ and $f(y)=y^b$. Let $w$ agree with $|g'|(f\circ g)$ on
$(0,1)$, with arbitrary finite endpoint values. Then $w$ is tagged Riemann integrable on
$[0,1]$ if and only if $a(b+1)\ge1$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.6, p. 138, poses an open-set substitution formula. This endpoint criterion for the
weighted power family and its independence of the endpoint assignments are derived here. -/
theorem tagged_weight_iff {a b : ℝ} (ha : 0 < a) {w : ℝ → ℝ}
    (hw : ∀ x ∈ U, w x = |deriv (fun t : ℝ => t ^ a) x| * (x ^ a) ^ b) :
    BoxIntegral.Integrable B IntegrationParams.Riemann (fun z => w (z 0)) BoxAdditiveMap.volume ↔
      1 ≤ a * (b + 1) := by
  let p := a * (b + 1) - 1
  have he (x) (hx : x ∈ U) : w x = a * x ^ p := (hw x hx).trans (density ha hx.1)
  constructor
  · intro hi; by_contra! h
    obtain ⟨C, hC⟩ := exists_forall_abs_le_of_integrable_riemann hi
    have hlim : Tendsto (fun x : ℝ => a * x ^ p) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by dsimp [p]; linarith)).const_mul_atTop ha
    have hI : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ U := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨x, hx, hbig⟩ := (hI.and (hlim.eventually_gt_atTop C)).exists
    have H := hC (fun _ => x) ⟨fun _ => hx.1.le, fun _ => hx.2.le⟩
    change |w x| ≤ C at H; rw [he _ hx, abs_of_pos (mul_pos ha (rpow_pos_of_pos hx.1 _))] at H
    exact hbig.not_ge H
  · intro h
    have hp : 0 ≤ p := sub_nonneg.mpr h
    let C := max a (max |w 0| |w 1|)
    apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero (I := B)
      (f := fun z => w (z 0)) ?_).mpr
    · have hae (c : ℝ) : ∀ᵐ z : Fin 1 → ℝ ∂volume, z 0 ≠ c := by
        rw [volume_pi]; exact Measure.ae_eval_ne (fun _ : Fin 1 => (volume : Measure ℝ)) 0 c
      apply measure_mono_null _ (measure_union_null (ae_iff.mp (hae 0)) (ae_iff.mp (hae 1)))
      rintro z ⟨hz, hn⟩
      by_contra hex
      have hn₀ : z 0 ≠ 0 := fun he => hex (Or.inl (not_not_intro he))
      have hn₁ : z 0 ≠ 1 := fun he => hex (Or.inr (not_not_intro he))
      have hinner : z 0 ∈ U := ⟨lt_of_le_of_ne (hz.1 0) hn₀.symm, lt_of_le_of_ne (hz.2 0) hn₁⟩
      apply hn
      have hc : ContinuousAt (fun y : Fin 1 → ℝ => a * (y 0) ^ p) z :=
        continuousAt_const.mul ((continuous_rpow_const hp).comp (continuous_apply 0)).continuousAt
      apply (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [(continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hinner)]
        with y hy using he _ hy
    · refine ⟨C, fun z hz => ?_⟩
      rcases (hz.1 0).eq_or_lt with h0 | hx
      · change (0 : ℝ) = z 0 at h0; rw [← h0]; exact (le_max_left ..).trans (le_max_right ..)
      rcases (hz.2 0).eq_or_lt with h1 | hy
      · change z 0 = (1 : ℝ) at h1; rw [h1]; exact (le_max_right ..).trans (le_max_right ..)
      rw [he _ ⟨hx, hy⟩, abs_of_nonneg (mul_nonneg ha.le (rpow_nonneg hx.le _))]
      exact (mul_le_of_le_one_right ha.le (rpow_le_one hx.le hy.le hp)).trans (le_max_left ..)

/-- **Cutoff integrals converge even when the weighted power has no proper Riemann integral.**
Let $a>0$ and $b>-1$. For $0<\delta<1$, the integral of $|g'(x)|g(x)^b$ for $g(x)=x^a$ from
$\delta$ to one is $(1-\delta^{a(b+1)})/(b+1)$. Its limit as $\delta\downarrow0$ is $1/(b+1)$,
the integral of $y^b$ on $[0,1]$. All interval integral values here use Lebesgue length.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.6, p. 138, suggests exhaustion by compact sets. The exact cutoff formulas and limits
for power substitutions are derived here. -/
theorem cutoff_values {a b : ℝ} (ha : 0 < a) (hb : -1 < b) :
    let w := fun x : ℝ => |deriv (fun t : ℝ => t ^ a) x| * (x ^ a) ^ b
    (∀ δ ∈ U, (∫ x in δ..1, w x) = (1 - δ ^ (a * (b + 1))) / (b + 1)) ∧
      Tendsto (fun δ : ℝ => ∫ x in δ..1, w x) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..1, y ^ b)) ∧
      (∫ y in (0 : ℝ)..1, y ^ b) = 1 / (b + 1) := by
  dsimp only
  have hb' : 0 < b + 1 := by linarith
  have hp := mul_pos ha hb'
  have H (δ) (hδ : δ ∈ U) : (∫ x in δ..1, |deriv (fun t : ℝ => t ^ a) x| * (x ^ a) ^ b) =
      (1 - δ ^ (a * (b + 1))) / (b + 1) := by
    have hpow : a * (b + 1) - 1 + 1 = a * (b + 1) := by ring
    calc _ = ∫ x in δ..1, a * x ^ (a * (b + 1) - 1) := by
           apply intervalIntegral.integral_congr; rw [uIcc_of_le hδ.2.le]
           exact fun x hx => density ha (hδ.1.trans_le hx.1)
         _ = _ := by
           rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), hpow,
             one_rpow]; field_simp
  have hval : (∫ y in (0 : ℝ)..1, y ^ b) = 1 / (b + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow hb'.ne']; ring
  refine ⟨H, ?_, hval⟩; rw [hval]
  have ht := (continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))
  have ht' : Tendsto (fun x : ℝ => x ^ (a * (b + 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow hp.ne'] using ht.continuousWithinAt.tendsto (s := Ioi 0)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht').div_const (b + 1)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using (H δ hδ).symm

end PowerSubstitutionEndpoint
