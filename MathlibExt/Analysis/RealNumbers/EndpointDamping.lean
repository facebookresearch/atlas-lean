/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Endpoint weights on an open interval

A zero of the weight at an endpoint kills any bounded oscillation there. At an endpoint
where the weight is nonzero, the product can have a finite limit only if the original function
does. The two endpoints need not be treated alike.
-/

public section

open Set Filter Topology Bornology

namespace Real

private theorem exists_mul_limit_iff {α : Type*} {l : Filter α} {w f : α → ℝ} {c : ℝ}
    (hw : Tendsto w l (𝓝 c)) (hb : IsBoundedUnder (· ≤ ·) l (fun x ↦ ‖f x‖)) :
    (∃ v, Tendsto (fun x ↦ w x * f x) l (𝓝 v)) ↔ c = 0 ∨ ∃ v, Tendsto f l (𝓝 v) := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr ⟨v / c, (hv.div hw hc).congr' ?_⟩
      filter_upwards [hw.eventually_ne hc] with x hx
      exact mul_div_cancel_left₀ _ hx
  · rintro (rfl | ⟨v, hv⟩)
    · exact ⟨0, hw.zero_mul_isBoundedUnder_le hb⟩
    · exact ⟨c * v, hw.mul hv⟩

private theorem exists_limit_of_uniformContinuousOn {s : Set ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hg : UniformContinuousOn g s) [(𝓝[s] x).NeBot] : ∃ v, Tendsto g (𝓝[s] x) (𝓝 v) :=
  cauchy_map_iff_exists_tendsto.mp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hg inf_le_right)

/-- **Endpoint criterion for uniform continuity of a weighted function.**
Let $a<b$ be real, let $w$ be real-valued and continuous on $[a,b]$, and let $f$ be real-valued,
bounded and continuous on $(a,b)$. The product $wf$ is uniformly continuous on $(a,b)$ if and
only if both conditions hold: either $w(a)=0$ or $f$ has a finite right limit at $a$, and either
$w(b)=0$ or $f$ has a finite left limit at $b$.

Source: Uniform continuity for the particular weight $x(1-x)$ on $(0,1)$ is posed as an exercise
in Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.7, p. 143, https://www.jirka.org/ra/.
The criterion for a general weight, including its converse, is derived here. -/
theorem uniformContinuousOn_weight_mul_iff {a b : ℝ} (hab : a < b) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Ioo a b))
    (hb : IsBounded (f '' Ioo a b)) :
    UniformContinuousOn (fun x ↦ w x * f x) (Ioo a b) ↔
      (w a = 0 ∨ ∃ v, Tendsto f (𝓝[>] a) (𝓝 v)) ∧ (w b = 0 ∨ ∃ v, Tendsto f (𝓝[<] b) (𝓝 v)) := by
  have := left_nhdsWithin_Ioo_neBot hab
  have := right_nhdsWithin_Ioo_neBot hab
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have point (x : ℝ) (hx : x ∈ Icc a b) := exists_mul_limit_iff (l := 𝓝[Ioo a b] x)
    (show Tendsto w _ (𝓝 (w x)) from (hw x hx).mono Ioo_subset_Icc_self)
    (show IsBoundedUnder (· ≤ ·) _ (fun y ↦ ‖f y‖) from ⟨M, eventually_map.mpr
      (eventually_mem_nhdsWithin.mono fun y hy ↦ hM _ (mem_image_of_mem _ hy))⟩)
  rw [← nhdsWithin_Ioo_eq_nhdsGT hab, ← nhdsWithin_Ioo_eq_nhdsLT hab,
    ← point a (left_mem_Icc.mpr hab.le), ← point b (right_mem_Icc.mpr hab.le)]
  constructor
  · intro h
    exact ⟨exists_limit_of_uniformContinuousOn h, exists_limit_of_uniformContinuousOn h⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hmul := (hw.mono Ioo_subset_Icc_self).mul hf
    rw [nhdsWithin_Ioo_eq_nhdsGT hab] at hu
    rw [nhdsWithin_Ioo_eq_nhdsLT hab] at hv
    have hext := continuousOn_Icc_extendFrom_Ioo hmul hu hv
    exact ((isCompact_Icc.uniformContinuousOn_of_continuous hext).mono Ioo_subset_Icc_self).congr
      (extendFrom_extends hmul)

/-- **Uniform continuity after multiplication by the quadratic endpoint weight.**
If $f:(0,1)\to\mathbb R$ is bounded and continuous, then the function
$x\mapsto x(1-x)f(x)$ is uniformly continuous on $(0,1)$.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.4,
Exercise 3.4.7, p. 143, https://www.jirka.org/ra/. -/
theorem uniformContinuousOn_quadratic_weight_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (hb : IsBounded (f '' Ioo 0 1)) : UniformContinuousOn (fun x ↦ x * (1 - x) * f x) (Ioo 0 1) :=
  (uniformContinuousOn_weight_mul_iff zero_lt_one (w := fun x ↦ x * (1 - x)) (by fun_prop) hf hb).2
    ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩

private theorem no_finite_cos_limit_atTop : ¬ ∃ v : ℝ, Tendsto cos atTop (𝓝 v) := by
  rintro ⟨v, h⟩
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hm := hp.atTop_add (tendsto_const_nhds (x := π))
  have h₁ : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, cos_nat_mul_two_pi] using h.comp hp
  have h₂ : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, cos_nat_mul_two_pi_add_pi] using h.comp hm
  linarith [tendsto_nhds_unique tendsto_const_nhds h₁, tendsto_nhds_unique tendsto_const_nhds h₂]

/-- **Weights giving uniform continuity for every bounded continuous input.**
Let $a<b$ be real and let $w$ be real-valued and continuous on $[a,b]$. The product $wf$ is
uniformly continuous on $(a,b)$ for every bounded continuous $f:(a,b)\to\mathbb R$ if and
only if $w(a)=w(b)=0$.

Source: The case $w(x)=x(1-x)$ on $(0,1)$ is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §3.4, Exercise 3.4.7, p. 143, https://www.jirka.org/ra/.
The characterization of all such weights is derived here. -/
theorem uniformContinuousOn_weight_mul_forall_iff {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Ioo a b) → IsBounded (f '' Ioo a b) →
      UniformContinuousOn (fun x ↦ w x * f x) (Ioo a b)) ↔ w a = 0 ∧ w b = 0 := by
  constructor
  · intro h
    have hbd (g : ℝ → ℝ) : IsBounded ((fun x ↦ cos (g x)) '' Ioo a b) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩
    constructor
    · let f (x : ℝ) := cos (x - a)⁻¹
      have hc : ContinuousOn f (Ioo a b) := continuous_cos.comp_continuousOn
        ((continuous_id.sub continuous_const).continuousOn.inv₀ fun x hx ↦ sub_ne_zero.mpr hx.1.ne')
      have he := (uniformContinuousOn_weight_mul_iff hab hw hc (hbd _)).mp (h f hc (hbd _))
      refine he.1.resolve_right ?_
      rintro ⟨v, hv⟩
      apply no_finite_cos_limit_atTop
      have hinv : Tendsto (fun r : ℝ ↦ a + r⁻¹) atTop (𝓝[>] a) := by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ)),
          (eventually_gt_atTop 0).mono fun r hr ↦ lt_add_of_pos_right _ (inv_pos.mpr hr)⟩
      exact ⟨v, by simpa [f, Function.comp_def] using hv.comp hinv⟩
    · let f (x : ℝ) := cos (b - x)⁻¹
      have hc : ContinuousOn f (Ioo a b) := continuous_cos.comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.inv₀ fun x hx ↦ sub_ne_zero.mpr hx.2.ne')
      have he := (uniformContinuousOn_weight_mul_iff hab hw hc (hbd _)).mp (h f hc (hbd _))
      refine he.2.resolve_right ?_
      rintro ⟨v, hv⟩
      apply no_finite_cos_limit_atTop
      have hinv : Tendsto (fun r : ℝ ↦ b - r⁻¹) atTop (𝓝[<] b) := by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ)),
          (eventually_gt_atTop 0).mono fun r hr ↦ sub_lt_self _ (inv_pos.mpr hr)⟩
      exact ⟨v, by simpa [f, Function.comp_def] using hv.comp hinv⟩
  · rintro ⟨ha, hb⟩ f hf hbd
    exact (uniformContinuousOn_weight_mul_iff hab hw hf hbd).mpr ⟨Or.inl ha, Or.inl hb⟩

end Real
