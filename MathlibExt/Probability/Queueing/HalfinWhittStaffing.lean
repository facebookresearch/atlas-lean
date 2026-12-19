/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.RealServerErlangC
import MathlibExt.Probability.Distributions.GaussianCdf

/-! # The Halfin–Whitt limit for integer square-root staffing -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

private noncomputable abbrev theta (b : ℝ) :=
  (1 + b * BerryEsseenModel.normalCDF b / gaussianPDFReal 0 1 b)⁻¹

private lemma continuousAt_theta {β : ℝ} (hb : 0 < β) : ContinuousAt theta β := by
  have hΦ : Continuous BerryEsseenModel.normalCDF := continuous_cdf_gaussianReal 0 one_ne_zero
  have hφ : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have hp := gaussianPDFReal_pos 0 1 β one_ne_zero
  have hnn : 0 ≤ BerryEsseenModel.normalCDF β := cdf_nonneg _ _
  exact (continuousAt_const.add ((continuousAt_id.mul hΦ.continuousAt).div
    hφ.continuousAt hp.ne')).inv₀ (show 1 + β * BerryEsseenModel.normalCDF β /
      gaussianPDFReal 0 1 β ≠ 0 from (add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (mul_nonneg hb.le hnn) hp.le)).ne')

private noncomputable abbrev delay (n : ℕ) (a : ℝ) :=
  let u := a ^ n / ((n.factorial : ℝ) * (1 - a / n))
  u / ((∑ j ∈ range n, a ^ j / j.factorial) + u)

private lemma stable {s : ℝ → ℕ} {β : ℝ} (hb : 0 < β)
    (hs : Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β)) :
    ∀ᶠ a in atTop, a < (s a : ℝ) := by
  filter_upwards [hs.eventually (eventually_gt_nhds hb), eventually_gt_atTop (0 : ℝ)] with a h ha
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sqrt_pos.2 ha)).mp h)

-- Fix a nearby safety parameter on either side before taking the load to infinity.
private lemma delay_limit {s : ℝ → ℕ} {β : ℝ} (hb : 0 < β)
    (hs : Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β)) :
    Tendsto (fun a ↦ delay (s a) a) atTop (𝓝 (theta β)) := by
  let C (u a : ℝ) := (∫ x in Ioi (0 : ℝ), a * x * (1 + x) ^ (u - 1) * exp (-(a * x)))⁻¹
  obtain ⟨hi, hm, hl⟩ := erlangC_real_server_formula
  have hθ := (continuousAt_theta hb).tendsto
  have hCa : ∀ᶠ a in atTop, C (s a) a = delay (s a) a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), stable hb hs] with a ha hsa
    exact hi _ ha _ hsa
  apply tendsto_order.mpr; constructor
  · intro z hz
    obtain ⟨b, hβb, hzb⟩ := ((frequently_gt_nhds β).and_eventually
      (hθ.eventually (eventually_gt_nhds hz))).exists
    have hb' := hb.trans hβb
    filter_upwards [(hl b hb').eventually (eventually_gt_nhds hzb), hCa,
      hs.eventually (eventually_lt_nhds hβb), eventually_gt_atTop (0 : ℝ), stable hb hs]
      with a h hC hscale ha hsa
    rw [← hC]; apply h.trans_le
    apply (hm a ha).antitoneOn hsa (lt_add_of_pos_right a (mul_pos hb' (sqrt_pos.2 ha)))
    linarith [(div_lt_iff₀ (sqrt_pos.2 ha)).mp hscale]
  · intro z hz
    obtain ⟨b, hbβ, hb', hbz⟩ := ((frequently_lt_nhds β).and_eventually
      ((eventually_gt_nhds hb).and (hθ.eventually (eventually_lt_nhds hz)))).exists
    filter_upwards [(hl b hb').eventually (eventually_lt_nhds hbz), hCa,
      hs.eventually (eventually_gt_nhds hbβ), eventually_gt_atTop (0 : ℝ), stable hb hs]
      with a h hC hscale ha hsa
    rw [← hC]; apply lt_of_le_of_lt _ h
    apply (hm a ha).antitoneOn (lt_add_of_pos_right a (mul_pos hb' (sqrt_pos.2 ha))) hsa
    linarith [(lt_div_iff₀ (sqrt_pos.2 ha)).mp hscale]

-- The load and staffing denominators are asymptotically equivalent under either scaling.
private lemma scale_iff (s : ℝ → ℕ) {β : ℝ} (hb : 0 < β) :
    Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β) ↔
      Tendsto (fun a ↦ √(s a : ℝ) * (1 - a / (s a : ℝ))) atTop (𝓝 β) := by
  let f (a : ℝ) := ((s a : ℝ) - a) / √a
  let g (a : ℝ) := √(s a : ℝ) * (1 - a / (s a : ℝ))
  change Tendsto f _ _ ↔ Tendsto g _ _
  have equiv (a : ℝ) (ha : 0 < a) (hst : a < s a) : f a = g a * √((s a : ℝ) / a) := by
    have hn := ha.trans hst
    simp only [f, g, sqrt_div hn.le]
    field_simp [(sqrt_pos.2 ha).ne', hn.ne']; nlinarith [sq_sqrt hn.le]
  constructor
  · intro hf
    have rat : Tendsto (fun a ↦ (s a : ℝ) / a) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (hf.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop))
      rw [mul_zero, add_zero] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      change 1 + f a * (√a)⁻¹ = _
      dsimp only [f]; field_simp [ha.ne', (sqrt_pos.2 ha).ne']; nlinarith [sq_sqrt ha.le]
    have hr := rat.sqrt
    rw [sqrt_one] at hr
    have h := hf.div hr one_ne_zero
    rw [div_one] at h
    apply h.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ), stable hb hf] with a ha hst
    exact (div_eq_iff (sqrt_pos.2 (div_pos (ha.trans hst) ha)).ne').mpr (equiv _ ha hst)
  · intro hg
    have hst : ∀ᶠ a in atTop, a < (s a : ℝ) := by
      filter_upwards [hg.eventually (eventually_gt_nhds hb), eventually_gt_atTop (0 : ℝ)]
        with a h ha
      have hs : 0 < (s a : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (by
        intro hz; simp [g, ← hz] at h)
      exact (div_lt_one hs).mp (sub_pos.mp ((mul_pos_iff_of_pos_left (sqrt_pos.2 hs)).mp h))
    have hinf := tendsto_atTop_mono' atTop (hst.mono fun _ h ↦ h.le) tendsto_id
    have hr : Tendsto (fun a ↦ a / (s a : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hg.mul
        (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hinf)))
      rw [mul_zero, sub_zero] at h
      apply h.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ), hst] with a ha hsa
      change 1 - (√(s a : ℝ) * (1 - a / (s a : ℝ))) * (√(s a : ℝ))⁻¹ = _
      field_simp [(sqrt_pos.2 (ha.trans hsa)).ne']; ring
    have hrat := (hr.inv₀ one_ne_zero).sqrt
    simp only [inv_one, sqrt_one, inv_div] at hrat
    have h := hg.mul hrat
    rw [mul_one] at h
    apply h.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ), hst] with a ha hsa
    exact (equiv _ ha hsa).symm

private lemma round_scale {s : ℝ → ℕ} {β : ℝ}
    (herr : ∀ᶠ a in atTop, |(s a : ℝ) - (a + β * √a)| ≤ 1) :
    Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β) := by
  have hzero : Tendsto (fun a : ℝ ↦ ((s a : ℝ) - (a + β * √a)) / √a) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
    filter_upwards [herr, eventually_gt_atTop (0 : ℝ)] with a he ha
    change |((s a : ℝ) - (a + β * √a)) / √a| ≤ (√a)⁻¹
    rw [abs_div, abs_of_pos (sqrt_pos.2 ha), ← one_div]
    exact div_le_div_of_nonneg_right he (sqrt_nonneg _)
  have h := (tendsto_const_nhds (x := β)).add hzero
  rw [add_zero] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  field_simp [(sqrt_pos.2 ha).ne']; ring

/-- **Halfin–Whitt limit for integer and rounded server counts.**
Let $a$ be the offered load in an $M/M/s$ queue and $s(a)$ its integer staffing level. If
$(s(a)-a)/\sqrt a$ tends to $\beta>0$ as $a$ tends to infinity, then eventually $s(a)>a$ and
the Erlang C delay probability tends to $(1+\beta\Phi(\beta)/\varphi(\beta))^{-1}$, where
$\Phi$ and $\varphi$ are the standard normal distribution function and density. The scaling
condition is equivalent to $\sqrt{s(a)}(1-a/s(a))\to\beta$. Both rounding $a+\beta\sqrt a$
down and rounding it up give eventually stable queues with this same delay limit.

Source: A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *Refining Square Root
Staffing by Expanding Erlang C*, [§1, p. 1 and §2, (2.1), p. 3](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf#page=3),
for the square-root staffing regime and the limiting delay formula, which they attribute to
Halfin and Whitt (1981). The equivalence of the two scaling conditions and the floor and ceiling
staffing rules are not stated in the source and are proved here. -/
theorem halfin_whitt_integer_staffing {β : ℝ} (hb : 0 < β) :
    let C := fun (n : ℕ) (a : ℝ) ↦
      let u := a ^ n / ((n.factorial : ℝ) * (1 - a / n))
      u / ((∑ j ∈ range n, a ^ j / j.factorial) + u)
    let θ := (1 + β * BerryEsseenModel.normalCDF β / gaussianPDFReal 0 1 β)⁻¹
    let limit := fun (s : ℝ → ℕ) ↦ (∀ᶠ a in atTop, a < (s a : ℝ)) ∧
      Tendsto (fun a ↦ C (s a) a) atTop (𝓝 θ)
    (∀ s : ℝ → ℕ,
      (Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β) ↔
        Tendsto (fun a ↦ √(s a : ℝ) * (1 - a / (s a : ℝ))) atTop (𝓝 β)) ∧
      (Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β) → limit s)) ∧
    limit (fun a ↦ ⌊a + β * √a⌋₊) ∧ limit (fun a ↦ ⌈a + β * √a⌉₊) := by
  intro C θ limit
  have hlim (s : ℝ → ℕ) (h : Tendsto (fun a ↦ ((s a : ℝ) - a) / √a) atTop (𝓝 β)) :
      limit s := ⟨stable hb h, delay_limit hb h⟩
  refine ⟨fun s ↦ ⟨scale_iff s hb, hlim s⟩, hlim _ (round_scale ?_), hlim _ (round_scale ?_)⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hnn : 0 ≤ a + β * √a := by positivity
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (a + β * √a)],
      by linarith [Nat.floor_le hnn]⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hnn : 0 ≤ a + β * √a := by positivity
    exact abs_le.mpr ⟨by linarith [Nat.le_ceil (a + β * √a)],
      by linarith [Nat.ceil_lt_add_one hnn]⟩

end ProbabilityTheory
