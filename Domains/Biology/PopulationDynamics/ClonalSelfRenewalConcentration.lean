/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.Lebesgue.SmithVolterraCantor
public import MathlibExt.MeasureTheory.Integral.ExponentialPlateau
public import Domains.Biology.PopulationDynamics.ClonalFeedbackEnergy
import Mathlib.Tactic.Module
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Closed maximizer sets and mass on the trait space

Lebesgue measure of a set in the closure of the trait space is not the measure seen by
trait densities. This distinction matters for strong convergence, but does not rule out
convergence to a measure on the closure in a weaker topology.
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace ClonalSelfRenewal

/-- For a closed nowhere-dense nonempty subset `F` of `[0,1]`, remove it from `(0,1)`.
The remaining open bounded trait space has closure `[0,1]`. The specified continuous fitness
is strictly between zero and one there and attains its maximum `3/4` exactly on `F`.
Sources: Busse, Gwiazda and Marciniak-Czochra, *Mass concentration in a nonlocal model
of clonal selection* (2016), Eq. (4) and Assumption 1; construction derived here. -/
theorem boundary_maximizers {F : Set ℝ} (hF : IsClosed F) (hthin : interior F = ∅)
    (hsub : F ⊆ Icc 0 1) (hne : F.Nonempty) :
    let Ω := Ioo 0 1 \ F
    let a := fun x : ℝ => 3 / 4 - (1 / 4) * infDist x F
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure Ω = Icc 0 1 ∧ Continuous a ∧
    (∀ x ∈ closure Ω, 0 < a x ∧ a x < 1) ∧
    IsGreatest (a '' closure Ω) (3 / 4) ∧ {x ∈ closure Ω | a x = 3 / 4} = F := by
  dsimp only
  have hcl : closure (Ioo 0 1 \ F) = Icc 0 1 := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact (closure_mono sdiff_subset).antisymm (closure_minimal
      ((interior_eq_empty_iff_dense_compl.mp hthin).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure)
  obtain ⟨y, hy⟩ := hne
  have hyI := hsub hy
  refine ⟨isOpen_Ioo.sdiff hF, (Metric.isBounded_Ioo 0 1).subset sdiff_subset,
    hcl, continuous_const.sub (continuous_const.mul (continuous_infDist_pt F)), ?_⟩
  rw [hcl]
  refine ⟨?_, ⟨⟨y, hyI, by simp [infDist_zero_of_mem hy]⟩, ?_⟩, ?_⟩
  · intro x hx
    have h := infDist_le_dist_of_mem (x := x) hy
    rw [Real.dist_eq] at h
    have hd : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hyI.2], by linarith [hx.2, hyI.1]⟩
    constructor <;> linarith [infDist_nonneg (x := x) (s := F)]
  · rintro _ ⟨x, _, rfl⟩
    linarith [infDist_nonneg (x := x) (s := F)]
  · ext x
    constructor
    · rintro ⟨_, hx⟩
      exact (hF.mem_iff_infDist_zero ⟨y, hy⟩).mpr (by linarith)
    · intro hx
      exact ⟨hsub hx, by simp [infDist_zero_of_mem hx]⟩

/-- On a measurable trait space `Ω`, let `u(t)` converge strongly in `L¹(volume.restrict Ω)`
to `g`, which vanishes almost everywhere outside `F`. If `Ω` and `F` are disjoint, the limit
is zero in `L¹` and the integrals of `u(t)` tend to zero. No sign assumption is needed.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Theorem 1(ii) and Corollary 2;
compatibility obstruction derived here using continuity of the integral. -/
theorem zero_mass_of_boundary_support {Ω F : Set ℝ} (hΩ : MeasurableSet Ω)
    (hd : Disjoint Ω F) {u : ℝ → ℝ →₁[volume.restrict Ω] ℝ} {g : ℝ →₁[volume.restrict Ω] ℝ}
    (hu : Tendsto u atTop (𝓝 g)) (hs : ∀ᵐ x ∂volume.restrict Ω, x ∉ F → g x = 0) :
    g = 0 ∧ Tendsto (fun t => ∫ x, u t x ∂volume.restrict Ω) atTop (𝓝 0) := by
  have hg : g = 0 := by
    apply Lp.ext
    filter_upwards [ae_restrict_mem hΩ, hs, Lp.coeFn_zero ℝ 1 (volume.restrict Ω)] with x hx h z
    rw [z]
    exact h (fun hf => disjoint_left.mp hd hx hf)
  refine ⟨hg, ?_⟩
  have ht := (L1.continuous_integral.tendsto g).comp hu
  rw [hg, L1.integral_zero] at ht
  simpa only [Function.comp_def, L1.integral_eq_integral] using ht

/-- With the centered Smith–Volterra–Cantor set removed from `(0,1)`, the maximizers on the
closure have ambient measure `1/2`, yet are disjoint from the open bounded trait space.
For any strongly convergent family of integrable densities whose limit is supported on those
maximizers, its total mass cannot tend to `1/2`, the positive equilibrium value for
`p = d = K = 1` and maximum `3/4`.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (3), Assumption 1(iv), Theorem 1(ii)
and Corollary 2; counterexample to simultaneous conclusions derived here. -/
theorem smithVolterraCantor_counterexample :
    let F := SmithVolterraCantor.carrier
    let Ω := Ioo 0 1 \ F
    let a := fun x : ℝ => 3 / 4 - (1 / 4) * infDist x F
    let M := {x ∈ closure Ω | a x = 3 / 4}
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure Ω = Icc 0 1 ∧ Continuous a ∧
    (∀ x ∈ closure Ω, 0 < a x ∧ a x < 1) ∧ IsGreatest (a '' closure Ω) (3 / 4) ∧
    M = F ∧ volume M = ENNReal.ofReal (1 / 2) ∧ 0 < volume M ∧ M ∩ Ω = ∅ ∧
    ∀ (u : ℝ → ℝ →₁[volume.restrict Ω] ℝ) (g : ℝ →₁[volume.restrict Ω] ℝ),
      Tendsto u atTop (𝓝 g) → (∀ᵐ x ∂volume.restrict Ω, x ∉ M → g x = 0) →
      ¬ Tendsto (fun t => ∫ x, u t x ∂volume.restrict Ω) atTop (𝓝 (1 / 2)) := by
  obtain ⟨hc, hsub, hi, hv⟩ := SmithVolterraCantor.carrier_properties
  have hpos : 0 < volume SmithVolterraCantor.carrier := by rw [hv]; positivity
  obtain ⟨ho, hb, hcl, ha, har, hm, he⟩ := boundary_maximizers hc hi hsub
    (nonempty_of_measure_ne_zero hpos.ne')
  dsimp only
  rw [he]
  have hd : Disjoint (Ioo 0 1 \ SmithVolterraCantor.carrier) SmithVolterraCantor.carrier :=
    disjoint_left.mpr fun _ hx hf => hx.2 hf
  refine ⟨ho, hb, hcl, ha, har, hm, rfl, hv, hpos, hd.symm.inter_eq, ?_⟩
  intro u g hu hs hmass
  have hzero := (zero_mass_of_boundary_support ho.measurableSet hd hu hs).2
  have := tendsto_nhds_unique hzero hmass
  norm_num at this

private theorem clock_unbounded {J q : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hq : Tendsto q atTop (𝓝 c)) (hJ : ∀ t ∈ Ici 0, HasDerivWithinAt J (q t) (Ici 0) t) :
    Tendsto J atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hq.eventually_const_lt (half_lt_self hc)).and
    (eventually_gt_atTop (0 : ℝ)))
  have hc₂ := half_pos hc
  apply Filter.tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_gt_atTop T, eventually_ge_atTop (T + (N - J T) / (c / 2))] with t ht hN
  have hT₀ := (hT T le_rfl).2
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope J q ht
    (fun s hs => (hJ s (hT₀.le.trans hs.1)).continuousWithinAt.mono
      (fun _ h => hT₀.le.trans h.1))
    (fun s hs => (hJ s (hT₀.le.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (hT₀.trans hs.1)))
  have hh := ((div_le_iff₀ hc₂).mp (show (N - J T) / (c / 2) ≤ t - T by linarith))
  have hmul := (eq_div_iff (sub_pos.mpr ht).ne').mp he
  nlinarith only [hh, hmul, mul_le_mul_of_nonneg_right (hT s hs.1.le).1.le (sub_nonneg.mpr ht.le)]

/-- Let the trait measure be Lebesgue measure restricted to `Ω`. Assume a measurable fitness
`a` bounded between zero and `A` almost everywhere there, `1/2 < A < 1`, and positive
rates `p,d,K`. Assume the integrable initial dividing density `w` is strictly positive a.e.
and `{a=A} ∩ Ω` has positive Lebesgue measure. Let the two `L¹` compartments satisfy the
integrated dividing equation `u(t,x)=w(x) exp(a(x) J(t)-pt)`, the feedback clock equation
`J'=2p/(1+K∫v)` starting at zero, and the sum of the two compartment equations
`(u+v)' = p u - d v`, with nonnegative mature mass at forward times. Derivatives at zero
are right derivatives. Both densities converge strongly to multiples of the *dividing*
initial density restricted to the plateau; their respective masses are `(d/p)R` and `R`,
where `R=(2A-1)/K`. Neither convergence of the clock nor convergence of the masses is assumed.
Sources: Busse, Gwiazda and Marciniak-Czochra, *Mass concentration in a nonlocal model of
clonal selection* (2016), Eqs. (3), (13), Theorem 1(ii) and Corollary 2; positive-plateau
condition and mature-cell profile corrected here. -/
theorem positive_plateau_concentration {Ω : Set ℝ} {a w J : ℝ → ℝ} {p d K A : ℝ}
    (ha : Measurable a) (hp : 0 < p) (hd : 0 < d) (hK : 0 < K) (hA : 1 / 2 < A) (hA₁ : A < 1)
    (hwa : ∀ᵐ x ∂volume.restrict Ω, a x ∈ Icc 0 A) (hw : Integrable w (volume.restrict Ω))
    (hwp : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (hM : 0 < volume ({x | a x = A} ∩ Ω))
    {u v : ℝ → ℝ →₁[volume.restrict Ω] ℝ} (hJ₀ : J 0 = 0)
    (hY : ∀ t ∈ Ici 0, 0 ≤ L1.integral (v t))
    (hJ : ∀ t ∈ Ici 0, HasDerivWithinAt J (2 * p / (1 + K * L1.integral (v t))) (Ici 0) t)
    (hu : ∀ t ∈ Ici 0, ∀ᵐ x ∂volume.restrict Ω,
      u t x = w x * Real.exp (a x * J t - p * t))
    (hS : ∀ t ∈ Ici 0, HasDerivWithinAt (fun s => u s + v s) (p • u t - d • v t) (Ici 0) t) :
    let W := (hw.indicator (measurableSet_eq_fun ha measurable_const :
      MeasurableSet {x | a x = A})).toL1 _
    let R := (2 * A - 1) / K
    0 < L1.integral W ∧ Tendsto u atTop (𝓝 ((d / p * R / L1.integral W) • W)) ∧
      Tendsto v atTop (𝓝 ((R / L1.integral W) • W)) := by
  let μ := (volume : Measure ℝ).restrict Ω
  let g x := A - a x
  have hg : Measurable g := measurable_const.sub ha
  have hgap : ∀ᵐ x ∂μ, g x ∈ Icc 0 1 := hwa.mono fun x hx =>
    ⟨sub_nonneg.mpr hx.2, by dsimp [g]; linarith [hx.1]⟩
  have hn := hgap.mono fun _ hx => hx.1
  let F := ExponentialPlateau.plateau hw hg
  let m := L1.integral F
  let T := ExponentialPlateau.tilt hw hg hn
  have hs : {x | g x = 0} = {x | a x = A} := by ext x; simp [g, sub_eq_zero, eq_comm]
  have hmeas : MeasurableSet {x | a x = A} := measurableSet_eq_fun ha measurable_const
  obtain ⟨hm, ht⟩ := ExponentialPlateau.plateau_mass_bounds hw hg hn hwp (by
    change 0 < μ {x | g x = 0}; rw [hs, Measure.restrict_apply hmeas]; exact hM)
  let X t := L1.integral (u t)
  let Y t := L1.integral (v t)
  let q t := 2 * p / (1 + K * Y t)
  let R := (2 * A - 1) / K
  let P := d / p * R
  have hden (t : ℝ) (ht : t ∈ Ici 0) : 0 < 1 + K * Y t := by
    have := hY t ht; dsimp [Y]; positivity
  have hqp (t : ℝ) (ht : t ∈ Ici 0) : 0 < q t := div_pos (by positivity) (hden t ht)
  have hq₂ (t : ℝ) (ht : t ∈ Ici 0) : q t ≤ 2 * p := (div_le_iff₀ (hden t ht)).mpr (by
    nlinarith only [mul_nonneg hp.le (mul_nonneg hK.le (hY t ht))])
  have hJp (t : ℝ) (ht : t ∈ Ici 0) : 0 ≤ J t := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hJ s hs).continuousWithinAt)
      (fun s hs => (hJ s (interior_subset hs)).mono interior_subset)
      (fun s hs => (hqp s (interior_subset hs)).le)
    simpa [hJ₀] using hmono (show 0 ∈ Ici (0 : ℝ) from le_rfl) ht ht
  let E t := Real.exp (A * J t - p * t)
  let Z r := ∫ x, w x * Real.exp (-g x * r) ∂μ
  let Z' r := ∫ x, w x * Real.exp (-g x * r) * -g x ∂μ
  let z t := Z (J t)
  let e t := Z' (J t) * q t / z t
  have hTmass (t : ℝ) (ht₀ : t ∈ Ici 0) : L1.integral (T (J t)) = z t := by
    rw [L1.integral_eq_integral]
    apply integral_congr_ae
    simpa only [T, ExponentialPlateau.tilt, max_eq_left (hJp t ht₀), z, Z] using
      (ExponentialPlateau.integrable_tilt hw hg hn (J t)).coeFn_toL1
  have hz (t : ℝ) (ht₀ : t ∈ Ici 0) : m ≤ z t := (ht (J t)).trans_eq (hTmass t ht₀)
  have huform (t : ℝ) (ht₀ : t ∈ Ici 0) : u t = E t • T (J t) := by
    apply Lp.ext
    filter_upwards [hu t ht₀, Lp.coeFn_smul (E t) (T (J t)),
      (ExponentialPlateau.integrable_tilt hw hg hn (J t)).coeFn_toL1] with x hx hsm hwx
    rw [hx, hsm]
    change _ = E t * (T (J t) x)
    change T (J t) x = _ at hwx
    rw [hwx, max_eq_left (hJp t ht₀)]
    dsimp only [E]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp [g]; ring
  have hXform (t : ℝ) (ht₀ : t ∈ Ici 0) : X t = E t * z t := by
    simp only [X, huform t ht₀, L1.integral_smul, smul_eq_mul, hTmass t ht₀]
  have hZ (t : ℝ) (ht₀ : t ∈ Ici 0) := ExponentialPlateau.hasDerivAt_tilt_mass hw hg
    (hwp.mono fun _ h => h.le) hgap (hJp t ht₀)
  have hz' (t : ℝ) (ht₀ : t ∈ Ici 0) : HasDerivWithinAt z (e t * z t) (Ici 0) t := by
    have hzn := (hm.trans_le (hz t ht₀)).ne'
    have hh : HasDerivAt Z (Z' (J t)) (J t) := (hZ t ht₀).1
    exact (hh.comp_hasDerivWithinAt t (hJ t ht₀)).congr_deriv (by
      change Z' (J t) * q t = Z' (J t) * q t / z t * z t
      rw [div_mul_cancel₀ _ hzn])
  have hS' (t : ℝ) (ht₀ : t ∈ Ici 0) : HasDerivWithinAt (fun s => X s + Y s)
      (p * X t - d * Y t) (Ici 0) t := by
    have hi := (L1.integralCLM (μ := μ) (E := ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hS t ht₀)
    simpa only [Function.comp_def, map_add, map_sub, map_smul, smul_eq_mul, X, Y,
      L1.integral_eq] using hi
  obtain ⟨hXlim, hYlim⟩ := feedback_mass_limits hp hd hK hA hA₁ hm (X := X) (Y := Y)
    (fun t ht₀ => (hXform t ht₀) ▸ mul_pos (Real.exp_pos _) (hm.trans_le (hz t ht₀))) hY hz
    (B := 2 * p) (e := e) (by
      intro t ht₀
      have hpos := hm.trans_le (hz t ht₀)
      have hl : -z t ≤ Z' (J t) := (hZ t ht₀).2.1
      have hr : Z' (J t) ≤ 0 := (hZ t ht₀).2.2
      refine ⟨(le_div_iff₀ hpos).mpr ?_, div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hr (hqp t ht₀).le) hpos.le⟩
      nlinarith only [mul_le_mul_of_nonneg_right hl (hqp t ht₀).le,
        mul_le_mul_of_nonneg_right (hq₂ t ht₀) hpos.le]) hz' (by
      intro t ht₀
      have he' : HasDerivWithinAt E (E t * (A * q t - p)) (Ici 0) t := by
        simpa [E, q] using (((hJ t ht₀).const_mul A).sub
          ((hasDerivWithinAt_id t (Ici 0)).const_mul p)).exp
      have ht' := (he'.mul (hz' t ht₀)).congr_of_mem hXform ht₀
      convert ht' using 1
      rw [hXform t ht₀]
      dsimp only [q]
      ring) hS'
  have hR : 0 < R := div_pos (by linarith) hK
  have hq := (tendsto_const_nhds (x := 2 * p)).div
    ((hYlim.const_mul K).const_add 1) (by dsimp [R] at hR; positivity : 1 + K * R ≠ 0)
  have hclock := clock_unbounded (div_pos (by positivity : 0 < 2 * p)
    (by positivity : 0 < 1 + K * R)) hq hJ
  have htl : Tendsto (fun t => T (J t)) atTop (𝓝 F) :=
    (ExponentialPlateau.tendsto_tilt hw hg hn).comp hclock
  have hzlim : Tendsto z atTop (𝓝 m) := ((L1.continuous_integral.tendsto F).comp htl).congr'
    ((eventually_ge_atTop 0).mono fun t ht₀ => hTmass t ht₀)
  have hElim : Tendsto E atTop (𝓝 (P / m)) := (hXlim.div hzlim hm.ne').congr' (by
    filter_upwards [eventually_ge_atTop 0] with t ht₀
    change X t / z t = E t
    rw [hXform t ht₀, mul_div_cancel_right₀ _ (hm.trans_le (hz t ht₀)).ne'])
  let U := (P / m) • F
  have hul : Tendsto u atTop (𝓝 U) := (hElim.smul htl).congr'
    ((eventually_ge_atTop 0).mono fun t ht₀ => (huform t ht₀).symm)
  let S₀ := (1 + p / d) • U
  have hvforce : Tendsto (fun t => (p + d) • (u t - U)) atTop (𝓝 0) := by
    simpa only [sub_self, smul_zero] using (hul.sub_const U).const_smul (p + d)
  have hsl := LinearRelaxation.tendsto_zero_of_input_tendsto_zero hd hvforce
    (f := fun t => u t + v t - S₀) (by
    filter_upwards [eventually_gt_atTop 0] with t ht₀
    convert ((hS t ht₀.le).hasDerivAt (Ici_mem_nhds ht₀)).sub_const S₀ using 1
    dsimp only [S₀]
    rw [smul_sub d, smul_smul, show d * (1 + p / d) = p + d by field_simp; ring]
    module)
  have hvl : Tendsto v atTop (𝓝 ((R / m) • F)) := by
    have hh := (hsl.add_const S₀).sub hul
    convert hh using 1
    · funext t; abel
    · congr 1
      rw [zero_add]
      change (R / m) • F = (1 + p / d) • ((P / m) • F) - (P / m) • F
      rw [smul_smul, ← sub_smul]
      congr 1
      dsimp [P]
      field_simp
      ring
  have hFeq : F = (hw.indicator hmeas).toL1 _ := by
    apply Lp.ext
    have hh : ⇑F =ᵐ[μ] {x | g x = 0}.indicator w := Integrable.coeFn_toL1 _
    rw [hs] at hh
    exact hh.trans (hw.indicator hmeas).coeFn_toL1.symm
  dsimp only
  rw [← hFeq]
  exact ⟨hm, hul, hvl⟩

/-- Let `a` be measurable with `0 ≤ a ≤ A < 1` almost everywhere on `Ω` and let `p > 0`.
On forward times let a clock `J` start at zero and have derivative `q` in `[0,2p]`.
If an `L¹(Ω)` trajectory starts from the integrable weight `w` and has `L¹` derivative `du`
on forward times, represented by `(a q - p)u` on `[0,T]`, then its density at each time
in that interval is `w exp(a J - p t)` almost everywhere. No point evaluation of a norm
derivative is used.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eqs. (3), (13); strong-space
justification via a dominated derivative and uniqueness. -/
theorem dividing_density_formula {Ω : Set ℝ} {a w J q : ℝ → ℝ} {A p : ℝ}
    (ha : Measurable a) (ha₁ : A < 1) (hp : 0 < p)
    (hgap : ∀ᵐ x ∂volume.restrict Ω, a x ∈ Icc 0 A) (hw : Integrable w (volume.restrict Ω))
    (hJ₀ : J 0 = 0) (hq : ∀ t ∈ Ici 0, q t ∈ Icc 0 (2 * p))
    (hJ : ∀ t ∈ Ici 0, HasDerivWithinAt J (q t) (Ici 0) t)
    {u du : ℝ → ℝ →₁[volume.restrict Ω] ℝ} (hu₀ : ⇑(u 0) =ᵐ[volume.restrict Ω] w)
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (du t) (Ici 0) t)
    {endTime : ℝ} (heq : ∀ t ∈ Icc 0 endTime, ∀ᵐ x ∂volume.restrict Ω,
      du t x = (a x * q t - p) * u t x) :
    ∀ t ∈ Icc 0 endTime, ∀ᵐ x ∂volume.restrict Ω, u t x = w x * Real.exp (a x * J t - p * t) := by
  let μ := (volume : Measure ℝ).restrict Ω
  let g x := A - a x
  have hg : Measurable g := measurable_const.sub ha
  have h01 : ∀ᵐ x ∂μ, g x ∈ Icc 0 1 := hgap.mono fun x hx =>
    ⟨sub_nonneg.mpr hx.2, by dsimp [g]; linarith [hx.1]⟩
  let hn := h01.mono fun _ h => h.1
  let T := ExponentialPlateau.tilt hw hg hn
  let V := ExponentialPlateau.tilt (ExponentialPlateau.integrable_gap_weight hw hg h01) hg hn
  let E t := Real.exp (A * J t - p * t)
  let U t := E t • T (J t)
  let D t := (E t * (A * q t - p)) • T (J t) + E t • q t • V (J t)
  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hJ t ht).continuousWithinAt)
    (fun t ht => (hJ t (interior_subset ht)).mono interior_subset)
    (fun t ht => (hq t (interior_subset ht)).1)
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ J t := by simpa [hJ₀] using hmon le_rfl ht ht
  have hU (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt U (D t) (Ici 0) t := by
    have hT := (ExponentialPlateau.hasDerivWithinAt_tilt hw hg h01 (hpos t ht)).scomp
      t (hJ t ht) hpos
    have hE : HasDerivWithinAt E (E t * (A * q t - p)) (Ici 0) t := by
      simpa [E] using (((hJ t ht).const_mul A).sub
        ((hasDerivWithinAt_id t (Ici 0)).const_mul p)).exp
    change HasDerivWithinAt (T ∘ J) (q t • V (J t)) (Ici 0) t at hT
    simpa only [D, U, Function.comp_def, Pi.smul_def, add_comm] using hE.smul hT
  have hvals (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ,
      U t x = w x * Real.exp (a x * J t - p * t) ∧ D t x = (a x * q t - p) * U t x := by
    filter_upwards [Lp.coeFn_smul (E t) (T (J t)),
      Lp.coeFn_add ((E t * (A * q t - p)) • T (J t)) (E t • q t • V (J t)),
      Lp.coeFn_smul (E t * (A * q t - p)) (T (J t)), Lp.coeFn_smul (E t) (q t • V (J t)),
      Lp.coeFn_smul (q t) (V (J t)), (ExponentialPlateau.integrable_tilt hw hg hn (J t)).coeFn_toL1,
      (ExponentialPlateau.integrable_tilt (ExponentialPlateau.integrable_gap_weight hw hg h01)
        hg hn (J t)).coeFn_toL1] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆
    change T (J t) x = _ at h₅
    change V (J t) x = _ at h₆
    simp only [U, D, h₀, h₁, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h₂, h₃, h₄, h₅, h₆,
      max_eq_left (hpos t ht)]
    constructor
    · dsimp only [E]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; dsimp [g]; ring
    · dsimp only [g]; ring
  have h0 : u 0 = U 0 := by
    apply Lp.ext
    filter_upwards [hu₀, hvals 0 le_rfl] with x h₀ hx
    simpa only [h₀, hJ₀, mul_zero, sub_zero, Real.exp_zero, mul_one] using hx.1.symm
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 endTime) : ‖du t - D t‖ ≤ p * ‖u t - U t‖ := by
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
    apply integral_mono_ae (L1.integrable_coeFn _).norm ((L1.integrable_coeFn _).norm.const_mul _)
    filter_upwards [heq t ht, hvals t ht.1, Lp.coeFn_sub (du t) (D t),
      Lp.coeFn_sub (u t) (U t), hgap] with x h₁ h₂ h₃ h₄ h₅
    rw [h₃, h₄, Pi.sub_apply, Pi.sub_apply, h₁, h₂.2, ← mul_sub, Real.norm_eq_abs,
      abs_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply abs_le.mpr
    constructor
    · linarith only [mul_nonneg h₅.1 (hq t ht.1).1]
    · have h := mul_le_of_le_one_left (hq t ht.1).1 (h₅.2.trans ha₁.le)
      linarith only [h, (hq t ht.1).2]
  intro t ht
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => u s - U s) (f' := fun s => du s - D s) (a := 0) (b := t)
    (fun s hs => ((hu s hs.1).sub (hU s hs.1)).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => ((hu s hs.1).sub (hU s hs.1)).mono (Ici_subset_Ici.mpr hs.1))
    (sub_eq_zero.mpr h0) (fun s hs => hnorm s ⟨hs.1, hs.2.le.trans ht.2⟩) t
    (right_mem_Icc.mpr ht.1)
  rw [sub_eq_zero.mp hzero]
  exact (hvals t ht.1).mono fun _ h => h.1

end ClonalSelfRenewal
