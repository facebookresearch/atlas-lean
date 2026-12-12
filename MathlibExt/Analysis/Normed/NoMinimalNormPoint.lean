/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A closed convex set in `C([0,1])` without a point of minimal norm

Let $A$ be the set of continuous $f:[0,1]\to\mathbb R$ with
$\int_0^{1/2}f-\int_{1/2}^1f=1$. It is closed and convex in the sup norm. Every $f\in A$ has
$\|f\|>1$, since assuming $\|f\|\le1$ would force $f=1$ on $[0,1/2]$ and $f=-1$ on $[1/2,1]$.
On the other hand, for $0<\varepsilon<1/2$, rescaled clipped linear ramps through $1/2$, of
unscaled slope $-1/\varepsilon$, lie in $A$ with norm at most $1/(1-2\varepsilon)$. Hence the
infimum of the norm on $A$ is not attained.
-/

public section

open Set intervalIntegral MeasureTheory

namespace NoMinimalNormPoint

/-- The extension of a continuous function on `[0, 1]` to the real line, constant outside. -/
private noncomputable def ext (f : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one x)

private theorem continuous_ext (f : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (ext f) :=
  f.continuous.comp continuous_projIcc

/-- The functional `f ↦ ∫₀^{1/2} f - ∫_{1/2}^1 f`. -/
private noncomputable def L (f : C(Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..1 / 2, ext f x) - ∫ x in (1 / 2 : ℝ)..1, ext f x

private theorem abs_ext_le (f : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : |ext f x| ≤ ‖f‖ := by
  simpa [ext, Real.norm_eq_abs] using f.norm_coe_le_norm (projIcc 0 1 zero_le_one x)

private theorem L_linear :
    ∃ Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ, ∀ f, Λ f = L f := by
  refine ⟨{ toFun := L, map_add' := fun f g ↦ ?_, map_smul' := fun c f ↦ ?_ }, fun _ ↦ rfl⟩
  · have hf := continuous_ext f; have hg := continuous_ext g
    simp only [L, show ext (f + g) = fun x ↦ ext f x + ext g x from rfl]
    rw [integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    ring
  · simp only [L, show ext (c • f) = fun x ↦ c * ext f x from rfl, RingHom.id_apply,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    ring

private theorem abs_L_sub_le (f g : C(Icc (0 : ℝ) 1, ℝ)) : |L f - L g| ≤ ‖f - g‖ := by
  obtain ⟨Λ, hΛ⟩ := L_linear
  rw [← hΛ, ← hΛ, ← map_sub, hΛ]
  have hb : ∀ x, |ext (f - g) x| ≤ ‖f - g‖ := abs_ext_le (f - g)
  have h1 := norm_integral_le_of_norm_le_const (a := 0) (b := 1 / 2) (f := ext (f - g))
    fun x _ ↦ by rw [Real.norm_eq_abs]; exact hb x
  have h2 := norm_integral_le_of_norm_le_const (a := 1 / 2) (b := 1) (f := ext (f - g))
    fun x _ ↦ by rw [Real.norm_eq_abs]; exact hb x
  rw [Real.norm_eq_abs] at h1 h2
  rw [L]
  norm_num at h1 h2
  calc _ ≤ |∫ x in (0 : ℝ)..1 / 2, ext (f - g) x| + |∫ x in (1 / 2 : ℝ)..1, ext (f - g) x| :=
        abs_sub _ _
    _ ≤ ‖f - g‖ := by linarith

/-- Every element of the constraint set has norm strictly greater than one. -/
private theorem one_lt_norm {f : C(Icc (0 : ℝ) 1, ℝ)} (hf : L f = 1) : 1 < ‖f‖ := by
  by_contra hle
  push Not at hle
  have hF := continuous_ext f
  have hb : ∀ x, |ext f x| ≤ 1 := fun x ↦ (abs_ext_le f x).trans hle
  have hsum :
      (∫ x in (0 : ℝ)..1 / 2, (1 - ext f x)) + ∫ x in (1 / 2 : ℝ)..1, (1 + ext f x) = 0 := by
    rw [integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _),
      integral_add intervalIntegrable_const (hF.intervalIntegrable _ _)]
    simp only [L] at hf
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..1 / 2, (1 - ext f x) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by linarith [(abs_le.mp (hb x)).2]
  have hnn2 : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, (1 + ext f x) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by linarith [(abs_le.mp (hb x)).1]
  by_cases h : ext f (1 / 2) = 1
  · have hpos : 0 < ∫ x in (1 / 2 : ℝ)..1, (1 + ext f x) :=
      intervalIntegral.integral_pos (by norm_num) (by fun_prop)
        (fun x _ ↦ by linarith [(abs_le.mp (hb x)).1])
        ⟨1 / 2, ⟨le_rfl, by norm_num⟩, by rw [h]; norm_num⟩
    linarith
  · have hlt : ext f (1 / 2) < 1 := lt_of_le_of_ne (abs_le.mp (hb _)).2 h
    have hpos : 0 < ∫ x in (0 : ℝ)..1 / 2, (1 - ext f x) :=
      intervalIntegral.integral_pos (by norm_num) (by fun_prop)
        (fun x _ ↦ by linarith [(abs_le.mp (hb x)).2])
        ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by linarith⟩
    linarith

/-- For $0<\varepsilon$, the ramp equals $1$ on $x\le 1/2-\varepsilon$ and $-1$ on
$x\ge 1/2+\varepsilon$, with linear interpolation in between. -/
private noncomputable def ramp (ε : ℝ) (x : ℝ) : ℝ := max (-1) (min 1 ((1 / 2 - x) / ε))

private theorem continuous_ramp (ε : ℝ) : Continuous (ramp ε) := by
  unfold ramp; fun_prop

private theorem abs_ramp_le (ε x : ℝ) : |ramp ε x| ≤ 1 := by
  unfold ramp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- The ramp as an element of `C([0, 1])`. -/
private noncomputable def rampC (ε : ℝ) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ ramp ε x, (continuous_ramp ε).comp continuous_subtype_val⟩

private theorem ext_rampC (ε : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ext (rampC ε) x = ramp ε x := by
  simp [ext, rampC, projIcc_of_mem _ hx]

private theorem L_rampC_ge {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) : 1 - 2 * ε ≤ L (rampC ε) := by
  have hr := continuous_ramp ε
  -- on `[0, 1/2]` the ramp is at least `0`, and equals `1` on `[0, 1/2 - ε]`
  have h1 : 1 / 2 - ε ≤ ∫ x in (0 : ℝ)..1 / 2, ext (rampC ε) x := by
    have hcongr : (∫ x in (0 : ℝ)..1 / 2, ext (rampC ε) x) = ∫ x in (0 : ℝ)..1 / 2, ramp ε x :=
      integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        exact ext_rampC ε ⟨hx.1, by linarith [hx.2]⟩
    rw [hcongr]
    have hsplit := integral_add_adjacent_intervals
      (hr.intervalIntegrable (μ := volume) 0 (1 / 2 - ε))
      (hr.intervalIntegrable (μ := volume) (1 / 2 - ε) (1 / 2))
    have hA : (∫ x in (0 : ℝ)..1 / 2 - ε, ramp ε x) = 1 / 2 - ε := by
      rw [integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ ?_]
      · simp
      · rw [uIcc_of_le (by linarith)] at hx
        have : 1 ≤ (1 / 2 - x) / ε := by rw [le_div_iff₀ hε]; linarith [hx.2]
        change max (-1) (min 1 ((1 / 2 - x) / ε)) = 1
        rw [min_eq_left this]; norm_num
    have hB : 0 ≤ ∫ x in (1 / 2 - ε)..1 / 2, ramp ε x :=
      intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ by
        unfold ramp
        exact le_max_of_le_right (le_min (by norm_num)
          (div_nonneg (by linarith [hx.2]) hε.le))
    linarith
  -- on `[1/2, 1]` the ramp is at most `0`, and equals `-1` on `[1/2 + ε, 1]`
  have h2 : ∫ x in (1 / 2 : ℝ)..1, ext (rampC ε) x ≤ -(1 / 2 - ε) := by
    have hcongr : (∫ x in (1 / 2 : ℝ)..1, ext (rampC ε) x) = ∫ x in (1 / 2 : ℝ)..1, ramp ε x :=
      integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        exact ext_rampC ε ⟨by linarith [hx.1], hx.2⟩
    rw [hcongr]
    have hsplit := integral_add_adjacent_intervals
      (hr.intervalIntegrable (μ := volume) (1 / 2) (1 / 2 + ε))
      (hr.intervalIntegrable (μ := volume) (1 / 2 + ε) 1)
    have hA : (∫ x in (1 / 2 + ε)..(1 : ℝ), ramp ε x) = -(1 / 2 - ε) := by
      rw [integral_congr (g := fun _ ↦ (-1 : ℝ)) fun x hx ↦ ?_]
      · simp; ring
      · rw [uIcc_of_le (by linarith)] at hx
        have : (1 / 2 - x) / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith [hx.1]
        change max (-1) (min 1 ((1 / 2 - x) / ε)) = -1
        rw [min_eq_right (this.trans (by norm_num)), max_eq_left this]
    have hB : ∫ x in (1 / 2 : ℝ)..1 / 2 + ε, ramp ε x ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun x ↦ -ramp ε x)
        (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + ε) fun x hx ↦ by
          have hq : (1 / 2 - x) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hε.le
          have : ramp ε x ≤ 0 := max_le (by norm_num) ((min_le_right _ _).trans hq)
          simp only [neg_nonneg]; exact this
      rw [intervalIntegral.integral_neg] at this
      linarith
    linarith
  simp only [L]
  linarith

/-- **A closed convex set in $C([0,1])$ without an element of minimal norm.** Let $A$ be the set
of real continuous functions $f$ on $[0,1]$ with $\int_0^{1/2}f-\int_{1/2}^1f=1$. In the Banach
space $C([0,1])$ with the supremum norm, $A$ is closed and convex, but there is no $f\in A$ with
$\|f\|=\inf_{g\in A}\|g\|$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.14, p. 195, https://bass.math.uconn.edu/; the hint on p. 451 uses rescaled
piecewise linear functions through $1/2$ for the infimum and a sign argument against
attainment. The Lean proof, with its positivity argument at $1/2$, is derived here. -/
theorem isClosed_convex_not_exists_norm_eq_iInf :
    let A : Set C(Icc (0 : ℝ) 1, ℝ) := {f | (∫ x in (0 : ℝ)..1 / 2, f (projIcc 0 1 zero_le_one x)) -
      ∫ x in (1 / 2 : ℝ)..1, f (projIcc 0 1 zero_le_one x) = 1}
    IsClosed A ∧ Convex ℝ A ∧ ¬ ∃ f ∈ A, ‖f‖ = ⨅ g : A, ‖(g : C(Icc (0 : ℝ) 1, ℝ))‖ := by
  intro A
  have hmem : ∀ f, f ∈ A ↔ L f = 1 := fun f ↦ Iff.rfl
  obtain ⟨Λ, hΛ⟩ := L_linear
  have hcont : Continuous L := by
    refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_L_sub_le g f).trans_lt (by rwa [← dist_eq_norm])
  have hAeq : A = L ⁻¹' {1} := Set.ext fun f ↦ hmem f
  refine ⟨?_, ?_, ?_⟩
  · rw [hAeq]; exact isClosed_singleton.preimage hcont
  · have hΛeq : A = Λ ⁻¹' {1} := Set.ext fun f ↦ by
      rw [hmem, Set.mem_preimage, Set.mem_singleton_iff, hΛ]
    rw [hΛeq]
    exact (convex_singleton 1).linear_preimage Λ
  · rintro ⟨f, hf, heq⟩
    have h1 := one_lt_norm ((hmem f).mp hf)
    -- the infimum is at most `1 / (1 - 2ε)` for every small `ε`
    have hinf : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (⨅ g : A, ‖(g : C(Icc (0 : ℝ) 1, ℝ))‖) ≤ 1 / (1 - 2 * ε) := by
      intro ε hε hε'
      have hL := L_rampC_ge hε hε'
      have hLpos : 0 < L (rampC ε) := by linarith
      set g := (L (rampC ε))⁻¹ • rampC ε with hg
      have hgA : g ∈ A := by
        rw [hmem, ← hΛ, hg, map_smul, hΛ, smul_eq_mul, inv_mul_cancel₀ hLpos.ne']
      have hgn : ‖g‖ ≤ 1 / (1 - 2 * ε) := by
        rw [hg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]
        have hr : ‖rampC ε‖ ≤ 1 :=
          (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
            simpa [rampC, Real.norm_eq_abs] using abs_ramp_le ε x
        calc (L (rampC ε))⁻¹ * ‖rampC ε‖ ≤ (L (rampC ε))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hLpos.le)
          _ ≤ 1 / (1 - 2 * ε) := by
              rw [mul_one, one_div]
              exact inv_anti₀ (by linarith) hL
      have hbdd : BddBelow (Set.range fun g : A ↦ ‖(g : C(Icc (0 : ℝ) 1, ℝ))‖) :=
        ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
      exact (ciInf_le hbdd ⟨g, hgA⟩).trans hgn
    -- choose `ε` with `1 / (1 - 2ε) < ‖f‖`
    have hfpos : 0 < ‖f‖ := by linarith
    set ε := min (1 / 4) ((‖f‖ - 1) / (4 * ‖f‖)) with hεdef
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε' : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h2 := hinf ε hε hε'
    rw [← heq] at h2
    have hε2 : ε ≤ (‖f‖ - 1) / (4 * ‖f‖) := min_le_right _ _
    have hden : 0 < 1 - 2 * ε := by linarith
    rw [le_div_iff₀ hden] at h2
    have h3 : ‖f‖ * ε ≤ (‖f‖ - 1) / 4 := by
      calc ‖f‖ * ε ≤ ‖f‖ * ((‖f‖ - 1) / (4 * ‖f‖)) := mul_le_mul_of_nonneg_left hε2 hfpos.le
        _ = (‖f‖ - 1) / 4 := by field_simp
    nlinarith

end NoMinimalNormPoint
