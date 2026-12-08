/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteTriangularLaw
public import MathlibExt.GameTheory.MechanismDesign.JQContinuumGrid
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Virtual values of triangular laws and of the finite grids of Cont(γ)

Write `v = θ.v`, `r = θ.r` and `q = r / (v + r)` for a triangular law `triLaw θ`: `q` is the mass of
its atom at `v`. Its raw revenue curve is `min (v u) (r (1 - u))` on `[0, 1]`, with slope `v` on
`(0, q)` and `-r` on `(q, 1)`.

* `triangularVirtualValue θ` is the value-side rule `x ↦ v` for `x ≥ v` and `x ↦ -r` for `x < v`.
  On `0 < x < v` it is the Myerson virtual value `x - (1 - F x) / f x` of the CDF
  `F x = x / (x + r)`; the law puts no mass outside `[0, v]`.
* `triangularVirtualLaw θ`, the pushforward of `triLaw θ` under that rule, puts mass `1 - q` at
  `-r` and `q` at `v` (`triangularVirtualLaw_real_eq`).
* `triangularVirtualLaw_eq_virtualLaw`: it is `RevenueCurveLaw.virtualLaw` of the raw revenue
  curve of `triLaw θ`, the law of the right slope of that curve at a uniform quantile. So the
  `RevenueCurveLaw` results apply to it; `integral_triangularVirtualLaw_real_Ici` gives
  `∫_{(0, ∞)} Pr[Φ ≥ x] dx = v q`.
* `hasDerivAt_revenueCurve_triLaw_of_lt` and `hasDerivAt_revenueCurve_triLaw_of_gt`: two-sided
  derivatives on the two open branches; the knot `u = q` is not covered.
* `contGridVirtualCDF_eq_joint`: for `γ ≥ 1` and `x ≥ 0`, the product `contGridVirtualCDF γ n x`
  of `1 - q_k` over the grid indices with `x < v_k` is the probability, under the product measure
  of the grid buyers' virtual-value laws, of the closed box where every virtual value is at most
  `x`. Each law is a marginal; the independence is that of the product measure `Measure.pi`.

The box is closed, `Iic x`: at a grid price `x = v_k`, buyer `k`'s factor is
`1 = Pr[Φ_k ≤ v_k]`, while `Pr[Φ_k < v_k] = 1 - q_k` (`triangularVirtualLaw_real_Iio`). The sources
use different CDF conventions for the same law. Alaei et al. write the triangular CDF as `1` from
`v` on, so it is right-continuous; Jin, Lu, Qi, Tang and Xiao take `F(p) = Pr[x < p]` (footnote 5),
so their triangular CDF (§2.5) equals `1 - q` at `v`. The grid identity does not extend to all
negative thresholds: below `-r_k` for any grid buyer, the box has probability zero, while every
factor in the finite product is positive. The finite grid uses `k ≤ contGridLast n` and the
source resolution `N = n + 1`; the parameter formula is also defined at indices not in that grid.

## Sources

Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous pricing",
STOC 2019, arXiv:1811.00763v1: §2.1, footnote 5 (the CDF convention), §2.2 (the virtual value
`p - (1 - F(p)) / f(p)`), §2.3 (the virtual value at the price `r(q)/q` is the right derivative of
the revenue curve), §2.5 (the triangular CDF), Definition 1 in §3.2 (the grid, with
`q_k = (e^{d_k} - 1) / (v_k + e^{d_k} - 1)`), and Appendix D, Eq. (28), whose integrand is
`1 - ∏_{i : v_i > x} (1 - q_i)`.
S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs. anonymous
pricing", *Games and Economic Behavior* 118 (2019), 494–510; arXiv:1507.02615v1, §2, Eq. (4), for
the triangular laws.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open RevenueCurveLaw (rightSlope virtualLaw)

/-! ### One triangular buyer -/

/-- The virtual-value rule of a triangular law with top value `θ.v` and scale `θ.r`: `θ.v` at
`x ≥ θ.v`, and `-θ.r` for `x < θ.v`. The point `θ.v` is an atom; `x > θ.v` has zero probability.
On the continuous interior `0 < x < θ.v`, the density formula `x - (1 - F x) / f x` gives `-θ.r`
for `F x = x / (x + θ.r)`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §§2.2 and 2.5. -/
noncomputable def triangularVirtualValue (θ : TriParam) (x : ℝ) : ℝ :=
  if θ.v ≤ x then θ.v else -θ.r

private lemma measurable_triangularVirtualValue (θ : TriParam) :
    Measurable (triangularVirtualValue θ) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- On `[0, 1]`, including `0`, the raw revenue curve of `triLaw θ` is
`u ↦ min (θ.v u) (θ.r (1 - u))`. -/
private lemma revenueCurve_triLaw_eqOn (θ : TriParam) :
    EqOn (revenueCurve (triLaw θ)) (fun u => min (θ.v * u) (θ.r * (1 - u))) (Icc 0 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with h | h
  · subst h
    simp only [revenueCurve, zero_mul, mul_zero, sub_zero, mul_one]
    exact (min_eq_left θ.r_pos.le).symm
  · exact revenueCurve_triLaw θ h hu.2

/-- The raw revenue curve of `triLaw θ` is concave on the closed interval `[0, 1]`, since
it agrees there with the minimum of two affine functions. -/
theorem concaveOn_revenueCurve_triLaw (θ : TriParam) :
    ConcaveOn ℝ (Icc 0 1) (revenueCurve (triLaw θ)) := by
  have h1 : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun s : ℝ => θ.v * s := by
    simpa [smul_eq_mul] using (concaveOn_id (convex_Icc (0 : ℝ) 1)).smul θ.v_pos.le
  have h2 : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun s : ℝ => θ.r * (1 - s) := by
    have h := (concaveOn_const θ.r (convex_Icc (0 : ℝ) 1)).sub
      ((convexOn_id (convex_Icc (0 : ℝ) 1)).smul θ.r_pos.le)
    have he : (fun s : ℝ => θ.r * (1 - s)) = (fun _ : ℝ => θ.r) - fun s : ℝ => θ.r • id s := by
      funext s; simp [smul_eq_mul]; ring
    rw [he]; exact h
  exact (h1.inf h2).congr fun u hu => (revenueCurve_triLaw_eqOn θ hu).symm

/-- The raw revenue curve of `triLaw θ` is continuous on `[0, 1]`. -/
theorem continuousOn_revenueCurve_triLaw (θ : TriParam) :
    ContinuousOn (revenueCurve (triLaw θ)) (Icc 0 1) :=
  ((continuous_const.mul continuous_id).min
    (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.congr
    (revenueCurve_triLaw_eqOn θ)

/-- Let `q = θ.r / (θ.v + θ.r)`, the mass of the atom of `triLaw θ` at `θ.v`. For `0 < u < q`,
the raw revenue curve of `triLaw θ` has the (two-sided) derivative `θ.v` at `u`. -/
theorem hasDerivAt_revenueCurve_triLaw_of_lt (θ : TriParam) {u : ℝ} (hu0 : 0 < u)
    (huq : u < θ.r / (θ.v + θ.r)) : HasDerivAt (revenueCurve (triLaw θ)) θ.v u := by
  have he : revenueCurve (triLaw θ) =ᶠ[𝓝 u] fun t : ℝ => θ.v * t := by
    filter_upwards [gt_mem_nhds huq, lt_mem_nhds hu0] with t ht ht0
    exact revenueCurve_triLaw_of_le θ ht0 ht.le
  exact (((hasDerivAt_id u).const_mul θ.v).congr_deriv (by simp)).congr_of_eventuallyEq he

/-- Let `q = θ.r / (θ.v + θ.r)`, the mass of the atom of `triLaw θ` at `θ.v`. For `q < u < 1`,
the raw revenue curve of `triLaw θ` has the (two-sided) derivative `-θ.r` at `u`. -/
theorem hasDerivAt_revenueCurve_triLaw_of_gt (θ : TriParam) {u : ℝ}
    (huq : θ.r / (θ.v + θ.r) < u) (hu1 : u < 1) :
    HasDerivAt (revenueCurve (triLaw θ)) (-θ.r) u := by
  have he : revenueCurve (triLaw θ) =ᶠ[𝓝 u] fun t : ℝ => θ.r * (1 - t) := by
    filter_upwards [lt_mem_nhds huq, gt_mem_nhds hu1] with t ht ht1
    exact revenueCurve_triLaw_of_ge θ ht.le ht1.le
  exact ((((hasDerivAt_id u).const_sub 1).const_mul θ.r).congr_deriv
    (by simp)).congr_of_eventuallyEq he

/-- Let `q = θ.r / (θ.v + θ.r)`. For `0 < u < 1` with `u ≠ q`, the value-side rule
`triangularVirtualValue θ` at the price `quantilePrice (triLaw θ) u` of quantile `u` is the right
slope of the raw revenue curve of `triLaw θ` at `u`: `θ.v` if `u < q` and `-θ.r` if `u > q`. -/
theorem triangularVirtualValue_quantilePrice (θ : TriParam) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) (hk : u ≠ θ.r / (θ.v + θ.r)) :
    triangularVirtualValue θ (quantilePrice (triLaw θ) u) =
      rightSlope (revenueCurve (triLaw θ)) u := by
  rcases lt_or_gt_of_ne hk with h | h
  · rw [quantilePrice_triLaw_of_le θ hu0 h.le, rightSlope_revenueCurve_triLaw_lt θ hu0 h,
      triangularVirtualValue, ite_eq_left le_rfl]
  · have hlt : θ.r * (1 - u) / u < θ.v := by
      apply (div_lt_iff₀ hu0).2
      linarith [(div_lt_iff₀ (add_pos θ.v_pos θ.r_pos)).mp h]
    rw [quantilePrice, setOf_le_acceptProb_triLaw θ hu0 hu1.le, csSup_Iic,
      ite_eq_right h.not_ge, rightSlope_revenueCurve_triLaw_gt θ h hu1, triangularVirtualValue,
      ite_eq_right hlt.not_ge]

/-- The virtual-value law of `triLaw θ`: its pushforward under the value-side rule
`triangularVirtualValue θ`. It equals `RevenueCurveLaw.virtualLaw (revenueCurve (triLaw θ))`
(`triangularVirtualLaw_eq_virtualLaw`). -/
noncomputable def triangularVirtualLaw (θ : TriParam) : Measure ℝ :=
  (triLaw θ).map (triangularVirtualValue θ)

instance triangularVirtualLaw_isProbabilityMeasure (θ : TriParam) :
    IsProbabilityMeasure (triangularVirtualLaw θ) := by
  constructor
  rw [triangularVirtualLaw,
    Measure.map_apply (measurable_triangularVirtualValue θ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

open scoped Classical in
/-- **The two atoms.** With `q = θ.r / (θ.v + θ.r)`, the law `triangularVirtualLaw θ` gives a
measurable set `s` the probability `(1 - q) [-θ.r ∈ s] + q [θ.v ∈ s]`: mass `1 - q` at `-θ.r` and
`q` at `θ.v`. -/
theorem triangularVirtualLaw_real_eq (θ : TriParam) {s : Set ℝ} (hs : MeasurableSet s) :
    (triangularVirtualLaw θ).real s =
      (if -θ.r ∈ s then 1 - θ.r / (θ.v + θ.r) else 0) +
        (if θ.v ∈ s then θ.r / (θ.v + θ.r) else 0) := by
  have hT := IsFiniteTriangularLawWith.tri θ
  rw [triangularVirtualLaw, map_measureReal_apply (measurable_triangularVirtualValue θ) hs]
  by_cases ha : -θ.r ∈ s <;> by_cases hb : θ.v ∈ s
  · have he : triangularVirtualValue θ ⁻¹' s = Set.univ := by
      ext u
      by_cases hu : θ.v ≤ u <;> simp [triangularVirtualValue, hu, ha, hb]
    rw [he, probReal_univ, ite_eq_left ha, ite_eq_left hb, sub_add_cancel]
  · have he : triangularVirtualValue θ ⁻¹' s = Iio θ.v := by
      ext u
      by_cases hu : θ.v ≤ u
      · simp [triangularVirtualValue, hu, hb, hu.not_gt]
      · simp [triangularVirtualValue, hu, ha, lt_of_not_ge hu]
    rw [he, hT.real_Iio_top, ite_eq_left ha, ite_eq_right hb, add_zero]
  · have he : triangularVirtualValue θ ⁻¹' s = Ici θ.v := by
      ext u
      by_cases hu : θ.v ≤ u <;> simp [triangularVirtualValue, hu, ha, hb]
    rw [he, hT.real_Ici_top, ite_eq_right ha, ite_eq_left hb, zero_add]
  · have he : triangularVirtualValue θ ⁻¹' s = ∅ := by
      ext u
      by_cases hu : θ.v ≤ u <;> simp [triangularVirtualValue, hu, ha, hb]
    rw [he, measureReal_empty, ite_eq_right ha, ite_eq_right hb, add_zero]

/-- With `q = θ.r / (θ.v + θ.r)`, `triangularVirtualLaw θ` puts mass `q` at `θ.v`. -/
theorem triangularVirtualLaw_real_singleton_top (θ : TriParam) :
    (triangularVirtualLaw θ).real {θ.v} = θ.r / (θ.v + θ.r) := by
  have hne : -θ.r ≠ θ.v := by linarith [θ.v_pos, θ.r_pos]
  rw [triangularVirtualLaw_real_eq θ (measurableSet_singleton _), mem_singleton_iff,
    ite_eq_right hne, mem_singleton_iff, ite_eq_left rfl, zero_add]

/-- With `q = θ.r / (θ.v + θ.r)`, `triangularVirtualLaw θ` puts mass `1 - q` at `-θ.r`. -/
theorem triangularVirtualLaw_real_singleton_neg (θ : TriParam) :
    (triangularVirtualLaw θ).real {-θ.r} = 1 - θ.r / (θ.v + θ.r) := by
  have hne : θ.v ≠ -θ.r := by linarith [θ.v_pos, θ.r_pos]
  rw [triangularVirtualLaw_real_eq θ (measurableSet_singleton _), mem_singleton_iff,
    ite_eq_left rfl, mem_singleton_iff, ite_eq_right hne, add_zero]

/-- The (right-continuous) CDF of `triangularVirtualLaw θ`, with `q = θ.r / (θ.v + θ.r)`: at a
real `x` it is `0` if `x < -θ.r`, `1 - q` if `-θ.r ≤ x < θ.v`, and `1` if `x ≥ θ.v`. -/
theorem triangularVirtualLaw_real_Iic (θ : TriParam) (x : ℝ) :
    (triangularVirtualLaw θ).real (Iic x) =
      if x < -θ.r then 0 else if x < θ.v then 1 - θ.r / (θ.v + θ.r) else 1 := by
  have hv := θ.v_pos
  have hr := θ.r_pos
  rw [triangularVirtualLaw_real_eq θ measurableSet_Iic]
  simp only [Set.mem_Iic]
  split_ifs <;> first | (exfalso; linarith) | ring1

/-- The left-continuous CDF `Pr[Φ < x]` of `triangularVirtualLaw θ`, with
`q = θ.r / (θ.v + θ.r)`: `0` if `x ≤ -θ.r`, `1 - q` if `-θ.r < x ≤ θ.v`, and `1` if `x > θ.v`. At
the atom `x = θ.v` it is `1 - q`, while the CDF of `triangularVirtualLaw_real_Iic` is `1`. -/
theorem triangularVirtualLaw_real_Iio (θ : TriParam) (x : ℝ) :
    (triangularVirtualLaw θ).real (Iio x) =
      if x ≤ -θ.r then 0 else if x ≤ θ.v then 1 - θ.r / (θ.v + θ.r) else 1 := by
  have hv := θ.v_pos
  have hr := θ.r_pos
  rw [triangularVirtualLaw_real_eq θ measurableSet_Iio]
  simp only [Set.mem_Iio]
  split_ifs <;> first | (exfalso; linarith) | ring1

/-- **The value-side and revenue-curve virtual laws agree.** The pushforward of `triLaw θ` under
the value-side rule `triangularVirtualValue θ` is `RevenueCurveLaw.virtualLaw` of the raw revenue
curve of `triLaw θ`, the law of its right slope at a uniform quantile on `(0, 1]`. The proof
pushes the uniform law forward to `triLaw θ` by `quantilePrice`
(`map_quantilePrice_restrict_Ioc`); off the knot and `1`, the rule at the quantile price is the
right slope (`triangularVirtualValue_quantilePrice`).

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §§2.3 and 2.5, for the quantile-slope
description and the triangular laws. The equality here identifies the two pushforward measures. -/
theorem triangularVirtualLaw_eq_virtualLaw (θ : TriParam) :
    triangularVirtualLaw θ = virtualLaw (revenueCurve (triLaw θ)) := by
  have h0 := triLaw_Iio_zero θ
  have hne : ∀ c : ℝ, ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), u ≠ c := fun c =>
    ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)).mono
      fun _ h => h)
  rw [triangularVirtualLaw, virtualLaw, RevenueCurveLaw.quantileLaw]
  conv_lhs => rw [← map_quantilePrice_restrict_Ioc h0]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_triangularVirtualValue θ).aemeasurable
    (aemeasurable_quantilePrice h0)]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne 1, hne (θ.r / (θ.v + θ.r))]
    with u hu h1 hk
  exact triangularVirtualValue_quantilePrice θ hu.1 (lt_of_le_of_ne hu.2 h1) hk

/-- With `q = θ.r / (θ.v + θ.r)` and `Φ ∼ triangularVirtualLaw θ`,
`∫_{(0, ∞)} Pr[Φ ≥ x] dx = θ.v q`, the revenue of the price `θ.v`. This is
`RevenueCurveLaw.add_integral_virtualLaw_real_Ici_eq` through
`triangularVirtualLaw_eq_virtualLaw`, with the revenue curve maximized at `q` and `0` at `0`. -/
theorem integral_triangularVirtualLaw_real_Ici (θ : TriParam) :
    ∫ x in Ioi 0, (triangularVirtualLaw θ).real (Ici x) = θ.v * (θ.r / (θ.v + θ.r)) := by
  have hv := θ.v_pos
  have hr := θ.r_pos
  have hden := add_pos hv hr
  have hq0 : 0 < θ.r / (θ.v + θ.r) := div_pos hr hden
  have hq1 : θ.r / (θ.v + θ.r) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hmax : ∀ x ∈ Icc (0 : ℝ) 1,
      revenueCurve (triLaw θ) x ≤ revenueCurve (triLaw θ) (θ.r / (θ.v + θ.r)) := by
    intro x hx
    rw [revenueCurve_triLaw_eqOn θ hx, revenueCurve_triLaw_of_le θ hq0 le_rfl]
    rcases le_total x (θ.r / (θ.v + θ.r)) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h hv.le)
    · refine (min_le_right _ _).trans ?_
      have hq : θ.v * (θ.r / (θ.v + θ.r)) = θ.r * (1 - θ.r / (θ.v + θ.r)) := by
        field_simp; ring
      rw [hq]
      exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have h := RevenueCurveLaw.add_integral_virtualLaw_real_Ici_eq (concaveOn_revenueCurve_triLaw θ)
    (continuousOn_revenueCurve_triLaw θ) ⟨hq0.le, hq1⟩ hmax
  rw [← triangularVirtualLaw_eq_virtualLaw, revenueCurve, zero_mul, zero_add,
    revenueCurve_triLaw_of_le θ hq0 le_rfl] at h
  exact h

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

open SingleItemPricing

/-! ### The grid buyers -/

/-- For `γ ≥ 1` and any natural `k`, this triangular parameter has top `contGridPrice γ n k`
and scale `exp (contGridIncrement γ n k) - 1`. Only `k ≤ contGridLast n` indexes a buyer in the
finite grid. On that range its atom mass is the source's quantile `q_k` (`contGridTriParam_atom`).

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Definition 1, using `N = n + 1`
and indexing the grid prices in increasing order. -/
noncomputable def contGridTriParam {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) : TriParam :=
  ⟨contGridPrice γ n k, Real.exp (contGridIncrement γ n k) - 1,
    zero_lt_one.trans (contGridPrice_gt hγ n k),
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (contGridIncrement_pos hγ n k))⟩

/-- For `γ ≥ 1` and every natural `k`, the atom mass `r / (v + r)` of `contGridTriParam hγ n k`
is `triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k)`. For
`k ≤ contGridLast n`, this is the quantile of the corresponding finite-grid buyer.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Definition 1. -/
theorem contGridTriParam_atom {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) :
    (contGridTriParam hγ n k).r / ((contGridTriParam hγ n k).v + (contGridTriParam hγ n k).r) =
      triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k) :=
  rfl

/-- For `γ ≥ 1`, the family of virtual-value laws of the grid buyers `i ≤ contGridLast n`:
buyer `i` has `triangularVirtualLaw (contGridTriParam hγ n i)`. These are marginals only; the
joint law used in `contGridVirtualCDF_eq_joint` is their product `Measure.pi`. -/
noncomputable def contGridVirtualLaw {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ)
    (i : Fin (contGridLast n + 1)) : Measure ℝ :=
  triangularVirtualLaw (contGridTriParam hγ n i)

instance contGridVirtualLaw_isProbabilityMeasure {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ)
    (i : Fin (contGridLast n + 1)) : IsProbabilityMeasure (contGridVirtualLaw hγ n i) :=
  triangularVirtualLaw_isProbabilityMeasure _

/-- For `γ ≥ 1` and `x ≥ 0`, `contGridVirtualCDF γ n x` is the probability, under the product
`Measure.pi (contGridVirtualLaw hγ n)` of the grid buyers' virtual-value laws, of the closed box
where every virtual value is at most `x`. It need not hold at negative thresholds: below the low
atom of any buyer the box has probability zero, while the product is positive.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix D, Eq. (28). The restriction
`v_i > x` in its product omits a buyer at `x = v_i`, as in the closed box here. -/
theorem contGridVirtualCDF_eq_joint {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 0 ≤ x) (n : ℕ) :
    contGridVirtualCDF γ n x = (Measure.pi (contGridVirtualLaw hγ n)).real
      (Set.univ.pi (fun _ => Set.Iic x)) := by
  let f (k : ℕ) := (triangularVirtualLaw (contGridTriParam hγ n k)).real (Set.Iic x)
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  change contGridVirtualCDF γ n x = ∏ i : Fin (contGridLast n + 1), f i
  rw [Fin.prod_univ_eq_prod_range f (contGridLast n + 1)]
  unfold contGridVirtualCDF contGridActive
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hr := (contGridTriParam hγ n k).r_pos
  change _ = (triangularVirtualLaw (contGridTriParam hγ n k)).real (Set.Iic x)
  have hneg : ¬x < -(contGridTriParam hγ n k).r := not_lt.2 (by linarith)
  simp only [triangularVirtualLaw_real_Iic, hneg, ite_false, contGridTriParam_atom]
  rfl

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
