/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalCDFPointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Scores for links spanning a gap

The continuous placement model and descriptive scores of K. Sahlin et al., *BESST — Efficient
scaffolding of large fragmented assemblies* (2014), doi:10.1186/1471-2105-15-281, Methods,
Theorem 1 and Additional file 1 §§2.1–2.2. Lengths use the same physical units throughout.
The edge score is not a calibrated test or an assembly guarantee.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace Domains.Biology.ComputationalBiology.ScaffoldEdgeScore

/-- Read length, shorter contig length and longer contig length, in bases. -/
structure Lengths where
  read : ℕ
  short : ℕ
  long : ℕ
  read_pos : 0 < read
  fits : read ≤ short
  ordered : short ≤ long

/-- Continuous interpolation of the count of positions realizing the observation `x`. -/
def placement (L : Lengths) (x : ℝ) : ℝ :=
  min (max (x - 2 * L.read + 1) 0)
    (min ((L.short : ℝ) - L.read + 1) (max ((L.short : ℝ) + L.long - x + 1) 0))

private theorem placement_continuous (L : Lengths) : Continuous (placement L) := by
  unfold placement
  fun_prop

private theorem placement_nonneg (L : Lengths) (x : ℝ) : 0 ≤ placement L x := by
  have h : (L.read : ℝ) ≤ L.short := by exact_mod_cast L.fits
  exact le_min (le_max_right _ _) (le_min (by linarith) (le_max_right _ _))

/-- The four knots of the placement trapezoid: endpoints `a,e` and shoulders `b,c`. -/
def Lengths.a (L : Lengths) : ℝ := 2 * L.read - 1

/-- Start of the flat part of the placement weight. -/
def Lengths.b (L : Lengths) : ℝ := L.short + (L.read : ℝ)

/-- End of the flat part (equal to the first shoulder for equal lengths). -/
def Lengths.c (L : Lengths) : ℝ := L.long + (L.read : ℝ)

/-- Right-hand endpoint, one past the largest discrete observation. -/
def Lengths.e (L : Lengths) : ℝ := L.short + (L.long : ℝ) + 1

private theorem knots (L : Lengths) : L.a < L.b ∧ L.b ≤ L.c ∧ L.c < L.e ∧
    L.b - L.a = L.e - L.c := by
  have h : (L.read : ℝ) ≤ L.short := by exact_mod_cast L.fits
  have h' : (L.short : ℝ) ≤ L.long := by exact_mod_cast L.ordered
  dsimp [Lengths.a, Lengths.b, Lengths.c, Lengths.e]
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

private theorem placement_knots (L : Lengths) (x : ℝ) :
    placement L x = min (max (x - L.a) 0) (min (L.b - L.a) (max (L.e - x) 0)) := by
  simp only [placement, Lengths.a, Lengths.b, Lengths.e]
  ring_nf

private theorem placement_pos (L : Lengths) {x : ℝ} (hx : x ∈ Ioo L.a L.e) : 0 < placement L x := by
  rw [placement_knots]
  exact lt_min (lt_max_of_lt_left (sub_pos.mpr hx.1))
    (lt_min (sub_pos.mpr (knots L).1) (lt_max_of_lt_left (sub_pos.mpr hx.2)))

/-- The finite placement measure before conditioning on the library insert size. -/
def placementMeasure (L : Lengths) : Measure ℝ :=
  (volume.restrict (Ioc L.a L.e)).withDensity (fun x => ENNReal.ofReal (placement L x))

private theorem ae_bounds (L : Lengths) : ∀ᵐ x ∂placementMeasure L, x ∈ Ioc L.a L.e :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem prior_mass (L : Lengths) : placementMeasure L univ =
    ENNReal.ofReal (∫ x in L.a..L.e, placement L x) := by
  have h := knots L
  have hae : L.a ≤ L.e := le_trans h.1.le (le_trans h.2.1 h.2.2.1.le)
  rw [placementMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    intervalIntegral.integral_of_le hae, ofReal_integral_eq_lintegral_ofReal]
  · exact ((placement_continuous L).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact ae_of_all _ (placement_nonneg L)

instance (L : Lengths) : IsFiniteMeasure (placementMeasure L) :=
  ⟨by rw [prior_mass]; exact ENNReal.ofReal_lt_top⟩

instance (L : Lengths) : NeZero (placementMeasure L) := by
  constructor
  intro h
  have hk := knots L
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((placement_continuous L).intervalIntegrable L.a L.e) (fun _ hx => placement_pos L hx)
    (hk.1.trans_le (hk.2.1.trans hk.2.2.1.le))
  have hmass := prior_mass L
  rw [h] at hmass
  exact (ENNReal.ofReal_pos.mpr hp).ne' hmass.symm

private theorem integral_placementMeasure (L : Lengths) (h : ℝ → ℝ) :
    (∫ x, h x ∂placementMeasure L) = ∫ x in L.a..L.e, placement L x * h x := by
  have hk := knots L
  rw [intervalIntegral.integral_of_le (hk.1.le.trans (hk.2.1.trans hk.2.2.1.le))]
  change (∫ x, h x ∂(volume.restrict _).withDensity
    (fun x => ((placement L x).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (placement_continuous L).measurable.real_toNNReal]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (placement_nonneg L _)]

/-- The Gaussian kernel averaged against the physical placement count on its exact interval. -/
theorem mass_eq_interval (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    shiftedGaussianMass (placementMeasure L) μ v d =
      ∫ x in L.a..L.e, placement L x * gaussianPDFReal μ v (x + d) := by
  rw [shiftedGaussianMass, gaussianMixtureDensity, integral_placementMeasure]
  simp only [gaussianPDFReal_reflected_location]

/-- Every feasible pair of contigs has positive normalizing mass for every gap, for positive
library variance. This asserts positivity, not that every gap is well supported by data. -/
theorem mass_pos (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    0 < shiftedGaussianMass (placementMeasure L) μ v d :=
  gaussianMixtureDensity_pos _ _

private theorem rise (L : Lengths) {x : ℝ} (hx : x ∈ Icc L.a L.b) : placement L x = x - L.a := by
  obtain ⟨_, hbc, _, he⟩ := knots L
  obtain ⟨h₁,h₂⟩ := hx
  rw [placement_knots, max_eq_left (by linarith), min_eq_left]
  exact le_min (by linarith) ((by linarith : x - L.a ≤ L.e - x).trans (le_max_left _ _))

private theorem flat (L : Lengths) {x : ℝ} (hx : x ∈ Icc L.b L.c) : placement L x = L.b - L.a := by
  obtain ⟨hab, hbc, _, he⟩ := knots L
  obtain ⟨h₁,h₂⟩ := hx
  rw [placement_knots, min_eq_left ((by linarith : L.b - L.a ≤ L.e - x).trans (le_max_left _ _)),
    min_eq_right ((by linarith : L.b - L.a ≤ x - L.a).trans (le_max_left _ _))]

private theorem fall (L : Lengths) {x : ℝ} (hx : x ∈ Icc L.c L.e) : placement L x = L.e - x := by
  obtain ⟨_, hbc, _, he⟩ := knots L
  obtain ⟨h₁,h₂⟩ := hx
  rw [placement_knots, max_eq_left (by linarith : 0 ≤ L.e - x),
    min_eq_right (by linarith : L.e - x ≤ L.b - L.a),
    min_eq_right ((by linarith : L.e - x ≤ x - L.a).trans (le_max_left _ _))]

private theorem affine_ibp (a b slope t : ℝ) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') : (∫ x in a..b, (slope * x + t) * f' x) =
      (slope * b + t) * f b - (slope * a + t) * f a - slope * ∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => slope)
  · intro x _
    simpa using ((hasDerivAt_id' x).const_mul slope).add_const t
  · exact fun x _ => hf x
  · exact continuous_const.intervalIntegrable _ _
  · exact hc.intervalIntegrable _ _

/-- Integration by parts against the trapezoid. Its outer endpoint terms vanish; both internal
boundary terms cancel, including when the two shoulders coincide. -/
theorem placement_integral_derivative (L : Lengths) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    (∫ x in L.a..L.e, placement L x * f' x) = (∫ x in L.c..L.e, f x) - ∫ x in L.a..L.b, f x := by
  obtain ⟨hab, hbc, hce, height⟩ := knots L
  have hi : Continuous (fun x => placement L x * f' x) := (placement_continuous L).mul hc
  have piece (a b s t : ℝ) (hab : a ≤ b) (hw : ∀ x ∈ Icc a b, placement L x = s * x + t) :
      (∫ x in a..b, placement L x * f' x) =
        (s * b + t) * f b - (s * a + t) * f a - s * ∫ x in a..b, f x := by
    refine (intervalIntegral.integral_congr ?_).trans (affine_ibp a b s t hf hc)
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact congrArg (· * f' x) (hw x hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable L.a L.b)
    (hi.intervalIntegrable L.b L.e), ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable L.b L.c) (hi.intervalIntegrable L.c L.e),
    piece _ _ 1 (-L.a) hab.le (fun _ hx => by rw [rise L hx]; ring),
    piece _ _ 0 (L.b - L.a) hbc (fun _ hx => by rw [flat L hx]; ring),
    piece _ _ (-1) L.e hce.le (fun _ hx => by rw [fall L hx]; ring)]
  linear_combination (f L.c) * height

/-- The first gap derivative is the difference of Gaussian masses on the falling and rising
ramps of the placement trapezoid. -/
theorem hasDerivAt_mass (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    HasDerivAt (shiftedGaussianMass (placementMeasure L) μ v)
      ((∫ x in L.c..L.e, gaussianPDFReal μ v (x + d)) -
        ∫ x in L.a..L.b, gaussianPDFReal μ v (x + d)) d := by
  apply (hasDerivAt_shiftedGaussianMass (placementMeasure L) μ v d).congr_deriv
  rw [integral_placementMeasure]
  apply placement_integral_derivative
  · exact fun x => (hasDerivAt_gaussianPDFReal_argument μ v (x + d)).comp_add_const x d
  · have hc : Continuous (gaussianPDFReal μ v) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hasDerivAt_gaussianPDFReal_argument μ v y).continuousAt
    fun_prop

private theorem shifted_interval_derivative {f : ℝ → ℝ} (hf : Continuous f) (a b d : ℝ) :
    HasDerivAt (fun k => ∫ x in a..b, f (x + k)) (f (b + d) - f (a + d)) d := by
  let F := fun t => ∫ x in (0 : ℝ)..t, f x
  have hF (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  convert ((hF (b + d)).comp_const_add b d).sub ((hF (a + d)).comp_const_add a d) using 1
  ext k
  rw [intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable 0 _) (hf.intervalIntegrable 0 _)]
  rfl

/-- The signed sum of the four **physical** Gaussian densities. Using standard normal densities
at standardized endpoints without dividing by the standard deviation would scale this by `σ`. -/
def boundaryDensity (L : Lengths) (μ : ℝ) (v : ℝ≥0) (d : ℝ) : ℝ :=
  gaussianPDFReal μ v (L.a + d) + gaussianPDFReal μ v (L.e + d) -
    gaussianPDFReal μ v (L.b + d) - gaussianPDFReal μ v (L.c + d)

/-- The second gap derivative of the normalizing integral equals the four boundary densities. -/
theorem hasDerivAt_deriv_mass (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    HasDerivAt (deriv (shiftedGaussianMass (placementMeasure L) μ v))
      (boundaryDensity L μ v d) d := by
  have hc : Continuous (gaussianPDFReal μ v) := continuous_iff_continuousAt.mpr
    fun y => (hasDerivAt_gaussianPDFReal_argument μ v y).continuousAt
  rw [show deriv (shiftedGaussianMass (placementMeasure L) μ v) = _ from
    funext fun k => (hasDerivAt_mass L μ v k).deriv]
  exact ((shifted_interval_derivative hc L.c L.e d).sub
    (shifted_interval_derivative hc L.a L.b d)).congr_deriv (by unfold boundaryDensity; ring)

/-- Integrating the second spatial derivative of the physical Gaussian gives precisely the
four boundary terms, not the sum of four unscaled standard-normal ordinates. -/
theorem integral_pdf_second_eq_boundary (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    (∫ x in L.a..L.e, placement L x * deriv (deriv (gaussianPDFReal μ v)) (x + d)) =
      boundaryDensity L μ v d := by
  let f := gaussianPDFReal μ v
  have hf (y : ℝ) : HasDerivAt f (deriv f y) y :=
    (hasDerivAt_gaussianPDFReal_argument μ v y).differentiableAt.hasDerivAt
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have h₁ : deriv f = fun y => (μ - y) / v * f y :=
    funext fun y => (hasDerivAt_gaussianPDFReal_argument μ v y).deriv
  have h₂ (y : ℝ) : HasDerivAt (deriv f)
      ((-1 / v) * f y + (μ - y) / v * deriv f y) y := by
    have hm : HasDerivAt (fun z : ℝ => (μ - z) / v * f z)
        ((-1 / v) * f y + (μ - y) / v * deriv f y) y := by
      convert ((((hasDerivAt_id' y).const_sub μ).div_const (v : ℝ)).mul (hf y)) using 1
    exact h₁.symm ▸ hm
  have hc₁ : Continuous (deriv f) := by rw [h₁]; fun_prop
  have hc₂ : Continuous (deriv (deriv f)) := by
    rw [show deriv (deriv f) = _ from funext fun y => (h₂ y).deriv]
    fun_prop
  have ft (a b : ℝ) : (∫ x in a..b, deriv f (x + d)) = f (b + d) - f (a + d) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hf (x + d)).comp_add_const x d)
      ((hc₁.comp (continuous_id.add_const d)).intervalIntegrable _ _)
  rw [placement_integral_derivative L (f := fun x => deriv f (x + d))
    (fun x => (h₂ (x + d)).differentiableAt.hasDerivAt.comp_add_const x d)
    (hc₂.comp (continuous_id.add_const d)), ft, ft]
  unfold boundaryDensity
  dsimp [f]
  ring

/-- The variance of the placement-weighted observation law, not the unconditioned insert-size
variance. For `g(d) = ∫ p(x) f(x+d) dx`, the formula is `v + v²(q/g − (g'/g)²)`.
The expression is nonnegative because it equals a variance. -/
theorem observation_variance (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    let g := shiftedGaussianMass (placementMeasure L) μ v
    Var[id; weightedGaussianObservation (placementMeasure L) μ v d] =
      v + (v : ℝ) ^ 2 * (boundaryDensity L μ v d / g d - (deriv g d / g d) ^ 2) := by
  intro g
  have h₁ (k : ℝ) : HasDerivAt g (deriv g k) k :=
    (hasDerivAt_mass L μ v k).differentiableAt.hasDerivAt
  have hpos (k : ℝ) : 0 < g k := mass_pos L μ v k
  have hlog : deriv (fun k => log (g k)) = fun k => deriv g k / g k :=
    funext fun k => ((h₁ k).log (hpos k).ne').deriv
  have h₂ : HasDerivAt (fun k => deriv g k / g k)
      ((boundaryDensity L μ v d * g d - deriv g d * deriv g d) / g d ^ 2) d :=
    (hasDerivAt_deriv_mass L μ v d).div (h₁ d) (hpos d).ne'
  rw [variance_weightedGaussianObservation _
    ((ae_bounds L).mono fun _ hx => Ioc_subset_Icc_self hx)]
  change ↑v * (1 + ↑v * deriv (deriv fun k => log (g k)) d) = _
  rw [hlog, h₂.deriv]
  field_simp [(hpos d).ne']

/-- Conditional observation spread (not the spread of an unweighted library). -/
def observationSpread (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : ℝ :=
  √(Var[id; weightedGaussianObservation (placementMeasure L) μ v d])

/-- The corrected Theorem 1: the radicand is nonnegative and its square root is the standard
 deviation under the observation law. The Gaussian library variance is `v = σ² > 0`. -/
theorem observationSpread_formula (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    let g := shiftedGaussianMass (placementMeasure L) μ v
    let V := v + (v : ℝ) ^ 2 * (boundaryDensity L μ v d / g d - (deriv g d / g d) ^ 2)
    0 ≤ V ∧ observationSpread L μ v d = √V := by
  dsimp only
  rw [← observation_variance]
  exact ⟨variance_nonneg _ _, rfl⟩

/-- Ratio similarity of two positive spreads; if either spread is zero or invalid, explicitly
reject the comparison with score zero. -/
def variation (model observed : ℝ) : ℝ :=
  if 0 < model ∧ 0 < observed then min (model / observed) (observed / model) else 0

/-- The ratio score lies in the unit interval, including its explicit degenerate convention. -/
theorem variation_mem (model observed : ℝ) : variation model observed ∈ Icc (0 : ℝ) 1 := by
  unfold variation
  split_ifs with h
  · refine ⟨le_min (div_nonneg h.1.le h.2.le) (div_nonneg h.2.le h.1.le), ?_⟩
    rcases le_total model observed with hl | hr
    · exact (min_le_left _ _).trans ((div_le_one h.2).mpr hl)
    · exact (min_le_right _ _).trans ((div_le_one h.1).mpr hr)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Descriptive dispersity of two already transformed nonempty paired samples: one minus the
supremum distance between their empirical CDFs. No independence assumption is involved. -/
def dispersity {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  1 - ⨆ t : ℝ, |empCDF x t - empCDF y t|

private theorem cdf_bounds {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    empCDF x t ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold empCDF
  refine ⟨by positivity, (div_le_one hn).mpr ?_⟩
  exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => x i ≤ t)).trans_eq (by simp)

private theorem cdf_gap_bound {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (t : ℝ) :
    |empCDF x t - empCDF y t| ≤ 1 := by
  obtain ⟨hx, hx'⟩ := cdf_bounds x t
  obtain ⟨hy, hy'⟩ := cdf_bounds y t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every nonempty pair of samples has dispersity in `[0,1]`, whether or not the samples
are independent. The supremum is bounded by one and dominates each observed CDF gap. -/
theorem dispersity_mem {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : dispersity x y ∈ Icc (0 : ℝ) 1 := by
  have hu := ciSup_le (cdf_gap_bound x y)
  have hl := le_ciSup (f := fun t : ℝ => |empCDF x t - empCDF y t|)
    (show BddAbove _ from ⟨1, by rintro _ ⟨t, rfl⟩; exact cdf_gap_bound x y t⟩) 0
  exact ⟨sub_nonneg.mpr hu, sub_le_self _ ((abs_nonneg _).trans hl)⟩

/-- Total edge score: both components must strictly exceed one half. -/
def edgeScore (s t : ℝ) : ℝ := if 1 / 2 < s ∧ 1 / 2 < t then s + t else 0

/-- For components in the unit interval, acceptance (a nonzero score) is equivalent to both
strict tests. An accepted sum lies in `(1,2]`, and a rejected edge scores zero. -/
theorem edgeScore_spec {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (edgeScore s t ≠ 0 ↔ 1 / 2 < s ∧ 1 / 2 < t) ∧
      (edgeScore s t = 0 ∨ edgeScore s t ∈ Ioc (1 : ℝ) 2) := by
  unfold edgeScore
  split_ifs with h
  · have hsum : 1 < s + t := by linarith [h.1, h.2]
    exact ⟨iff_of_true (by linarith) h, Or.inr ⟨hsum, by linarith [hs.2, ht.2]⟩⟩
  · exact ⟨iff_of_false (fun hn => hn rfl) h, Or.inl rfl⟩

/-- Score raw paired positions using the two printed BESST coordinate transforms: reflect the
first coordinate around the end of the first contig and subtract its raw sample mean; subtract
the second sample's mean from the second coordinate. No pairs yield zero by convention. -/
def linkScore (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d observed : ℝ) (firstIsShort : Bool)
    {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  if hn : n = 0 then 0 else
    haveI : NeZero n := ⟨hn⟩
    let firstLength : ℝ := if firstIsShort then L.short else L.long
    edgeScore (variation (observationSpread L μ v d) observed)
      (dispersity (fun i => (firstLength - x i) - (∑ j, x j) / n)
        (fun i => y i - (∑ j, y j) / n))

/-- The model score is either zero or strictly above one and at most two. -/
theorem linkScore_range (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d observed : ℝ)
    (firstIsShort : Bool) {n : ℕ} (x y : Fin n → ℝ) :
    linkScore L μ v d observed firstIsShort x y ∈ ({0} : Set ℝ) ∪ Ioc 1 2 := by
  by_cases hn : n = 0
  · simp [linkScore, hn]
  · rw [linkScore, dite_eq_right hn]
    have : NeZero n := ⟨hn⟩
    exact (edgeScore_spec (variation_mem _ _) (dispersity_mem _ _)).2

end Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
