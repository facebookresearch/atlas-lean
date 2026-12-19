/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Pritsker's areal Mahler measure -/

public noncomputable section
namespace Polynomial
open Real Set MeasureTheory Metric Filter
open scoped ENNReal

/-- **The areal Mahler measure.** For a nonzero complex polynomial this is the exponential of
the mean of $\log|p|$ with respect to Lebesgue area on the open unit disk.
For the zero polynomial, set $A(0)=0$ by convention.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, [DOI](https://doi.org/10.1215/ijm/1248355339), read in
[arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1), §1, p. 2, definition of the areal
$A^0$ Bergman norm by normalized area. -/
@[expose] def arealMahlerMeasure (p : ℂ[X]) : ℝ := if p = 0 then 0 else
  exp (π⁻¹ * ∫ z in ball (0 : ℂ) 1, log ‖p.eval z‖)

namespace ArealMahler
private abbrev D := ball (0 : ℂ) 1
private abbrev J (f : ℂ → ℝ) := π⁻¹ * ∫ z in D, f z

private lemma log_integrable (a : ℂ) : IntegrableOn (fun z : ℂ ↦ log ‖z - a‖) D := by
  let R := 1 + ‖a‖
  have radial : IntegrableOn (fun z : ℂ ↦ log ‖z‖) (ball 0 R) := by
    rw [integrableOn_fun_norm_addHaar (volume : Measure ℂ)]
    have h : IntegrableOn (fun x : ℝ ↦ x * log x) (Icc 0 R) :=
      continuous_mul_log.continuousOn.integrableOn_compact isCompact_Icc
    simpa [smul_eq_mul] using h.mono_set (Ioo_subset_Icc_self : Ioo 0 R ⊆ Icc 0 R)
  have h := ((measurePreserving_add_right (volume : Measure ℂ) (-a)).integrableOn_comp_preimage
    (Homeomorph.addRight (-a)).measurableEmbedding (f := fun z ↦ log ‖z‖)
    (s := ball 0 R)).mpr radial
  have hh : IntegrableOn (fun z : ℂ ↦ log ‖z - a‖) ((· + -a) ⁻¹' ball 0 R) volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using h
  apply hh.mono_set
  intro z hz; change z + -a ∈ ball 0 R; rw [mem_ball_zero_iff]
  exact (norm_add_le _ _).trans_lt (by
    simpa [R] using add_lt_add_right (mem_ball_zero_iff.mp hz) ‖a‖)

-- Transform absolute integrability too, so Fubini applies across the logarithmic singularity.
private lemma polar_int (f : ℂ → ℝ) (mf : Measurable f) (hf : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ ↦ x.1 * f (Complex.polarCoord.symm x))
      Complex.polarCoord.target := by
  have mc : Continuous (fun x : ℝ × ℝ ↦ Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  refine ⟨(measurable_fst.mul (mf.comp mc.measurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have eq := Complex.lintegral_comp_polarCoord_symm (fun z ↦ ENNReal.ofReal ‖f z‖)
  calc
    _ = ∫⁻ x in Complex.polarCoord.target,
        ENNReal.ofReal x.1 • ENNReal.ofReal ‖f (Complex.polarCoord.symm x)‖ := by
      apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet; intro x hx
      dsimp only; rw [norm_mul, Real.norm_eq_abs, abs_of_pos hx.1, ENNReal.ofReal_mul hx.1.le]; rfl
    _ = _ := eq
    _ < ∞ := (hasFiniteIntegral_iff_norm f).mp hf.2

private lemma angular (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r, θ))) = 2 * π * circleAverage f 0 r := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have fun_eq (θ : ℝ) : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    simp [circleMap, Complex.exp_mul_I]
  simp_rw [fun_eq]; rw [circleAverage_eq_integral_add (η := -π), smul_eq_mul,
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 r θ)) (-π), zero_add,
    show 2 * π + -π = π by ring]
  field_simp [pi_ne_zero]

private lemma polar_mean (f : ℂ → ℝ) (mf : Measurable f) (hf : IntegrableOn f D) :
    J f = 2 * ∫ r in (0 : ℝ)..1, r * circleAverage f 0 r := by
  let F := D.indicator f
  have ip := polar_int F (mf.indicator measurableSet_ball)
    (hf.integrable_indicator measurableSet_ball)
  rw [Complex.polarCoord_target, Measure.volume_eq_prod] at ip
  dsimp only [J]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod]
  change π⁻¹ * (∫ x in (Ioi 0 ×ˢ Ioo (-π) π), x.1 * F (Complex.polarCoord.symm x)
      ∂(volume.prod volume)) = _
  rw [setIntegral_prod _ ip]
  let g (r : ℝ) := r * (2 * π * circleAverage f 0 r)
  have inner (r : ℝ) (hr : 0 < r) : (∫ θ in Ioo (-π) π, r * F (Complex.polarCoord.symm (r, θ))) =
      (Iio 1).indicator g r := by
    by_cases lt : r < 1
    · rw [indicator_of_mem lt, integral_const_mul]; dsimp only [g]; rw [← angular]
      apply congrArg (r * ·)
      apply setIntegral_congr_fun measurableSet_Ioo; intro θ _
      exact indicator_of_mem (by simpa [D, Complex.norm_polarCoord_symm, abs_of_pos hr] using lt) _
    · rw [indicator_of_notMem lt]; apply setIntegral_eq_zero_of_forall_eq_zero
      intro θ _; simp [F, D, lt, abs_of_pos hr]
  rw [setIntegral_congr_fun measurableSet_Ioi inner, setIntegral_indicator measurableSet_Iio]
  rw [show Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 by rfl, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have ge (r : ℝ) : g r = (2 * π) * (r * circleAverage f 0 r) := by dsimp [g]; ring
  simp_rw [ge]; rw [intervalIntegral.integral_const_mul]; field_simp [pi_ne_zero]

private lemma radial_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, x * log x) =
      (b ^ 2 * log b / 2 - b ^ 2 / 4) - (a ^ 2 * log a / 2 - a ^ 2 / 4) := by
  let F (x : ℝ) := x * (x * log x) / 2 - x ^ 2 / 4
  have cont : Continuous F := ((continuous_id.mul continuous_mul_log).div_const _).sub
    ((continuous_id.pow 2).div_const _)
  have der (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (x * log x) x := by
    have xn := (ha.trans_lt hx.1).ne'
    have h := (((hasDerivAt_id x).mul (hasDerivAt_mul_log xn)).div_const 2).sub
      (((hasDerivAt_id x).pow 2).div_const 4)
    convert h using 1
    · rfl
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cont.continuousOn der
    (continuous_mul_log.intervalIntegrable _ _)]; dsimp [F]; ring

private lemma angular_log {r : ℝ} (hr : 0 < r) (a : ℂ) :
    circleAverage (fun z : ℂ ↦ log ‖z - a‖) 0 r = log (max r ‖a‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne', zero_sub, norm_neg,
    posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)),
    ← log_mul hr.ne' (by positivity), mul_max_of_nonneg _ _ hr.le, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]

private lemma radial_max (b : ℝ) (hb : 0 ≤ b) :
    2 * (∫ t in (0 : ℝ)..1, t * log (max t b)) =
      log (max 1 b) + (if b < 1 then (b ^ 2 - 1) / 2 else 0) := by
  have low {l u : ℝ} (h : l ≤ u) (hu : u ≤ b) :
      (∫ t in l..u, t * log (max t b)) = (u ^ 2 - l ^ 2) / 2 * log b := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ t * log b) (by
      intro t ht; rw [uIcc_of_le h] at ht; simp only [max_eq_right (ht.2.trans hu)]),
      intervalIntegral.integral_mul_const, integral_id]
  by_cases hi : b < 1
  · rw [ite_eq_left hi, max_eq_left hi.le, log_one, zero_add]
    have lower : IntervalIntegrable (fun t ↦ t * log (max t b)) volume 0 b :=
      ((continuous_id.mul (continuous_const (y := log b))).intervalIntegrable ..).congr (by
        intro t ht
        rw [uIoc_of_le hb] at ht; simp [max_eq_right ht.2])
    have upper : IntervalIntegrable (fun t ↦ t * log (max t b)) volume b 1 :=
      (continuous_mul_log.intervalIntegrable ..).congr (by
        intro t ht
        rw [uIoc_of_le hi.le] at ht; simp [max_eq_left ht.1.le])
    rw [← intervalIntegral.integral_add_adjacent_intervals lower upper, low hb le_rfl,
      intervalIntegral.integral_congr (a := b) (b := 1) (g := fun t ↦ t * log t) (by
        intro t ht; rw [uIcc_of_le hi.le] at ht; simp only [max_eq_left ht.1]),
      radial_log hb hi.le]; simp; ring
  · rw [ite_eq_right hi, max_eq_right (le_of_not_gt hi), low zero_le_one (le_of_not_gt hi)]; ring

private lemma single (a : ℂ) : J (fun z : ℂ ↦ log ‖z - a‖) =
    log (max 1 ‖a‖) + (if ‖a‖ < 1 then (‖a‖ ^ 2 - 1) / 2 else 0) := by
  rw [polar_mean _ (by fun_prop) (log_integrable a)]
  rw [intervalIntegral.integral_congr_ae (g := fun r ↦ r * log (max r ‖a‖)) (by
    filter_upwards with r hr; rw [uIoc_of_le zero_le_one] at hr; rw [angular_log hr.1])]
  exact radial_max _ (norm_nonneg _)

end ArealMahler

open ArealMahler in
/-- **Pritsker's formula for the areal Mahler measure.** For a nonzero complex polynomial $p$,
its areal measure is its classical Mahler measure times
$\exp(\tfrac12\sum_{|r|<1}(|r|^2-1))$. Roots are counted with multiplicity, including at zero;
roots on the unit circle make no correction.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, [DOI](https://doi.org/10.1215/ijm/1248355339), read in
[arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1), §1, Theorem 1.1 and (1.4), p. 3;
proof in §6, p. 9. The empty sum includes the case without interior roots. -/
theorem pritsker_arealMahlerMeasure (p : ℂ[X]) (hp : p ≠ 0) : p.arealMahlerMeasure =
    p.mahlerMeasure *
      exp (((p.roots.filter (fun r ↦ ‖r‖ < 1)).map (fun r ↦ ‖r‖ ^ 2 - 1)).sum / 2) := by
  classical
  let s := p.roots
  let g (r z : ℂ) := log ‖z - r‖
  let corr (r : ℂ) := if ‖r‖ < 1 then (‖r‖ ^ 2 - 1) / 2 else 0
  have ln := leadingCoeff_ne_zero.mpr hp
  have un (f : ℂ → ℝ) : (s.map f).sum = ∑ i : s, f (i : ℂ) := by
    change _ = (Finset.univ.val.map _).sum; rw [Multiset.map_univ]
  have fac (z : ℂ) : p.eval z = p.leadingCoeff * ∏ i : s, (z - (i : ℂ)) := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots]; change _ * (s.map _).prod = _
    congr 1; change _ = (Finset.univ.val.map _).prod; rw [Multiset.map_univ]
  have ae : (fun z ↦ log ‖p.eval z‖) =ᵐ[volume.restrict D]
      (fun z ↦ log ‖p.leadingCoeff‖ + ∑ i : s, g (i : ℂ) z) := by
    have outside := compl_mem_ae_iff.mpr (s.finite_toSet.measure_zero (volume : Measure ℂ))
    filter_upwards [ae_restrict_of_ae outside] with z hz
    have nz (i : s) : z - (i : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hz (h ▸ Multiset.count_pos.mp (Nat.zero_lt_of_lt i.2.isLt))
    have nonzero := fun i (_ : i ∈ (Finset.univ : Finset s)) ↦ norm_ne_zero_iff.mpr (nz i)
    rw [fac, norm_mul, norm_prod, log_mul (norm_ne_zero_iff.mpr ln)
      (Finset.prod_ne_zero_iff.mpr nonzero), log_prod nonzero]
  have mass : volume.real D = π := by simp [D, measureReal_def, Complex.volume_ball]
  have add : J (fun z ↦ log ‖p.eval z‖) = log ‖p.leadingCoeff‖ + ∑ i : s, J (g (i : ℂ)) := by
    have hi (i : s) : Integrable (g (i : ℂ)) (volume.restrict D) := log_integrable _
    have hconst : Integrable (fun _ : ℂ ↦ log ‖p.leadingCoeff‖) (volume.restrict D) :=
      integrableOn_const (measure_ball_lt_top ..).ne
    dsimp only [J]; rw [integral_congr_ae ae,
      integral_add hconst (integrable_finsetSum Finset.univ (fun i _ ↦ hi i)),
      integral_finsetSum Finset.univ (fun i _ ↦ hi i), setIntegral_const, mass, smul_eq_mul,
      mul_add, Finset.mul_sum]; field_simp [pi_ne_zero]
  have sums (v : Multiset ℂ) : (v.map corr).sum =
      ((v.filter (fun r ↦ ‖r‖ < 1)).map (fun r ↦ ‖r‖ ^ 2 - 1)).sum / 2 := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons a v ih => by_cases h : ‖a‖ < 1 <;> simp [corr, h, ih, add_div]
  have eq : J (fun z ↦ log ‖p.eval z‖) = log p.mahlerMeasure + (s.map corr).sum := by
    rw [add, ← logMahlerMeasure_eq_log_MahlerMeasure,
      logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
    simp_rw [show ∀ r, J (g r) = log (max 1 ‖r‖) + corr r from fun r ↦ single r,
      Finset.sum_add_distrib]
    change _ = log ‖p.leadingCoeff‖ + (s.map _).sum + (s.map corr).sum
    rw [un, un]; simp_rw [posLog_eq_log_max_one (norm_nonneg _)]; ring
  rw [arealMahlerMeasure, ite_eq_right hp]; change exp (J _) = _
  rw [eq, sums, exp_add, exp_log (mahlerMeasure_pos_of_ne_zero hp)]

/-- **Areal measure without interior zeros.** If the open unit disk contains no root of a
nonzero complex polynomial, its areal measure and its Mahler measure both equal the modulus of
its constant coefficient. Zeros on the circumference are allowed.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, [DOI](https://doi.org/10.1215/ijm/1248355339), read in
[arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1), §1, Theorem 1.1, p. 3, first case. -/
theorem arealMahlerMeasure_eq_of_no_interior_roots (p : ℂ[X]) (hp : p ≠ 0)
    (outside : ∀ r ∈ p.roots, 1 ≤ ‖r‖) :
    p.arealMahlerMeasure = p.mahlerMeasure ∧ p.mahlerMeasure = ‖p.coeff 0‖ := by
  have empty : p.roots.filter (fun r ↦ ‖r‖ < 1) = 0 :=
    Multiset.filter_eq_nil.mpr fun r hr ↦ not_lt.mpr (outside r hr)
  constructor
  · simp [pritsker_arealMahlerMeasure p hp, empty]
  · have eq : p.roots.map (fun r ↦ max 1 ‖r‖) = p.roots.map norm :=
      Multiset.map_congr rfl fun r hr ↦ max_eq_right (outside r hr)
    have normprod : ‖p.roots.prod‖ = (p.roots.map norm).prod :=
      map_multiset_prod (normHom : ℂ →*₀ ℝ) _
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, eq, ← normprod,
      (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots]; simp

end Polynomial
