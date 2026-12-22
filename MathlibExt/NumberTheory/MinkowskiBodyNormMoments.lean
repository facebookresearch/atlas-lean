/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-!
# Absolute-norm moments of the mixed Minkowski body

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 4.
-/

open MeasureTheory MeasureTheory.Measure Set Finset Real Module
open scoped ENNReal Pointwise
namespace NumberField
private abbrev W (r s : ℕ) :=
  (Fin r → ℝ) × (Fin s → ℂ)

private noncomputable def gauge {r s : ℕ} (x : W r s) : ℝ :=
  (∑ i, |x.1 i|) + 2 * ∑ j, ‖x.2 j‖

private noncomputable def weight {r s : ℕ} (k : ℕ) (x : W r s) : ℝ :=
  ((∏ i, |x.1 i|) * (∏ j, ‖x.2 j‖ ^ 2)) ^ k

private noncomputable def body (r s : ℕ) (t : ℝ) : Set (W r s) :=
  {x | gauge x ≤ t}

private lemma gc {r s : ℕ} : Continuous (gauge (r := r) (s := s)) := by
  unfold gauge
  fun_prop

private lemma wc {r s : ℕ} (k : ℕ) : Continuous (weight (r := r) (s := s) k) := by
  unfold weight; fun_prop

private lemma wn {r s : ℕ} (k : ℕ) (x : W r s) : 0 ≤ weight k x := by
  dsimp [weight]
  positivity

private lemma gn {r s : ℕ} (x : W r s) : 0 ≤ gauge x := by dsimp [gauge]; positivity

private lemma gs {r s : ℕ} (t : ℝ) (ht : 0 < t) (x : W r s) :
    gauge (t • x) = t * gauge x := by
  simp only [gauge, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, abs_mul,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← Finset.mul_sum]
  ring

private lemma ws {r s : ℕ} (t : ℝ) (ht : 0 < t) (k : ℕ) (x : W r s) :
    weight k (t • x) = t ^ ((r + 2 * s) * k) * weight k x := by
  simp only [weight, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, abs_mul,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  ring

private lemma scaling (r s k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x in body r s t, weight k x) =
      t ^ ((r + 2 * s) * (k + 1)) * (∫ x in body r s 1, weight k x) := by
  have setEq : t • body r s 1 = body r s t := by
    ext x; change (∃ a ∈ body r s 1, t • a = x) ↔ gauge x ≤ t; constructor
    · rintro ⟨a, h, rfl⟩; change gauge a ≤ 1 at h; rw [gs _ ht]
      simpa using mul_le_mul_of_nonneg_left h ht.le
    · intro h; refine ⟨t⁻¹ • x, ?_, by simp [ht.ne']⟩; change gauge (t⁻¹ • x) ≤ 1
      rw [gs _ (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]; exact h
  have dim : finrank ℝ (W r s) = r + 2 * s := by
    simp [W, finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  let _minkowskiMomentHaar : IsAddHaarMeasure (volume : Measure (W r s)) :=
    prod.instIsAddHaarMeasure volume volume
  have h :=
    setIntegral_comp_smul_of_pos (volume : Measure (W r s)) (weight k) (body r s 1) ht
  simp only [ws _ ht, integral_const_mul, smul_eq_mul, dim, setEq] at h
  have e := congrArg (fun z : ℝ => t ^ (r + 2 * s) * z) h
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')] at e
  rw [← e, Nat.mul_add, mul_one, pow_add]; ring

private lemma gammaInt (d : ℕ) : (∫ t in Ioi (0 : ℝ), t ^ d * exp (-t)) = d.factorial := by
  have h :=
    integral_rpow_mul_exp_neg_rpow (p := 1) (q := (d : ℝ)) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  simpa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using h

private lemma laplace (r s k : ℕ) :
    (∫ x : W r s, weight k x * exp (-gauge x)) =
      (2 * (k.factorial : ℝ)) ^ r *
        (2 * π * (2 : ℝ) ^ (-(2 * (k : ℤ) + 2)) * ((2 * k + 1).factorial : ℝ)) ^ s := by
  let f (x : ℝ) := |x| ^ k * exp (-|x|); let g (z : ℂ) := ‖z‖ ^ (2 * k) * exp (-2 * ‖z‖)
  have h (x : W r s) :
    weight k x * exp (-gauge x) = (∏ i, f (x.1 i)) * (∏ j, g (x.2 j)) := by
    dsimp [weight, gauge, f, g]; rw [neg_add, exp_add]
    simp only [Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_neg_distrib,
      ← Finset.mul_sum, mul_pow, Finset.prod_pow, pow_mul]
    ring
  simp_rw [h]
  rw [volume_eq_prod,
    integral_prod_mul (fun x : Fin r → ℝ => ∏ i, f (x i))
      (fun z : Fin s → ℂ => ∏ j, g (z j)),
    integral_fintype_prod_volume_eq_pow, integral_fintype_prod_volume_eq_pow,
    Fintype.card_fin, Fintype.card_fin]
  have fr : (∫ x, f x) = 2 * (k.factorial : ℝ) := by
    change (∫ x : ℝ, (fun t : ℝ => t ^ k * exp (-t)) |x|) = _
    rw [integral_comp_abs (f := fun t : ℝ => t ^ k * exp (-t)), gammaInt]
  have gz :
    (∫ z, g z) = 2 * π * (2 : ℝ) ^ (-(2 * (k : ℤ) + 2)) * ((2 * k + 1).factorial : ℝ) := by
    have eq :=
      Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := ((2 * k : ℕ) : ℝ)) (b :=
        2) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]) (by norm_num)
    simp only [Real.rpow_one, Real.rpow_natCast, div_one] at eq
    rw [show ((2 * k : ℕ) : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial] at eq
    rw [show -(((2 * k + 1 : ℕ) : ℝ) + 1) = ((-(2 * (k : ℤ) + 2) : ℤ) : ℝ) by
        push_cast
        ring,
      Real.rpow_intCast] at eq
    exact eq
  rw [fr, gz]

private lemma compactBody (r s : ℕ) (t : ℝ) (ht : 0 < t) : IsCompact (body r s t) := by
  apply
    (isCompact_closedBall (0 : W r s) t).of_isClosed_subset
      (isClosed_le gc continuous_const)
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  change gauge x ≤ t at hx; unfold gauge at hx
  have hr : 0 ≤ ∑ i, |x.1 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ ∑ j, ‖x.2 j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  constructor <;> apply (pi_norm_le_iff_of_nonneg ht.le).mpr
  · intro i; rw [Real.norm_eq_abs]
    have z :=
      Finset.single_le_sum (f := fun i => |x.1 i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  · intro j
    have z :=
      Finset.single_le_sum (f := fun j => ‖x.2 j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ j)
    linarith

private lemma normalizeMoment (r s k : ℕ) :
    (∫ x : W r s, weight k x * exp (-gauge x)) =
      (((r + 2 * s) * (k + 1)).factorial : ℝ) * (∫ x in body r s 1, weight k x) := by
  classical
  let d := (r + 2 * s) * (k + 1); let I := ∫ x in body r s 1, weight k x
  let K (x : W r s) (t : ℝ) : ℝ≥0∞ :=
    if gauge x ≤ t then ENNReal.ofReal (weight k x) * ENNReal.ofReal (exp (-t)) else 0
  have hm : Measurable (Function.uncurry K) := by
    apply
      Measurable.ite (measurableSet_le (gc.measurable.comp measurable_fst) measurable_snd)
        _ measurable_const
    exact
      (((wc k).comp continuous_fst).measurable.ennreal_ofReal).mul
        (Real.continuous_exp.comp continuous_snd.neg).measurable.ennreal_ofReal
  have xside (x : W r s) :
    (∫⁻ t in Ici (0 : ℝ), K x t) = ENNReal.ofReal (weight k x * exp (-gauge x)) := by
    change
      (∫⁻ t in Ici (0 : ℝ),
          (Ici (gauge x)).indicator
            (fun t => ENNReal.ofReal (weight k x) * ENNReal.ofReal (exp (-t))) t) =
        _
    rw [setLIntegral_indicator measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr (gn x)), ←
      Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := gauge x)),
      lintegral_const_mul _ (by fun_prop), ←
      ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
        (.of_forall fun _ => (exp_pos _).le),
      integral_exp_neg_Ioi, ENNReal.ofReal_mul (wn k x)]
  have tside (t : ℝ) (ht : 0 < t) :
    (∫⁻ x : W r s, K x t) = ENNReal.ofReal I * ENNReal.ofReal (t ^ d * exp (-t)) := by
    change
      (∫⁻ x,
          (body r s t).indicator
            (fun x => ENNReal.ofReal (weight k x) * ENNReal.ofReal (exp (-t))) x) =
        _
    rw [lintegral_indicator (s := body r s t)
        (isClosed_le gc continuous_const).measurableSet,
      lintegral_mul_const _ (wc k).measurable.ennreal_ofReal, ←
      ofReal_integral_eq_lintegral_ofReal
        (ContinuousOn.integrableOn_compact (compactBody r s t ht) (wc k).continuousOn)
        (.of_forall (wn k)),
      scaling r s k ht, ENNReal.ofReal_mul (pow_nonneg ht.le _),
      ENNReal.ofReal_mul (pow_nonneg ht.le _)]
    change
      (ENNReal.ofReal (t ^ d) * ENNReal.ofReal I) * ENNReal.ofReal (exp (-t)) =
        ENNReal.ofReal I * (ENNReal.ofReal (t ^ d) * ENNReal.ofReal (exp (-t)))
    ac_rfl
  have eq :=
    lintegral_lintegral_swap (μ := (volume : Measure (W r s))) (ν :=
      (volume : Measure ℝ).restrict (Ici 0)) hm.aemeasurable
  simp_rw [xside] at eq
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))),
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht => tside t ht),
    lintegral_const_mul _ (by fun_prop)] at eq
  have gi : IntegrableOn (fun t : ℝ => t ^ d * exp (-t)) (Ioi 0) := by
    by_contra no
    have z := integral_undef no; rw [gammaInt] at z
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) z
  rw [←
    ofReal_integral_eq_lintegral_ofReal gi
      (ae_restrict_iff' measurableSet_Ioi |>.mpr
        (.of_forall fun t ht => mul_nonneg (pow_nonneg ht.le _) (exp_pos _).le)),
    gammaInt] at eq
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall (fun x => mul_nonneg (wn _ x) (exp_pos _).le))
      (by exact ((wc k).mul (Real.continuous_exp.comp gc.neg)).aestronglyMeasurable),
    eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ I from integral_nonneg (wn k)),
    ENNReal.toReal_ofReal (Nat.cast_nonneg _), mul_comm]

private lemma moment (r s k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x in body r s t, weight k x) =
      t ^ ((r + 2 * s) * (k + 1)) *
          ((2 * (k.factorial : ℝ)) ^ r *
            ((π / 2) * ((2 * k + 1).factorial : ℝ) / 4 ^ k) ^ s) /
        (((r + 2 * s) * (k + 1)).factorial : ℝ) := by
  have h := (laplace r s k).symm.trans (normalizeMoment r s k)
  have ep : (2 : ℝ) ^ (-(2 * (k : ℤ) + 2)) = ((4 : ℝ) ^ k * 4)⁻¹ := by
    rw [zpow_neg, show 2 * (k : ℤ) + 2 = ↑(2 * k + 2 : ℕ) by push_cast; ring,
      zpow_natCast, pow_add, pow_mul]
    norm_num
  rw [ep,
    show
      2 * π * ((4 : ℝ) ^ k * 4)⁻¹ * ((2 * k + 1).factorial : ℝ) =
        π / 2 * ((2 * k + 1).factorial : ℝ) / 4 ^ k
      by field_simp; ring] at h
  rw [scaling r s k ht, h]; field_simp

/-- **Absolute-norm moments on the mixed Minkowski body.**
Let $X_t\subset\mathbb R^r\times\mathbb C^s$ be the set where $\sum_i|x_i|+2\sum_j|z_j|\le t$, and
$N(x,z)=\prod_i|x_i|\prod_j|z_j|^2$. With area measure on each complex factor and $n=r+2s$,
$\int_{X_t}N^k=\dfrac{t^{n(k+1)}\,(2\,k!)^r\,\bigl(\tfrac{\pi}{2}(2k+1)!/4^k\bigr)^s}{(n(k+1))!}$
for every integer $k\ge0$. At the first power the real diamond gives one sixth of the fourth power
of the radius, and the complex disk gives one thirty-second of that fourth power times pi.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 4.24, p. 79, and Lemmas 4.22–4.23, pp. 78–79. The example gives the
unweighted areas; the absolute-norm moments are derived here. -/
public theorem minkowski_sum_body_absolute_norm_moments (t : ℝ) (ht : 0 < t) :
    let momentAt (r s k : ℕ) :=
      ∫ x : (Fin r → ℝ) × (Fin s → ℂ) in {x | (∑ i, |x.1 i|) + 2 * ∑ j, ‖x.2 j‖ ≤ t},
        ((∏ i, |x.1 i|) * (∏ j, ‖x.2 j‖ ^ 2)) ^ k
    (∀ r s k,
        momentAt r s k =
          t ^ ((r + 2 * s) * (k + 1)) *
              ((2 * (k.factorial : ℝ)) ^ r *
                ((π / 2) * ((2 * k + 1).factorial : ℝ) / 4 ^ k) ^ s) /
            (((r + 2 * s) * (k + 1)).factorial : ℝ)) ∧
      momentAt 2 0 1 = t ^ 4 / 6 ∧ momentAt 0 1 1 = π * t ^ 4 / 32 := by
  intro momentAt; refine ⟨fun r s k => moment r s k ht, ?_, ?_⟩
  · change (∫ x in body 2 0 t, weight 1 x) = _; rw [moment _ _ _ ht]
    norm_num [Nat.factorial]; ring
  · change (∫ x in body 0 1 t, weight 1 x) = _; rw [moment _ _ _ ht]
    norm_num [Nat.factorial]; ring


end NumberField
