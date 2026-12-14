/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Expected maximum of a standard Gaussian sample

The expected maximum of $n$ independent standard normal observations is asymptotic to
$\sqrt{2\log n}$. Only the Gaussian limit in sample size is treated here.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Proposition 18.3.8, equation (18.11), pp. 320–321.
-/

namespace ProbabilityTheory

open MeasureTheory Real Filter Set
open scoped Topology ENNReal

noncomputable section

private abbrev G := gaussianReal 0 1
private abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n => G)
private abbrev M {n : ℕ} (x : Fin n → ℝ) := ⨆ i, x i
private def scale (n : ℕ) := √(2 * log n)
private def avg (n : ℕ) := ∫ x, M x ∂law n
private abbrev C := (√(2 * π))⁻¹
private abbrev bad (n : ℕ) (t : ℝ) := univ.pi (fun _ : Fin n => Iic t)

private theorem int_id : Integrable id G := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)

private theorem int_coord (n : ℕ) (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) (law n) :=
  (measurePreserving_eval (fun _ : Fin n => G) i).integrable_comp_of_integrable int_id

private theorem int_max (n : ℕ) [Nonempty (Fin n)] : Integrable (M (n := n)) (law n) := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (int_coord n i).abs)).mono'
    ((Measurable.iSup (fun i : Fin n => measurable_pi_apply i)).aestronglyMeasurable)
  apply ae_of_all
  intro x
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
  change ‖⨆ j, x j‖ ≤ ∑ j, |x j|
  rw [← hi, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private theorem upper {n : ℕ} (hn : 1 < n) : avg n ≤ scale n := by
  have : NeZero n := ⟨by omega⟩
  let t := scale n
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < t := sqrt_pos.mpr (mul_pos (by norm_num) (log_pos hn'))
  have ht2 : t ^ 2 = 2 * log n := sq_sqrt (by positivity)
  let f (i : Fin n) (x : Fin n → ℝ) := exp (t * x i)
  have hi i : Integrable (f i) (law n) :=
    (measurePreserving_eval (fun _ : Fin n => G) i).integrable_comp_of_integrable
      (integrable_exp_mul_gaussianReal t)
  have hm i : ∫ x, f i x ∂law n = exp (t ^ 2 / 2) := by
    simpa [f, mgf] using mgf_gaussianReal (measurePreserving_eval (fun _ : Fin n => G) i).hasLaw t
  have hle (x : Fin n → ℝ) : (1 + t * (M x - t)) * exp (t * t) ≤ ∑ i, f i x := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
    calc _ ≤ exp (t * (M x - t)) * exp (t * t) := by
              gcongr; simpa [add_comm] using add_one_le_exp (t * (M x - t))
      _ = f i x := by rw [← exp_add, show M x = x i from hi.symm]; unfold f; congr 1; ring
      _ ≤ _ := Finset.single_le_sum (f := fun j => f j x) (fun _ _ => (exp_pos _).le)
        (Finset.mem_univ i)
  have hM := int_max n
  have hint : Integrable (fun x : Fin n → ℝ => t * (M x - t)) (law n) :=
    (hM.sub (integrable_const t)).const_mul t
  have h := integral_mono (((integrable_const 1).add hint).mul_const _) (integrable_finsetSum _
    (fun i _ => hi i)) hle
  change (∫ x, (1 + t * (M x - t)) * exp (t*t) ∂law n) ≤ ∫ x, ∑ i, f i x ∂law n at h
  simp only [integral_mul_const, integral_add (integrable_const _) hint, integral_const_mul,
    integral_sub hM (integrable_const t), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hi i), hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have he : (n : ℝ) * exp (t ^ 2 / 2) = exp (t * t) := by
    conv_lhs => lhs; rw [← exp_log (by positivity : 0 < (n : ℝ))]
    rw [← exp_add]; congr 1; nlinarith
  change (1 + t * (avg n - t)) * exp (t * t) ≤ _ at h
  rw [he] at h
  have h' : 1 + t * (avg n - t) ≤ 1 := (mul_le_mul_iff_left₀ (exp_pos (t*t))).mp (by simpa using h)
  by_contra! hbad
  linarith [mul_pos ht (sub_pos.mpr hbad)]

private theorem tail_lower {t : ℝ} (ht : 0 ≤ t) :
    C * exp (-(t + 1)^2 / 2) ≤ G.real (Ioi t) := by
  let s := Ioc t (t + 1)
  have hm : G.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by simp), ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  refine le_trans ?_ (measureReal_mono (s₁ := s) (s₂ := Ioi t) (fun _ hx => hx.1))
  rw [hm]
  have h := setIntegral_mono_on (μ := volume) (s := s) (f := fun _ => C * exp (-(t + 1)^2 / 2))
    (g := gaussianPDFReal 0 1) (integrableOn_const (by simp [s]))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc (fun x hx => by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      have hx' : x ∈ Ioc t (t + 1) := hx
      nlinarith [sq_le_sq' (by linarith [hx'.1] : -(t + 1) ≤ x) hx'.2])
  simpa [setIntegral_const, s, Real.volume_real_Ioc_of_le (by linarith : t ≤ t+1)] using h

private theorem bad_le (n : ℕ) (t : ℝ) :
    (law n).real (bad n t) ≤ exp (-(n : ℝ) * G.real (Ioi t)) := by
  have hm : (law n).real (bad n t) = (G.real (Iic t))^n := by
    simp only [measureReal_def, law, bad, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
  have hc : G.real (Iic t) = 1 - G.real (Ioi t) := by
    simpa using probReal_compl_eq_one_sub (μ := G) (measurableSet_Ioi (a := t))
  rw [hm, neg_mul_comm, exp_nat_mul]
  apply pow_le_pow_left₀ measureReal_nonneg
  rw [hc]
  linarith [add_one_le_exp (-G.real (Ioi t))]

private theorem lower {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (1 - (law n).real (bad n t)) * t - (∫ z : ℝ, |z| ∂G) ≤ avg n := by
  have : NeZero n := ⟨hn.ne'⟩
  let i : Fin n := 0
  have hB : MeasurableSet (bad n t) :=
    MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Iic)
  have h := integral_mono (((integrable_const t).indicator hB.compl).sub (int_coord n i).abs)
    (int_max n) (fun x => ?_)
  · simp only [Pi.sub_apply] at h
    rw [integral_sub ((integrable_const t).indicator hB.compl) (int_coord n i).abs,
      integral_indicator_const _ hB.compl, probReal_compl_eq_one_sub hB] at h
    have he := (measurePreserving_eval (fun _ : Fin n => G) i).hasLaw.integral_comp
      (f := fun z => |z|) (by fun_prop)
    change (∫ x : Fin n → ℝ, |x i| ∂law n) = _ at he
    simpa only [avg, smul_eq_mul, he] using h
  · simp only [Pi.sub_apply]
    by_cases hx : x ∈ bad n t
    · rw [indicator_of_notMem (show x ∉ (bad n t)ᶜ from fun h => h hx)]
      exact le_trans (by linarith [neg_abs_le (x i)] : 0 - |x i| ≤ x i) (Finite.le_ciSup x i)
    · have hex : ∃ j, t < x j := by
        by_contra! h
        exact hx (fun j _ => h j)
      obtain ⟨j, hj⟩ := hex
      rw [indicator_of_mem (show x ∈ (bad n t)ᶜ from hx)]
      exact le_trans (by linarith [abs_nonneg (x i)] : t - |x i| ≤ x j) (Finite.le_ciSup x j)

private theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_sqrt_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2))

private theorem bad_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n => (law n).real (bad n (c * scale n - 1))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc' : 0 < 1 - c ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hc1) (by linarith : 0 < 1+c)]
  have hrate : Tendsto (fun n : ℕ => C * exp ((1 - c ^ 2) * log n)) atTop atTop :=
    (tendsto_exp_atTop.comp (hlog.const_mul_atTop hc')).const_mul_atTop (by positivity : 0 < C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp hrate) (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_ge_atTop 2, (scale_top.const_mul_atTop hc).eventually_ge_atTop 1]
    with n hn hscale
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : scale n ^ 2 = 2 * log n := sq_sqrt (by positivity)
  have ht := tail_lower (t := c * scale n - 1) (by linarith)
  rw [sub_add_cancel] at ht
  apply (bad_le n _).trans
  apply exp_le_exp.mpr
  change -(n : ℝ) * _ ≤ -(C * exp ((1 - c ^ 2) * log n))
  have he : C * exp ((1 - c ^ 2) * log n) = n * (C * exp (-(c * scale n)^2 / 2)) := by
    calc _ = C * (exp (log n) * exp (-(c * scale n)^2 / 2)) := by
              rw [← exp_add]; congr 2; nlinarith [congrArg (c^2 * ·) hs]
      _ = _ := by rw [exp_log (by positivity : (0 : ℝ) < n)]; ring
  rw [he, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))

private theorem avg_limit : Tendsto (fun n => avg n / scale n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hc, hc1⟩ := exists_between (max_lt ha zero_lt_one)
    have hc0 : 0 < c := (le_max_right a 0).trans_lt hc
    have hac : a < c := (le_max_left a 0).trans_lt hc
    let b := fun n => (law n).real (bad n (c * scale n - 1))
    let D := ∫ z : ℝ, |z| ∂G
    have h₁ : Tendsto (fun n => 1 - b n) atTop (𝓝 1) := by
      simpa only [b, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (bad_zero hc0 hc1)
    have h₂ : Tendsto (fun n => c - 1 / scale n) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub (scale_top.const_div_atTop 1)
    have h₃ : Tendsto (fun n => (1 - b n) * (c - 1 / scale n) - D / scale n) atTop (𝓝 c) := by
      simpa using (h₁.mul h₂).sub (scale_top.const_div_atTop D)
    filter_upwards [h₃.eventually_const_lt hac, eventually_ge_atTop 2,
      scale_top.eventually_gt_atTop 0] with n hlt hn hnpos
    apply hlt.trans_le
    calc _ = ((1 - b n) * (c * scale n - 1) - D) / scale n := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (lower (by omega : 0 < n) _) hnpos.le
  · intro a ha
    filter_upwards [eventually_ge_atTop 2, scale_top.eventually_gt_atTop 0] with n hn hpos
    exact ((div_le_one hpos).2 (upper (by omega))).trans_lt ha

/-- **Expected maximum of independent standard normals.** Let $X_i$ be independent with common
law $N(0,1)$. The mean of the largest of the first $n$ observations, divided by
$\sqrt{2\log n}$, tends to one as the sample size tends to infinity.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Proposition 18.3.8, equation (18.11), pp. 320–321. -/
public theorem tendsto_expected_max_standardGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hind : iIndepFun X P) :
    Tendsto (fun n : ℕ => (∫ ω, ⨆ i : Fin n, X i ω ∂P) / √(2 * log n)) atTop (𝓝 1) := by
  have he (n : ℕ) : (∫ ω, ⨆ i : Fin n, X i ω ∂P) = avg n := by
    have joint : HasLaw (fun ω (i : Fin n) => X i.val ω) (law n) P :=
      (hind.precomp (Fin.val_injective (n := n))).hasLaw_pi (fun i : Fin n => hX i.val)
    exact joint.integral_comp (f := M)
      (Measurable.iSup (fun i : Fin n => measurable_pi_apply i)).aestronglyMeasurable
  simp_rw [he]
  exact avg_limit

end

end ProbabilityTheory
