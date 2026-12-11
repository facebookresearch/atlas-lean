/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The logarithmic game on the segment and its cosine equalizer -/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped ENNReal Topology Interval

namespace MathlibExt.GameTheory.LogarithmicKernel

/-- **Nonnegative shift of the singular logarithmic payoff.**
For real moves $x,y\in[-1,1]$, the row payoff plus $\log 2$ is $\log(2/|x-y|)$ when
$x\ne y$ and $+\infty$ when $x=y$. This extended nonnegative kernel also has a total
definition outside the strategy space: negative off-diagonal values there are clipped to zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.25, p. 54, specifies the reciprocal-distance logarithmic payoff. The shift and
explicit infinite diagonal used for integration are conventions of this formalization. -/
noncomputable def kernel (x y : ℝ) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (log 2 - log (x-y))

/-- **Cosine of a uniformly distributed angle.**
For real $a<b$, normalize Lebesgue measure on $(a,b]$ to mass one and push it forward
under the cosine in radians. The endpoints have measure zero. The same formula defines
the zero measure on an empty interval when $b\le a$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.25, p. 54, proposes a cosine of a uniform angle. The interval parameters and
explicit measure normalization are supplied here. -/
noncomputable def cosineLaw (a b : ℝ) : Measure ℝ :=
  Measure.map cos ((ENNReal.ofReal (b-a))⁻¹ • volume.restrict (Ioc a b))

private theorem kmeas : Measurable (Function.uncurry kernel) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
  exact ENNReal.measurable_ofReal.comp (measurable_const.sub
    (measurable_log.comp (measurable_fst.sub measurable_snd)))

private theorem ksym (x y : ℝ) : kernel x y = kernel y x := by
  by_cases h : x = y
  · rw [h]
  · simp only [kernel, ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub x y, log_neg_eq_log]

private theorem cosine_probability {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (cosineLaw a b) := by
  constructor
  suffices (ENNReal.ofReal (b-a))⁻¹ * ENNReal.ofReal (b-a) = 1 by
    simpa [cosineLaw, Measure.map_apply measurable_cos MeasurableSet.univ, Real.volume_Ioc]
      using this
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' ENNReal.ofReal_ne_top

private theorem angle_integral (a b : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂cosineLaw a b = (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ t in Ioc a b, f (cos t) := by
  rw [cosineLaw, lintegral_map hf measurable_cos, lintegral_smul_measure, smul_eq_mul]

private noncomputable abbrev L (s : ℝ) := log (sin s)

private theorem lint (u v : ℝ) : IntervalIntegrable L volume u v := intervalIntegrable_log_sin

private theorem iper (a : ℝ) : (∫ t in (a-π)/2..(a+π)/2, L t) = -log 2 * π := by
  have per : Function.Periodic L π := fun x => by simp [L, sin_add_pi]
  rw [show (a+π)/2 = (a-π)/2 + π by ring, per.intervalIntegral_add_eq _ 0, zero_add]
  exact integral_log_sin_zero_pi

private theorem ihalf (u v : ℝ) : IntervalIntegrable (fun t => L (t/2)) volume u v := by
  have h := (intervalIntegrable_log_sin (a := u/2) (b := v/2)).comp_mul_right (c := (2 : ℝ)⁻¹)
  simpa [div_eq_mul_inv, Function.comp_def, L] using h

private theorem halves (a : ℝ) :
    let g := fun t => L ((t+a)/2)
    let h := fun t => L ((a-t)/2)
    IntervalIntegrable g volume 0 π ∧ IntervalIntegrable h volume 0 π ∧
      (∫ t in 0..π, -(g t + h t)) = π * (2 * log 2) := by
  intro g h
  have ig : IntervalIntegrable g volume 0 π := by
    simpa [g] using (ihalf a (π+a)).comp_add_right a
  have ih : IntervalIntegrable h volume 0 π := by
    simpa [h] using (ihalf a (a-π)).comp_sub_left a
  refine ⟨ig, ih, ?_⟩
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add ig ih]
  dsimp only [g, h]
  rw [intervalIntegral.integral_comp_add_right (fun t => L (t/2)) a,
    intervalIntegral.integral_comp_sub_left (fun t => L (t/2)) a, zero_add, sub_zero,
    intervalIntegral.integral_comp_div L two_ne_zero,
    intervalIntegral.integral_comp_div L two_ne_zero,
    smul_eq_mul, smul_eq_mul, add_comm π a, ← mul_add, add_comm (∫ t in a/2.._, L t),
    intervalIntegral.integral_add_adjacent_intervals (lint _ _) (lint _ _), iper]; ring

private theorem cos_kernel_identity {a t : ℝ} (hne : cos t ≠ cos a) :
    log 2 - log (cos t - cos a) = -(L ((t+a)/2) + L ((a-t)/2)) := by
  have fac : cos t - cos a = 2 * sin ((t+a)/2) * sin ((a-t)/2) := by
    rw [cos_sub_cos, show (t-a)/2 = -((a-t)/2) by ring, sin_neg]; ring
  have nz : 2 * sin ((t+a)/2) * sin ((a-t)/2) ≠ 0 := fac ▸ sub_ne_zero.mpr hne
  have pair := mul_ne_zero_iff.mp nz
  rw [fac, log_mul pair.1 pair.2, log_mul two_ne_zero (mul_ne_zero_iff.mp pair.1).2]
  dsimp [L]; ring

private theorem eval_cos {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∫⁻ x, kernel x y ∂cosineLaw 0 π = ENNReal.ofReal (2 * log 2) := by
  let a := arccos y
  have ha : a ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have ca : cos a = y := cos_arccos hy.1 hy.2
  let μ := (volume : Measure ℝ).restrict (Ioc 0 π)
  have hd : ∀ᵐ t ∂μ, cos t ≠ y := by
    have one : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae one, ae_restrict_mem measurableSet_Ioc] with t ht hm
    intro eq; exact ht (strictAntiOn_cos.injOn ⟨hm.1.le, hm.2⟩ ha (eq.trans ca.symm))
  let F (t : ℝ) := -(L ((t+a)/2) + L ((a-t)/2))
  obtain ⟨ig, ih, val⟩ := halves a
  have int : Integrable F μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp
    ((ig.add ih).neg)
  have eq : ∀ᵐ t ∂μ, log 2 - log (cos t - y) = F t := by
    filter_upwards [hd] with t h; rw [← ca] at h ⊢; exact cos_kernel_identity h
  have nn : 0 ≤ᵐ[μ] F := by
    filter_upwards [eq, hd] with t h ht; rw [Pi.zero_apply, ← h, ← log_abs (cos t - y)]
    apply sub_nonneg.mpr; apply log_le_log (abs_pos.mpr (sub_ne_zero.mpr ht))
    exact abs_le.mpr ⟨by linarith [neg_one_le_cos t, hy.2], by linarith [cos_le_one t, hy.1]⟩
  rw [angle_integral 0 π (fun x => kernel x y) (kmeas.comp (measurable_id.prodMk measurable_const)),
    sub_zero]
  change _ * (∫⁻ t, kernel (cos t) y ∂μ) = _
  have equ : (fun t => kernel (cos t) y) =ᵐ[μ] fun t => ENNReal.ofReal (F t) := by
    filter_upwards [eq, hd] with t h ht; simp [kernel, ht, h]
  rw [lintegral_congr_ae equ, ← ofReal_integral_eq_lintegral_ofReal int nn]
  rw [intervalIntegral.integral_of_le pi_pos.le] at val
  change ∫ t, F t ∂μ = π * (2 * log 2) at val
  rw [val, ENNReal.ofReal_mul pi_pos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]

private noncomputable def shiftedScore (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, kernel x y ∂ν ∂μ

/-- **Extended expected payoff for the segment game.**
For independent row and column laws $\mu,\nu$ on $[-1,1]$, integrate the nonnegative shifted
kernel and subtract $\log 2$ once. The resulting extended real expectation permits $+\infty$,
including for coincident pure actions. No difference of two infinite integrals is taken.
The definition extends to arbitrary real measures, but its game interpretation assumes
probabilities concentrated on the segment.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.25, p. 54, specifies a singular pure payoff. This extension to Borel mixed laws
and positive infinite payoffs is the convention proved useful here. -/
noncomputable def expectedPayoff (μ ν : Measure ℝ) : EReal :=
  ((∫⁻ x, ∫⁻ y, kernel x y ∂ν ∂μ) : EReal) - (log 2 : ℝ)

private theorem payoff_eq (μ ν : Measure ℝ) :
    expectedPayoff μ ν = (shiftedScore μ ν : EReal) - (log 2 : ℝ) := rfl

private theorem ae_law {a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ t ∈ Ioc a b, cos t ∈ s) : ∀ᵐ x ∂cosineLaw a b, x ∈ s := by
  apply (ae_map_iff measurable_cos.aemeasurable hs).mpr
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using h t ht

private theorem score_symm (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    shiftedScore μ ν = shiftedScore ν μ := by
  unfold shiftedScore; rw [lintegral_lintegral_swap kmeas.aemeasurable]
  apply lintegral_congr; intro y; apply lintegral_congr; intro x; exact ksym x y

/-- **The cosine law on the full half-circle equalizes the logarithmic game.**
Let $\lambda$ be the law of $\cos\Theta$ with $\Theta$ uniform on $[0,\pi]$ in radians.
It is a probability on $[-1,1]$. For every Borel probability $\nu$ concentrated on this
segment, the row's extended expected payoff against $\nu$ is $\log 2$ if the row uses
$\lambda$. It is also $\log 2$ if the row uses $\nu$ and the column uses $\lambda$. Thus the
common law is a saddle and the value is finite, even though a pure diagonal payoff is infinite.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.25, p. 54, asks about a shared cosine strategy with angle uniform on $[-1,1]$.
The equalization proved here uses a different angle interval and is derived here by integration. -/
theorem half_circle_equalizer :
    let μ₀ := cosineLaw 0 π
    IsProbabilityMeasure μ₀ ∧ (∀ᵐ x ∂μ₀, x ∈ Icc (-1 : ℝ) 1) ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x ∈ Icc (-1 : ℝ) 1) →
      expectedPayoff μ₀ ν = (log 2 : ℝ) ∧ expectedPayoff ν μ₀ = (log 2 : ℝ) := by
  let μ := cosineLaw 0 π
  let _ : IsProbabilityMeasure μ := cosine_probability pi_pos
  refine ⟨inferInstanceAs (IsProbabilityMeasure μ), ae_law measurableSet_Icc
    (fun t _ => ⟨neg_one_le_cos t, cos_le_one t⟩), ?_⟩
  intro ν _ hν
  have value : shiftedScore ν μ = ENNReal.ofReal (2 * log 2) := by
    unfold shiftedScore
    have eq : (fun y => ∫⁻ x, kernel y x ∂μ) =ᵐ[ν] fun _ => ENNReal.ofReal (2 * log 2) := by
      filter_upwards [hν] with y hy
      calc
        _ = ∫⁻ x, kernel x y ∂μ := lintegral_congr fun x => ksym y x
        _ = _ := eval_cos hy
    simp [lintegral_congr_ae eq]
  change expectedPayoff μ ν = _ ∧ expectedPayoff ν μ = _
  simp only [payoff_eq, score_symm μ ν, value, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity : 0 ≤ 2 * log 2), ← EReal.coe_sub]
  constructor <;> congr 1 <;> ring

-- Evenness folds the short angle interval onto [0,1]. Its pushforward is therefore
-- dominated by π times the half-circle law, giving finite energy even for self-play.
private theorem short_domination : cosineLaw (-1) 1 ≤ ENNReal.ofReal π • cosineLaw 0 π := by
  let M (a b : ℝ) := Measure.map cos (volume.restrict (Ioc a b))
  have form (a b : ℝ) : cosineLaw a b = (ENNReal.ofReal (b-a))⁻¹ • M a b :=
    Measure.map_smul _ measurable_cos.aemeasurable
  have pre : Neg.neg ⁻¹' Ioc (0 : ℝ) 1 = Ico (-1) 0 := by
    ext t; change (0 < -t ∧ -t ≤ 1) ↔ (-1 ≤ t ∧ t < 0); constructor <;> rintro ⟨_, _⟩ <;> grind
  have reflMap := ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Ioc 0 1) measurableSet_Ioc).map_eq
  rw [pre, Measure.restrict_congr_set Ico_ae_eq_Ioc] at reflMap
  have fold : M (-1) 0 = M 0 1 := by
    unfold M; conv_rhs => rw [← reflMap, Measure.map_map measurable_cos measurable_neg]
    simp [Function.comp_def]
  have both : M (-1) 1 = M 0 1 + M 0 1 := by
    unfold M at *
    rw [← Ioc_union_Ioc_eq_Ioc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one,
      Measure.restrict_union (Ioc_disjoint_Ioc.mpr (by norm_num)) measurableSet_Ioc,
      Measure.map_add _ _ measurable_cos, fold]
  rw [form, form, sub_zero, both, ← two_smul ℝ≥0∞, smul_smul, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  have small : M 0 1 ≤ M 0 π := Measure.map_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right (by linarith [pi_gt_three] : (1 : ℝ) ≤ π))
      le_rfl) measurable_cos
  convert small using 1
  norm_num [ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]

/-- **A profitable pure deviation against the short-angle cosine law.**
Let $P$ be the cosine of a uniform angle on $[-1,1]$ radians. Against row law $P$, a column
choosing $-1$ gives the row an expected payoff at most $-\log(1+\cos 1)<0$. When both players
use $P$, the row payoff is finite and nonnegative, so the column strictly improves by deviating.
The comparison is for the extended singular kernel, not a finite diagonal replacement.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.25, p. 54, proposes the short-angle law for both players. The quantitative deviation
and sign comparison for that law are established here; the exercise does not supply them. -/
theorem short_angle_deviation :
    let P := cosineLaw (-1) 1
    IsProbabilityMeasure P ∧
      expectedPayoff P (Measure.dirac (-1)) ≤ ((-log (1+cos 1) : ℝ) : EReal) ∧
      ((-log (1+cos 1) : ℝ) : EReal) < 0 ∧ 0 ≤ expectedPayoff P P ∧ expectedPayoff P P < ⊤ := by
  let P := cosineLaw (-1) 1
  let _ : IsProbabilityMeasure P := cosine_probability (by norm_num)
  have support : ∀ᵐ x ∂P, x ∈ Icc (cos 1) 1 := ae_law measurableSet_Icc fun t ht => by
    refine ⟨?_, cos_le_one t⟩
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three])
      (abs_le.mpr ⟨ht.1.le, ht.2⟩)
  let C := log 2 - log (1+cos 1)
  have pos : 0 < 1 + cos 1 := by linarith [cos_one_pos]
  have cp : 0 ≤ C := sub_nonneg.mpr (log_le_log pos (by linarith [cos_le_one 1]))
  have upper : shiftedScore P (Measure.dirac (-1)) ≤ ENNReal.ofReal C := by
    unfold shiftedScore
    simp only [lintegral_dirac]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal C ∂P := by
        apply lintegral_mono_ae; filter_upwards [support] with x hx
        have h : x ≠ -1 := by linarith [hx.1, cos_one_pos]
        rw [kernel, ite_eq_right h]
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (log_le_log pos (by linarith [hx.1])) _)
      _ = _ := by simp
  have lower : ENNReal.ofReal (log 2) ≤ shiftedScore P P := by
    have pair (x y : ℝ) (hx : x ∈ Icc (cos 1) 1) (hy : y ∈ Icc (cos 1) 1) :
        ENNReal.ofReal (log 2) ≤ kernel x y := by
      by_cases e : x = y
      · simp [kernel, e]
      rw [kernel, ite_eq_right e]
      apply ENNReal.ofReal_le_ofReal
      have absle : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2, cos_one_pos],
        by linarith [hx.2, hy.1, cos_one_pos]⟩
      have h := log_nonpos (abs_nonneg _) absle
      rw [log_abs] at h; linarith
    calc
      _ = ∫⁻ _ : ℝ, ∫⁻ _ : ℝ, ENNReal.ofReal (log 2) ∂P ∂P := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae; filter_upwards [support] with x hx; apply lintegral_mono_ae
        filter_upwards [support] with y hy using pair x y hx hy
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨inferInstanceAs (IsProbabilityMeasure P), ?_, ?_, ?_, ?_⟩
  · have h := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr upper)
      (le_refl ((log 2 : ℝ) : EReal))
    rw [EReal.coe_ennreal_ofReal, max_eq_left cp, ← EReal.coe_sub] at h
    simpa [payoff_eq, P, C] using h
  · exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (log_pos (by linarith [cos_one_pos])))
  · have h := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr lower)
      (le_refl ((log 2 : ℝ) : EReal))
    simpa [payoff_eq, P, EReal.coe_ennreal_ofReal, max_eq_left l2, ← EReal.coe_sub] using h
  · let μ := cosineLaw 0 π
    have hs : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := support.mono fun _ hx =>
      ⟨(neg_one_le_cos 1).trans hx.1, hx.2⟩
    have finite : shiftedScore P μ ≠ ⊤ := by
      intro eq
      have h := (half_circle_equalizer.2.2 P hs).2
      change expectedPayoff P μ = _ at h
      rw [payoff_eq, eq, EReal.coe_ennreal_top, EReal.top_sub_coe] at h
      exact EReal.coe_ne_top _ h.symm
    have bound : shiftedScore P P ≤ ENNReal.ofReal π * shiftedScore P μ := calc
      _ ≤ shiftedScore P (ENNReal.ofReal π • μ) := lintegral_mono fun x =>
        lintegral_mono' short_domination le_rfl
      _ = _ := by simp only [shiftedScore, lintegral_smul_measure, smul_eq_mul,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply EReal.add_lt_top _ (by simp)
    exact fun h => (bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top finite.lt_top)).ne
      (EReal.coe_ennreal_eq_top_iff.mp h)

private theorem infinite_at_atom (μ : Measure ℝ) (a : ℝ) (hμ : μ {a} ≠ 0)
    (f : ℝ → ℝ≥0∞) (hf : f a = ⊤) : ∫⁻ x, f x ∂μ = ⊤ := by
  apply top_unique
  calc
    ⊤ = ∫⁻ _ in {a}, (⊤ : ℝ≥0∞) ∂μ := by rw [setLIntegral_const, ENNReal.top_mul hμ]
    _ = ∫⁻ x in {a}, f x ∂μ := setLIntegral_congr_fun (measurableSet_singleton _) (by
      intro x hx; rw [mem_singleton_iff.mp hx, hf])
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **A shared point mass forces an infinite expected gain.**
If two real Borel measures $\mu,\nu$ both give positive mass to the singleton $\{a\}$, the
extended expected payoff of the logarithmic kernel under their independent draws is $+\infty$.
In the game these measures are probabilities on $[-1,1]$, but the implication does not need
normalization or support restrictions. It is not a converse criterion for integrability.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.25, p. 54, gives the reciprocal-distance logarithm for the players' moves. The
infinite expectation for a common atom is derived here from the extended diagonal convention. -/
theorem common_atom_payoff (μ ν : Measure ℝ) (a : ℝ) (hμ : 0 < μ {a}) (hν : 0 < ν {a}) :
    expectedPayoff μ ν = ⊤ := by
  have inner := infinite_at_atom ν a hν.ne' (kernel a) (by simp [kernel])
  have outer := infinite_at_atom μ a hμ.ne' (fun x => ∫⁻ y, kernel x y ∂ν) inner
  rw [expectedPayoff, outer, EReal.coe_ennreal_top, EReal.top_sub_coe]

end MathlibExt.GameTheory.LogarithmicKernel
