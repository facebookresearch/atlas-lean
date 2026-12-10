/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Dirichlet `L`-functions in the half-plane `Re s > 0`

Elementary bounds and sign information for Dirichlet `L`-functions and the Riemann zeta function
to the right of the imaginary axis, obtained from partial summation.

For a non-principal character `χ` modulo `q`, the partial sums `A(u) = ∑_{1 ≤ n ≤ u} χ(n)`
satisfy `|A(u)| ≤ q` and `|A(u)| ≤ u`. Partial summation gives
`L(s, χ) = s ∫_1^∞ A(u) u^{-s-1} du` for `Re s > 1`; the right side is holomorphic on
`Re s > 0` (a Mellin transform of a bounded function), so the identity theorem extends the
formula to `Re s > 0`. Similarly `ζ(s) = s/(s-1) - s ∫_1^∞ {u} u^{-s-1} du` on `Re s > 0`,
`s ≠ 1`, via the entire function `(s - 1) ζ(s)`.

## Main results

* `exists_norm_LFunction_le_of_half_le_re`: `|L(s, χ)| ≤ C q (|s| + 1)` for `Re s ≥ 1/2`.
* `exists_norm_LFunction_one_le`: `|L(1, χ)| ≤ C log (q + 2)`.
* `LFunction_ofReal_im_eq_zero`: `L(σ, χ)` is real for real `χ` and real `σ > 0`.
* `riemannZeta_ofReal_re_neg`: `ζ(σ) < 0` for `0 < σ < 1`.
* `LFunction_ofReal_re_pos`: `L(σ, χ) > 0` for real `χ` and real `σ > 1` (Euler product).

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, 2000, Chapters 14 and 16.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Chapter 11.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, Chapter II.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, 2007, Section 1.3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex DirichletCharacter ArithmeticFunction MeasureTheory

open Set Filter in
private lemma differentiableOn_integral {B : ℝ → ℂ} {M : ℝ} (hB : Measurable B)
    (hM : ∀ t, 1 < t → ‖B t‖ ≤ M) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in Ioi (1 : ℝ), B t * (t : ℂ) ^ (-(s + 1)))
      {s | 0 < s.re} := by
  intro s hs
  set g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator B with hg
  have hfun : (fun s : ℂ ↦ ∫ t in Ioi (1 : ℝ), B t * (t : ℂ) ^ (-(s + 1))) =
      fun s ↦ mellin g (-s) := by
    funext s
    rw [mellin, hg]
    simp_rw [smul_eq_mul]
    have hi : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) * (Ioi (1 : ℝ)).indicator B t =
        (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * B t) t :=
      fun t ↦ by by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [ht]
    simp_rw [hi]
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -s - 1 = -(s + 1) by ring, mul_comm]
  have hg_bd : ∀ t, ‖g t‖ ≤ M := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [hg, indicator_of_mem ht]; exact hM t ht
    · rw [hg, indicator_of_notMem ht, norm_zero]
      exact (norm_nonneg _).trans (hM 2 one_lt_two)
  have hgm : Measurable g := hB.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn g (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn (fun x ↦ ?_) _
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    exact Measure.integrableOn_of_bounded (by simp) hgm.aestronglyMeasurable
      (M := M) (Eventually.of_forall hg_bd)
  have htop : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun t ↦ ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hg_bd t
  have hbot : g =O[nhdsWithin 0 (Ioi 0)] (· ^ (-((-s).re - 1))) := by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [hg, indicator_of_notMem (not_lt.mpr ht.2.le)]
  have hs' : 0 < s.re := hs
  have hm : DifferentiableAt ℂ (mellin g) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith) hbot (by simp)
  rw [hfun]
  exact (hm.comp s differentiableAt_id.neg).differentiableWithinAt

private lemma eqOn_of_eqOn_one_lt {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re})
    (hG : DifferentiableOn ℂ G {s | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → F s = G s) :
    Set.EqOn F G {s | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs using h s hs

private lemma sum_range_add_eq_sum {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (c : ℕ) :
    ∑ k ∈ Finset.range q, f ((c + k : ℕ) : ZMod q) = ∑ a, f a := by
  induction c with
  | zero =>
    refine Finset.sum_nbij' (fun k ↦ (k : ZMod q)) (fun a ↦ a.val) ?_ ?_ ?_ ?_ ?_
    · simp
    · intro a _; simpa using ZMod.val_lt a
    · intro k hk; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    · intro a _; simp
    · intro k _; simp
  | succ c ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun k ↦ f ((c + k : ℕ) : ZMod q)) q
    have h2 := Finset.sum_range_succ (fun k ↦ f ((c + k : ℕ) : ZMod q)) q
    have h3 : f ((c + q : ℕ) : ZMod q) = f ((c + 0 : ℕ) : ZMod q) := by simp
    have h4 : ∀ k, c + 1 + k = c + (k + 1) := fun k ↦ by ring
    simp only [h4]
    rw [h1, h3] at h2
    exact add_right_cancel h2

private lemma norm_sum_range_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (c n : ℕ) : ‖∑ k ∈ Finset.range n, χ ((c + k : ℕ) : ZMod q)‖ ≤ q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n q with h | h
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ χ.norm_le_one _).trans ?_
      simpa using (show (n : ℝ) ≤ q by exact_mod_cast h.le)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Finset.sum_range_add, sum_range_add_eq_sum (χ : ZMod q → ℂ),
        MulChar.sum_eq_zero_of_ne_one hχ, zero_add]
      have : ∀ k, ((c + (q + k) : ℕ) : ZMod q) = ((c + k : ℕ) : ZMod q) := fun k ↦ by simp
      simp only [this]
      exact ih m (by have := NeZero.pos q; omega)

private lemma sum_Icc_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, χ k = ∑ k ∈ Finset.range n, χ ((1 + k : ℕ) : ZMod q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih, add_comm 1 n]

private lemma norm_psum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ q := by
  rw [sum_Icc_eq]; exact norm_sum_range_le hχ 1 n

private lemma norm_psum_le' {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ χ.norm_le_one _).trans ?_
  simp

private lemma LFunction_eq_integral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
  refine eqOn_of_eqOn_one_lt (differentiable_LFunction hχ).differentiableOn
    (differentiableOn_id.mul (differentiableOn_integral (M := q) ?_ ?_)) (fun s hs ↦ ?_) hs
  · exact (measurable_from_nat (f := fun n ↦ ∑ k ∈ Finset.Icc 1 n, χ k)).comp
      Nat.measurable_floor
  · exact fun t _ ↦ norm_psum_le hχ _
  · rw [LFunction_eq_LSeries χ hs]
    refine LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs) ?_
    refine Asymptotics.IsBigO.of_bound q (Filter.Eventually.of_forall fun n ↦ ?_)
    simpa using norm_psum_le hχ n

private lemma norm_cpow_neg_add_one {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [norm_cpow_eq_rpow_re_of_pos ht]; simp

/-- **Polynomial bound for non-principal `L`-functions in `Re s ≥ 1/2`.** There is $C > 0$ such that
$|L(s, \chi)| \le C q (|s| + 1)$ for every non-principal Dirichlet character $\chi$ modulo $q$ and
every $s$ with $\operatorname{Re} s \ge 1/2$.

Source: partial summation, H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 16. -/
theorem exists_norm_LFunction_le_of_half_le_re : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖LFunction χ s‖ ≤ C * q * (‖s‖ + 1) := by
  refine ⟨2, two_pos, fun q _ χ hχ s hs ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  rw [LFunction_eq_integral hχ hs0, norm_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have hle : ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖
      ≤ q / s.re := by
    refine (norm_integral_le_of_norm_le hint ?_).trans_eq ?_
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      rw [norm_mul, norm_cpow_neg_add_one (zero_lt_one.trans ht)]
      exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _)
        (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
        show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq, mul_one_div]
  have h2 : (q : ℝ) / s.re ≤ 2 * q := by
    rw [div_le_iff₀ hs0]; nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  refine (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans ?_
  nlinarith [norm_nonneg s, (Nat.cast_nonneg q : (0 : ℝ) ≤ q),
    mul_le_mul_of_nonneg_left h2 (norm_nonneg s)]

/-- **Upper bound for `L(1, χ)`.** There is $C > 0$ such that $|L(1, \chi)| \le C \log(q + 2)$
for every non-principal Dirichlet character $\chi$ modulo $q$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 14. -/
theorem exists_norm_LFunction_one_le : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖LFunction χ 1‖ ≤ C * Real.log ((q : ℝ) + 2) := by
  refine ⟨2, two_pos, fun q _ χ hχ ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq0 : (0 : ℝ) < q := by linarith
  rw [LFunction_eq_integral hχ (by simp), one_mul]
  set f : ℝ → ℂ := fun t ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))
    with hf
  have hfi : IntegrableOn f (Set.Ioi 1) := by
    refine Integrable.bdd_mul (c := q) (integrableOn_Ioi_cpow_of_lt (by norm_num) one_pos) ?_
      (Filter.Eventually.of_forall fun t ↦ norm_psum_le hχ _)
    exact ((measurable_from_nat (f := fun n ↦ ∑ k ∈ Finset.Icc 1 n, χ k)).comp
      Nat.measurable_floor).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi hq, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hfi.mono_set Set.Ioc_subset_Ioi_self)
    (hfi.mono_set (Set.Ioi_subset_Ioi hq))]
  have hA : ‖∫ t in Set.Ioc 1 (q : ℝ), f t‖ ≤ Real.log q := by
    have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 1 (q : ℝ)) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      exact continuousOn_id.inv₀ fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
    refine (norm_integral_le_of_norm_le hint ?_).trans_eq ?_
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [hf, norm_mul, norm_cpow_neg_add_one ht0]
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ * t ^ (-((1 : ℂ).re + 1))
          ≤ t * t ^ (-((1 : ℂ).re + 1)) := by
            gcongr
            exact (norm_psum_le' χ _).trans (Nat.floor_le ht0.le)
        _ = t⁻¹ := by
            rw [one_re, show -((1 : ℝ) + 1) = -2 by norm_num, Real.rpow_neg ht0.le,
              Real.rpow_two]
            field_simp
    · rw [← intervalIntegral.integral_of_le hq, integral_inv_of_pos one_pos hq0, div_one]
  have hB : ‖∫ t in Set.Ioi (q : ℝ), f t‖ ≤ 1 := by
    have hint : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-((1 : ℂ).re + 1))) (Set.Ioi q) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hq0).const_mul _
    refine (norm_integral_le_of_norm_le hint ?_).trans_eq ?_
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      rw [hf, norm_mul, norm_cpow_neg_add_one (hq0.trans ht)]
      exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _)
        (Real.rpow_nonneg (hq0.trans ht).le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq0, one_re,
        show -((1 : ℝ) + 1) + 1 = -1 by norm_num, Real.rpow_neg_one]
      field_simp
  have hlog : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log hq0 (by linarith)
  have hlog1 : 1 ≤ Real.log ((q : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  linarith [norm_add_le (∫ t in Set.Ioc 1 (q : ℝ), f t) (∫ t in Set.Ioi (q : ℝ), f t)]

private lemma ofReal_re_eq_of_sq_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    (a : ZMod q) : ((χ a).re : ℂ) = χ a := by
  by_cases ha : IsUnit a
  · have h := congrArg (fun ψ : DirichletCharacter ℂ q ↦ ψ a) hχ
    simp only [sq, MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply ha] at h
    rcases mul_self_eq_one_iff.mp h with h | h <;> simp [h]
  · simp [MulChar.map_nonunit χ ha]

/-- **Real characters have real `L`-values on the positive axis.** If $\chi$ is a non-principal
Dirichlet character with $\chi^2 = 1$ and $\sigma > 0$ is real, then $L(\sigma, \chi)$ is real.

Source: partial summation, H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 14. -/
theorem LFunction_ofReal_im_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (hχ1 : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) : (LFunction χ σ).im = 0 := by
  rw [LFunction_eq_integral hχ1 (by simpa using hσ)]
  have : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
      ((∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (χ k).re) * t ^ (-(σ + 1)) : ℝ) :
        ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ofReal_mul, ofReal_cpow (zero_lt_one.trans ht).le, ofReal_sum]
    simp only [ofReal_re_eq_of_sq_eq_one hχ]
    push_cast
    rfl
  rw [this]; simp

private lemma measurable_fractPart : Measurable fun t : ℝ ↦ ((t - ⌊t⌋₊ : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (measurable_id.sub
    ((measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp Nat.measurable_floor))

private lemma norm_fractPart_le {t : ℝ} (ht : 0 ≤ t) : ‖((t - ⌊t⌋₊ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  linarith [Nat.lt_floor_add_one t]

private lemma riemannZeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) -
      s * ∫ t in Set.Ioi (1 : ℝ), ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
    simp
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral _ zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) hO]
  have hi1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have hi2 : IntegrableOn (fun t : ℝ ↦ ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
    refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos)
      measurable_fractPart.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      norm_fractPart_le (zero_le_one.trans (le_of_lt ht))
  have hcongr : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) *
      (t : ℂ) ^ (-(s + 1)) = ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-s) -
        ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have : (t : ℂ) ^ (-s) = t * (t : ℂ) ^ (-(s + 1)) := by
      rw [show -s = 1 + -(s + 1) by ring, cpow_add _ _ ht0, cpow_one]
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, this]
    push_cast; ring
  have hs1 : s - 1 ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
  rw [hcongr, integral_sub hi1 hi2, integral_Ioi_cpow_of_lt (by simp; linarith) one_pos,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  field_simp

private lemma riemannZeta₁_eq_integral {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) *
      ∫ t in Set.Ioi (1 : ℝ), ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hJ := differentiableOn_integral (M := 1) measurable_fractPart
    fun t ht ↦ norm_fractPart_le (zero_le_one.trans ht.le)
  have hG : DifferentiableOn ℂ (fun s : ℂ ↦ s - s * (s - 1) *
      ∫ t in Set.Ioi (1 : ℝ), ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) {s | 0 < s.re} :=
    differentiableOn_id.sub ((differentiableOn_id.mul (differentiableOn_id.sub_const 1)).mul hJ)
  refine eqOn_of_eqOn_one_lt (F := riemannZeta₁) differentiable_riemannZeta₁.differentiableOn
    hG (fun s hs ↦ ?_) hs
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h := riemannZeta_eq_inv_sub_mul hs1
  rw [riemannZeta_eq_integral hs] at h
  have : riemannZeta₁ s = (s - 1) * (s / (s - 1) -
      s * ∫ t in Set.Ioi (1 : ℝ), ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [h]; field_simp
  rw [this]; field_simp

/-- **The Riemann zeta function is negative on `(0, 1)`.** For real $0 < \sigma < 1$,
$\operatorname{Re} \zeta(\sigma) < 0$.

Source: E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University
Press, 1986, Chapter II. -/
theorem riemannZeta_ofReal_re_neg {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re < 0 := by
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  set Jr : ℝ := ∫ t in Set.Ioi (1 : ℝ), (t - ⌊t⌋₊) * t ^ (-(σ + 1)) with hJr
  have hJ : ∫ t in Set.Ioi (1 : ℝ), ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
      (Jr : ℂ) := by
    rw [hJr, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ofReal_mul, ofReal_cpow (zero_lt_one.trans ht).le]
    push_cast; rfl
  have hJr0 : 0 ≤ Jr := setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg
    (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans (le_of_lt ht))))
    (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _)
  rw [riemannZeta_eq_inv_sub_mul hne, riemannZeta₁_eq_integral (by simpa using h0), hJ]
  have hσ1 : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have : ((σ : ℂ) - 1)⁻¹ * (σ - σ * (σ - 1) * Jr) = ((σ / (σ - 1) - σ * Jr : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [this, ofReal_re]
  have : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith)
  nlinarith [mul_nonneg h0.le hJr0]

/-- **Real characters have positive `L`-values right of `1`.** If $\chi$ is a Dirichlet character
with $\chi^2 = 1$ and $\sigma > 1$, then $\operatorname{Re} L(\sigma, \chi) > 0$.

Source: the Euler product, T. M. Apostol, *Introduction to Analytic Number Theory*, Springer,
1976, Chapter 11. -/
theorem LFunction_ofReal_re_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) : 0 < (LFunction χ σ).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [LFunction_eq_LSeries χ hs, ← LSeries_eulerProduct_exp_log χ hs]
  have hterm : ∀ p : Nat.Primes, -log (1 - χ p * (p : ℂ) ^ (-(σ : ℂ))) =
      ((-Real.log (1 - (χ p).re * (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    intro p
    have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    have hlt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
    have hpos : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
    have hre := abs_le.mp ((abs_re_le_norm (χ p)).trans (χ.norm_le_one _))
    have h0 : 0 ≤ 1 - (χ p).re * (p : ℝ) ^ (-σ) := by nlinarith
    rw [ofReal_neg, ofReal_log h0, ofReal_sub, ofReal_mul, ofReal_cpow (Nat.cast_nonneg _),
      ofReal_re_eq_of_sq_eq_one hχ]
    push_cast; rfl
  rw [tsum_congr hterm, ← ofReal_tsum, ← ofReal_exp, ofReal_re]
  exact Real.exp_pos _

end MathlibExt.NumberTheory.SiegelWalfisz
