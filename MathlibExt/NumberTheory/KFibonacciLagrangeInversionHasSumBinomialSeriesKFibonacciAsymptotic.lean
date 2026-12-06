/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.NumberTheory.Ramanujan.Part1Ch3Entry14LagrangeSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference binomial series at the k-Fibonacci root

For `k ≥ 2`, `n ≠ 1`, and a positive root of `α ^ k = ∑ i < k, α ^ i`, the difference
binomial series converges to the asymptotic expression. Ramanujan's Lagrange series and
its termwise derivative give the coefficients. Convergence at the radius bounds the series value
below `2`, excluding the spurious root. Thus `2` divided by the series value is greater than `1`
and satisfies the k-Fibonacci equation; `positive_root_unique` then identifies it with `α`.

## References

* Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
  k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1,
  Theorem 8 (`jis-2024-24.1.1-thm-8`), with `As_n^{(k)}` from equation (8)
  (arXiv `2307.14763`).
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.NumberTheory.Ramanujan.Part1Ch3.Entry14LagrangeSeries

private noncomputable def radius (p : ℕ) : ℝ :=
  ((p : ℝ) - 1) ^ (p - 1) / (p : ℝ) ^ p

private lemma bernoulli_strict (r : ℝ) (hr : 0 < r) (hne : r ≠ 1)
    (p : ℕ) (hp : 2 ≤ p) : 1 + (p : ℝ) * (r - 1) < r ^ p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  simpa only [add_sub_cancel, Real.rpow_natCast] using
    one_add_mul_self_lt_rpow_one_add (s := r - 1) (by linarith)
      (sub_ne_zero.mpr hne) hp1

private lemma critical_eq (p : ℕ) (hp : 2 ≤ p) (y : ℝ) (hy : 0 < y)
    (heq : radius p * y ^ p = y - 1) : y = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm : 0 < (p : ℝ) - 1 := by
    have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    linarith
  let r : ℝ := ((p : ℝ) - 1) / p * y
  have hr : 0 < r := mul_pos (div_pos hm hp0) hy
  have hrpow : r ^ p = 1 + (p : ℝ) * (r - 1) := by
    have hpm : p - 1 + 1 = p := by omega
    have hpow : ((p : ℝ) - 1) ^ p = ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) - 1) := by
      rw [← pow_succ, hpm]
    dsimp [r]
    rw [mul_pow, div_pow, hpow]
    dsimp [radius] at heq
    field_simp at heq ⊢
    nlinarith [heq]
  have hr1 : r = 1 := by
    by_contra h
    exact (bernoulli_strict r hr h p hp).ne hrpow.symm
  dsimp [r] at hr1
  apply (eq_div_iff hm.ne').2
  field_simp at hr1
  nlinarith

private lemma parameter_lt_radius (p : ℕ) (hp : 3 ≤ p) :
    (1 / 2 : ℝ) ^ p < radius p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm : 0 < (p : ℝ) - 1 := by
    have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    linarith
  let r : ℝ := ((p : ℝ) - 1) / p * 2
  have hr : 0 < r := mul_pos (div_pos hm hp0) (by norm_num)
  have hne : r ≠ 1 := by
    dsimp [r]
    intro h
    field_simp at h
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h := bernoulli_strict r hr hne p (by omega)
  have hpm : p - 1 + 1 = p := by omega
  have hpow : ((p : ℝ) - 1) ^ p = ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) - 1) := by
    rw [← pow_succ, hpm]
  dsimp [r] at h
  rw [mul_pow, div_pow, hpow] at h
  dsimp [radius]
  rw [one_div_pow]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)).2
  field_simp at h ⊢
  nlinarith [h]

private noncomputable def coefficient (p : ℕ) (x : ℤ) (ℓ : ℕ) : ℝ :=
  lagrangeSeriesCoefficient p 1 x ℓ / ℓ.factorial

private noncomputable def series (p : ℕ) (x : ℤ) (z : ℂ) : ℂ :=
  ∑' ℓ : ℕ, (coefficient p x ℓ : ℂ) * z ^ ℓ

private lemma lagrange_hasSum (p : ℕ) (hp : 3 ≤ p) (z : ℂ) (hz : ‖z‖ ≤ radius p) :
    ∃ L : ℂ, z * Complex.exp ((p : ℂ) * L) - Complex.exp L + 1 = 0 ∧
      ∀ x : ℤ, HasSum (fun ℓ : ℕ => (coefficient p x ℓ : ℂ) * z ^ ℓ)
        (Complex.exp ((x : ℂ) * L)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm : 0 ≤ (p : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    linarith
  have hb : (p : ℝ) ^ (-(p : ℝ) / 1) * |(p : ℝ) - 1| ^ (((p : ℝ) - 1) / 1) =
      radius p := by
    rw [div_one, div_one, abs_of_nonneg hm, Real.rpow_neg hp0.le, Real.rpow_natCast]
    have hc : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc, Real.rpow_natCast]
    simp only [radius, hc, div_eq_mul_inv, mul_comm]
  obtain ⟨L, heq, hs⟩ := ramanujan_part1_ch3_entry14_lagrange_series p 1 hp0
    (by norm_num) (by exact_mod_cast (show p ≠ 1 by omega)) z (hb ▸ hz)
  refine ⟨L, by simpa using heq, fun x => ?_⟩
  convert hs x using 1
  funext ℓ
  by_cases hℓ : ℓ = 0
  · simp [coefficient, hℓ]
  · simp only [coefficient, lagrangeSeriesCoefficient, hℓ, ite_false,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_intCast]
    push_cast
    ring

private lemma series_hasSum (p : ℕ) (hp : 3 ≤ p) (x : ℤ) (z : ℂ)
    (hz : ‖z‖ ≤ radius p) :
    HasSum (fun ℓ : ℕ => (coefficient p x ℓ : ℂ) * z ^ ℓ) (series p x z) := by
  obtain ⟨_, -, hs⟩ := lagrange_hasSum p hp z hz
  exact (hs x).summable.hasSum

private lemma series_equation (p : ℕ) (hp : 3 ≤ p) (z : ℂ) (hz : ‖z‖ ≤ radius p) :
    z * series p 1 z ^ p - series p 1 z + 1 = 0 := by
  obtain ⟨L, heq, hs⟩ := lagrange_hasSum p hp z hz
  have h1 : series p 1 z = Complex.exp L := by simpa [series] using (hs 1).tsum_eq
  rw [h1, ← Complex.exp_nat_mul]
  exact heq

private lemma series_nonzero (p : ℕ) (hp : 3 ≤ p) (z : ℂ) (hz : ‖z‖ ≤ radius p) :
    series p 1 z ≠ 0 := by
  obtain ⟨L, -, hs⟩ := lagrange_hasSum p hp z hz
  have h1 : series p 1 z = Complex.exp L := by simpa [series] using (hs 1).tsum_eq
  rw [h1]
  exact Complex.exp_ne_zero _

private lemma series_eq_zpow (p : ℕ) (hp : 3 ≤ p) (x : ℤ) (z : ℂ)
    (hz : ‖z‖ ≤ radius p) : series p x z = series p 1 z ^ x := by
  obtain ⟨L, -, hs⟩ := lagrange_hasSum p hp z hz
  have h1 : series p 1 z = Complex.exp L := by simpa [series] using (hs 1).tsum_eq
  have hx : series p x z = Complex.exp ((x : ℂ) * L) := (hs x).tsum_eq
  rw [hx, h1]
  exact Complex.exp_int_mul _ _

private lemma series_differentiable (p : ℕ) (hp : 3 ≤ p) (x : ℤ) :
    DifferentiableOn ℂ (series p x) (Metric.ball 0 (radius p)) ∧
      ∀ z ∈ Metric.ball 0 (radius p),
        HasSum (fun ℓ : ℕ => (coefficient p x ℓ : ℂ) * (ℓ : ℂ) * z ^ (ℓ - 1))
          (deriv (series p x) z) := by
  have hb : 0 < radius p := by
    dsimp [radius]
    have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    positivity
  have hs := series_hasSum p hp x (radius p) (by simp [Complex.norm_real, abs_of_pos hb])
  have hu : Summable (fun ℓ : ℕ => |coefficient p x ℓ| * radius p ^ ℓ) := by
    have h := (summable_norm_iff).2 hs.summable
    simpa only [norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs, abs_of_pos hb] using h
  have hf (ℓ : ℕ) : DifferentiableOn ℂ (fun z : ℂ => (coefficient p x ℓ : ℂ) * z ^ ℓ)
      (Metric.ball 0 (radius p)) :=
    ((differentiable_const _).mul (differentiable_id.pow ℓ)).differentiableOn
  have hbound (ℓ : ℕ) (z : ℂ) (hz : z ∈ Metric.ball 0 (radius p)) :
      ‖(coefficient p x ℓ : ℂ) * z ^ ℓ‖ ≤ |coefficient p x ℓ| * radius p ^ ℓ := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    simp only [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le ℓ) (abs_nonneg _)
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hu hf Metric.isOpen_ball hbound,
    fun z hz => ?_⟩
  have hs' := Complex.hasSum_deriv_of_summable_norm hu hf Metric.isOpen_ball hbound hz
  change HasSum (fun ℓ : ℕ => (coefficient p x ℓ : ℂ) * (ℓ : ℂ) * z ^ (ℓ - 1))
    (deriv (fun w : ℂ => ∑' ℓ : ℕ, (coefficient p x ℓ : ℂ) * w ^ ℓ) z)
  convert hs' using 1
  funext ℓ
  rw [((hasDerivAt_pow ℓ z).const_mul (coefficient p x ℓ : ℂ)).deriv]
  ring

private lemma series_weighted_hasSum (p : ℕ) (hp : 3 ≤ p) (x : ℤ) (z : ℂ)
    (hz : z ∈ Metric.ball 0 (radius p)) :
    HasSum (fun ℓ : ℕ => (ℓ : ℂ) * (coefficient p x ℓ : ℂ) * z ^ ℓ)
      (z * deriv (series p x) z) := by
  have h := ((series_differentiable p hp x).2 z hz).mul_left z
  convert h using 1
  funext ℓ
  cases ℓ with
  | zero => simp
  | succ ℓ => simp only [Nat.succ_sub_one, pow_succ]; ring

private lemma series_deriv_equation (p : ℕ) (hp : 3 ≤ p) (z : ℂ)
    (hz : z ∈ Metric.ball 0 (radius p)) :
    series p 1 z ^ p + ((p : ℂ) * z * series p 1 z ^ (p - 1) - 1) *
      deriv (series p 1) z = 0 := by
  have hd := ((series_differentiable p hp 1).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have h := (((hasDerivAt_id z).mul (hd.pow p)).sub hd).add_const 1
  have he : (fun w : ℂ => w * series p 1 w ^ p - series p 1 w + 1) =ᶠ[nhds z]
      (fun _ => 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    apply series_equation p hp w
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hw.le
  have hzero := h.congr_of_eventuallyEq he.symm
  have heq := hzero.unique (hasDerivAt_const z (0 : ℂ))
  simp only [Pi.pow_apply, id_eq] at heq
  convert heq using 1
  ring

private lemma series_deriv_zpow (p : ℕ) (hp : 3 ≤ p) (x : ℤ) (z : ℂ)
    (hz : z ∈ Metric.ball 0 (radius p)) :
    deriv (series p x) z = (x : ℂ) * series p 1 z ^ (x - 1) * deriv (series p 1) z := by
  have hd := ((series_differentiable p hp 1).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hz' : ‖z‖ ≤ radius p := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  have h := (hasDerivAt_zpow x (series p 1 z) (Or.inl (series_nonzero p hp z hz'))).comp z hd
  have he : (fun w : ℂ => series p 1 w ^ x) =ᶠ[nhds z] series p x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    symm
    apply series_eq_zpow p hp x w
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hw.le
  exact (h.congr_of_eventuallyEq he.symm).deriv

private lemma coefficient_succ (p : ℕ) (x : ℤ) (ℓ : ℕ) :
    coefficient p x (ℓ + 1) = (x : ℝ) / (ℓ + 1) *
      ((Ring.choose ((p * (ℓ + 1) : ℕ) + x - 1) ℓ : ℤ) : ℝ) := by
  let A : ℤ := (p * (ℓ + 1) : ℕ) + x - 1
  have hZ := Ring.descPochhammer_eq_factorial_smul_choose A ℓ
  rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range, nsmul_eq_mul] at hZ
  have h : (∏ j ∈ Finset.range ℓ, ((A : ℝ) - j)) =
      (ℓ.factorial : ℝ) * ((Ring.choose A ℓ : ℤ) : ℝ) := by exact_mod_cast hZ
  have hprod : (∏ j ∈ Finset.range ℓ,
      ((x : ℝ) + ((ℓ + 1 : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ))) =
      ∏ j ∈ Finset.range ℓ, ((A : ℝ) - j) := by
    apply Finset.prod_congr rfl
    intro j _
    dsimp [A]
    push_cast
    ring
  simp only [coefficient, lagrangeSeriesCoefficient, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, mul_one]
  rw [hprod, h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  rfl

private lemma coefficient_difference (p : ℕ) (x : ℤ) (hx : x ≠ 0) (ℓ : ℕ) :
    ((Ring.choose ((p * ℓ : ℕ) + x - 1) ℓ -
      (if ℓ = 0 then 0 else Ring.choose ((p * ℓ : ℕ) + x - 1) (ℓ - 1)) : ℤ) : ℝ) =
      coefficient p x ℓ + ((p : ℝ) - 2) / x * ℓ * coefficient p x ℓ := by
  cases ℓ with
  | zero => simp [coefficient]
  | succ ℓ =>
    let A : ℤ := (p * (ℓ + 1) : ℕ) + x - 1
    have h := Ring.choose_smul_choose A (n := ℓ + 1) (k := ℓ) (by omega)
    simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
      Ring.choose_one_right, nsmul_eq_mul] at h
    have hreal : ((ℓ : ℝ) + 1) * ((Ring.choose A (ℓ + 1) : ℤ) : ℝ) =
        ((Ring.choose A ℓ : ℤ) : ℝ) * ((p : ℝ) * (ℓ + 1) + x - 1 - ℓ) := by
      dsimp [A] at h ⊢
      exact_mod_cast h
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Int.cast_sub,
    coefficient_succ, Nat.cast_add, Nat.cast_one]
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    change ((Ring.choose A (ℓ + 1) : ℤ) : ℝ) - ((Ring.choose A ℓ : ℤ) : ℝ) = _
    field_simp
    linear_combination hreal

private lemma coefficient_one_nonneg (p : ℕ) (hp : 3 ≤ p) (ℓ : ℕ) :
    0 ≤ coefficient p 1 ℓ := by
  cases ℓ with
  | zero => simp [coefficient]
  | succ ℓ =>
    simp only [coefficient, lagrangeSeriesCoefficient, Nat.succ_ne_zero,
      ite_false, Int.cast_one, one_mul, mul_one, Nat.succ_sub_one]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.prod_nonneg
    intro j hj
    have hj' : (j : ℝ) < ℓ := by exact_mod_cast (Finset.mem_range.mp hj)
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
    push_cast
    nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]

private lemma series_real (p : ℕ) (hp : 3 ≤ p) (x : ℤ) (a : ℝ)
    (ha : |a| ≤ radius p) :
    HasSum (fun ℓ : ℕ => coefficient p x ℓ * a ^ ℓ) (series p x a).re ∧
      series p x a = ((series p x a).re : ℂ) := by
  have hs := series_hasSum p hp x (a : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using ha)
  have hr : HasSum (fun ℓ : ℕ => coefficient p x ℓ * a ^ ℓ) (series p x a).re := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.hasSum_re hs
  refine ⟨hr, ?_⟩
  have hc := Complex.hasSum_ofReal.mpr hr
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hc
  exact hs.unique hc

private lemma series_one_bound (p : ℕ) (hp : 3 ≤ p) (a : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ radius p) :
    1 ≤ (series p 1 a).re ∧ (series p 1 a).re ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hb : 0 < radius p := by
    dsimp [radius]
    have hm : 0 < (p : ℝ) - 1 := by linarith
    exact div_pos (pow_pos hm _) (pow_pos (by linarith) _)
  have hs := series_real p hp 1 a (by rwa [abs_of_nonneg ha])
  have hsB := series_real p hp 1 (radius p) (by simp [abs_of_pos hb])
  have hn (ℓ : ℕ) : 0 ≤ coefficient p 1 ℓ * a ^ ℓ :=
    mul_nonneg (coefficient_one_nonneg p hp ℓ) (pow_nonneg ha ℓ)
  have hnB (ℓ : ℕ) : 0 ≤ coefficient p 1 ℓ * radius p ^ ℓ :=
    mul_nonneg (coefficient_one_nonneg p hp ℓ) (pow_nonneg hb.le ℓ)
  have hlow : 1 ≤ (series p 1 a).re := by
    have h := hs.1.summable.le_tsum 0 (fun ℓ _ => hn ℓ)
    rw [hs.1.tsum_eq] at h
    simpa [coefficient] using h
  have hlowB : 1 ≤ (series p 1 (radius p)).re := by
    have h := hsB.1.summable.le_tsum 0 (fun ℓ _ => hnB ℓ)
    rw [hsB.1.tsum_eq] at h
    simpa [coefficient] using h
  have heq := series_equation p hp (radius p)
    (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb])
  rw [hsB.2] at heq
  have heqR : radius p * (series p 1 (radius p)).re ^ p =
      (series p 1 (radius p)).re - 1 := by
    have h : radius p * (series p 1 (radius p)).re ^ p -
        (series p 1 (radius p)).re + 1 = 0 := by exact_mod_cast heq
    linarith
  have hcritical := critical_eq p (by omega) (series p 1 (radius p)).re
    (by linarith) heqR
  refine ⟨hlow, ?_⟩
  have hle := hs.1.summable.tsum_le_tsum (fun ℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab ℓ) (coefficient_one_nonneg p hp ℓ))
      hsB.1.summable
  simpa only [hs.1.tsum_eq, hsB.1.tsum_eq, hcritical] using hle

private lemma positive_root_unique (k : ℕ) (hk : 2 ≤ k) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β)
    (hrootα : α ^ k = ∑ i ∈ Finset.range k, α ^ i)
    (hrootβ : β ^ k = ∑ i ∈ Finset.range k, β ^ i) : α = β := by
  have hsum (a : ℝ) (ha : 0 < a) (hr : a ^ k = ∑ i ∈ Finset.range k, a ^ i) :
      (∑ i ∈ Finset.range k, (a ^ (k - i))⁻¹) = 1 := by
    have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
        (a ^ (k - i))⁻¹ = a ^ i / a ^ k := by
      rw [pow_sub₀ a ha.ne' (Nat.le_of_lt (Finset.mem_range.mp hi)), mul_inv, inv_inv]
      ring
    simp_rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_div, ← hr, div_self (pow_ne_zero _ ha.ne')]
  have hnot (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hra : a ^ k = ∑ i ∈ Finset.range k, a ^ i)
      (hrb : b ^ k = ∑ i ∈ Finset.range k, b ^ i) : ¬a < b := by
    intro hlt
    have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
        (b ^ (k - i))⁻¹ < (a ^ (k - i))⁻¹ := by
      apply (inv_lt_inv₀ (pow_pos hb _) (pow_pos ha _)).2
      apply pow_lt_pow_left₀ hlt ha.le
      have := Finset.mem_range.mp hi
      omega
    have h := Finset.sum_lt_sum (fun i hi => (hterm i hi).le)
      ⟨0, Finset.mem_range.mpr (by omega), hterm 0 (Finset.mem_range.mpr (by omega))⟩
    rw [hsum a ha hra, hsum b hb hrb] at h
    exact (lt_irrefl _ h)
  exact le_antisymm (le_of_not_gt (hnot β α hβ hα hrootβ hrootα))
    (le_of_not_gt (hnot α β hα hβ hrootα hrootβ))

private lemma critical_value (p : ℕ) (hp : 3 ≤ p) :
    radius p * ((p : ℝ) / ((p : ℝ) - 1)) ^ p =
      (p : ℝ) / ((p : ℝ) - 1) - 1 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpm : p - 1 + 1 = p := by omega
  have hpow : ((p : ℝ) - 1) ^ p = ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) - 1) := by
    rw [← pow_succ, hpm]
  dsimp [radius]
  rw [div_pow, hpow]
  field_simp
  ring

private lemma series_at_root (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α)
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    series (k + 1) 1 (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) = ((2 / α : ℝ) : ℂ) ∧
      (k + 1 : ℝ) * α - 2 * k ≠ 0 := by
  let p := k + 1
  let t : ℝ := (1 / 2 : ℝ) ^ p
  let y : ℝ := (series p 1 t).re
  have hp : 3 ≤ p := by dsimp [p]; omega
  have ht : 0 < t := by dsimp [t]; positivity
  have htb := parameter_lt_radius p hp
  have hs := series_real p hp 1 t (by rw [abs_of_pos ht]; exact htb.le)
  have hybounds := series_one_bound p hp t ht.le htb.le
  have hy : 0 < y := by dsimp [y]; linarith [hybounds.1]
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 0 < (p : ℝ) - 1 := by linarith
  have hcrit2 : (p : ℝ) / ((p : ℝ) - 1) < 2 := by
    apply (div_lt_iff₀ hm).2
    linarith
  have hy2 : y < 2 := lt_of_le_of_lt hybounds.2 hcrit2
  have hz : ‖(t : ℂ)‖ ≤ radius p := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htb.le
  have heq := series_equation p hp t hz
  rw [hs.2] at heq
  have heqR : t * y ^ p = y - 1 := by
    have h : t * y ^ p - y + 1 = 0 := by exact_mod_cast heq
    linarith
  have hycrit : y < (p : ℝ) / ((p : ℝ) - 1) := by
    apply lt_of_le_of_ne hybounds.2
    intro he
    have hc := critical_value p hp
    rw [← he] at hc
    have h := mul_lt_mul_of_pos_right htb (pow_pos hy p)
    rw [heqR, hc] at h
    exact (lt_irrefl _ h)
  let β : ℝ := 2 / y
  have hβ : 0 < β := div_pos (by norm_num) hy
  have hβ1 : 1 < β := (one_lt_div hy).2 hy2
  have hβfact : β ^ k * (2 - β) = 1 := by
    dsimp [β, t, p] at heqR ⊢
    rw [one_div_pow] at heqR
    have hyz := hy.ne'
    rw [div_pow]
    field_simp at heqR ⊢
    simp only [pow_succ] at heqR
    nlinarith [heqR]
  have hβroot : β ^ k = ∑ i ∈ Finset.range k, β ^ i := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hβ1.ne')
    rw [geom_sum_mul]
    nlinarith [hβfact]
  have hαβ : α = β := positive_root_unique k hk α β hα hβ hroot hβroot
  have hyα : y = 2 / α := by
    rw [hαβ]
    dsimp [β]
    rw [div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨?_, ?_⟩
  · change series p 1 t = ((2 / α : ℝ) : ℂ)
    rw [hs.2]
    exact_mod_cast hyα
  · have h : 0 < (p : ℝ) * β - 2 * (p - 1) := by
      dsimp [β]
      have hle : y * ((p : ℝ) - 1) < p := (lt_div_iff₀ hm).mp hycrit
      apply (sub_pos).2
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ hy).2
      nlinarith
    rw [← hαβ] at h
    simpa only [p, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h.ne'

private lemma difference_hasSum (p : ℕ) (hp : 3 ≤ p) (x : ℤ) (hx : x ≠ 0)
    (a : ℝ) (ha : |a| < radius p) :
    HasSum (fun ℓ : ℕ =>
      ((Ring.choose ((p * ℓ : ℕ) + x - 1) ℓ -
        (if ℓ = 0 then 0 else Ring.choose ((p * ℓ : ℕ) + x - 1) (ℓ - 1)) : ℤ) : ℝ) * a ^ ℓ)
      ((series p x a).re + ((p : ℝ) - 2) / x * a * (deriv (series p x) a).re) := by
  have hz : (a : ℂ) ∈ Metric.ball 0 (radius p) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ha
  have hs := (series_real p hp x a ha.le).1
  have hw := Complex.hasSum_re (series_weighted_hasSum p hp x a hz)
  have hwR : HasSum (fun ℓ : ℕ => (ℓ : ℝ) * coefficient p x ℓ * a ^ ℓ)
      (a * (deriv (series p x) a).re) := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using hw
  have h := hs.add (hwR.mul_left (((p : ℝ) - 2) / x))
  convert h using 1
  · funext ℓ
    rw [coefficient_difference p x hx]
    ring
  · ring

private lemma root_identity (k : ℕ) (α : ℝ)
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) : α ^ k * (2 - α) = 1 := by
  have h := geom_sum_mul α k
  rw [← hroot] at h
  nlinarith

/-- **Difference binomial series at the $k$-Fibonacci root.** Let $k \ge 2$ be a natural number
and $\rho > 0$ a real number with $\rho^k = 1 + \rho + \cdots + \rho^{k-1}$, and for an integer
$x$ and a natural number $j$ let $\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. For every natural number
$n \ne 1$ the series below converges absolutely and
$$
2^{n-2} \sum_{\ell \ge 0} \left(\binom{(k+1)\ell - n}{\ell} - \binom{(k+1)\ell - n}{\ell - 1}\right)
2^{-(k+1)\ell} = \frac{\rho - 1}{(k+1)\rho - 2k} \rho^{n-1},
$$
where the term $\binom{(k+1)\ell - n}{\ell - 1}$ is taken to be $0$ for $\ell = 0$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 8
(`jis-2024-24.1.1-thm-8`), with `As_n^{(k)}` from equation (8). -/
public theorem hasSum_binomial_series_kFibonacci_asymptotic (k n : ℕ) (hk : 2 ≤ k)
    (hn : n ≠ 1) (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    HasSum (fun ℓ : ℕ => (2 : ℝ) ^ ((n : ℤ) - 2) *
        ((Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) ℓ -
          (if ℓ = 0 then 0 else Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
        2 ^ ((k + 1) * ℓ))
      ((α - 1) / ((k + 1) * α - 2 * k) * α ^ ((n : ℤ) - 1))
    := by
  let p := k + 1
  let x : ℤ := 1 - n
  let t : ℝ := (1 / 2 : ℝ) ^ p
  let y : ℝ := 2 / α
  let D : ℝ := (k + 1) * α - 2 * k
  let d : ℝ := (deriv (series p 1) t).re
  have hp : 3 ≤ p := by dsimp [p]; omega
  have hx : x ≠ 0 := by dsimp [x]; omega
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have ht : 0 < t := by dsimp [t]; positivity
  have hy : 0 < y := div_pos (by norm_num) hα
  have htb : t < radius p := parameter_lt_radius p hp
  have hz : (t : ℂ) ∈ Metric.ball 0 (radius p) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht] using htb
  have hrootinfo := series_at_root k hk α hα hroot
  have hs1 : series p 1 t = (y : ℂ) := hrootinfo.1
  have hD : D ≠ 0 := hrootinfo.2
  have hri := root_identity k α hroot
  have hty : t * y ^ (p - 1) = (2 - α) / 2 := by
    dsimp [t, y, p]
    simp only [pow_succ, div_pow]
    field_simp
    simp only [one_pow]
    nlinarith [hri]
  have heq := series_equation p hp t (by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htb.le)
  rw [hs1] at heq
  have htyP : t * y ^ p = y - 1 := by
    have h : t * y ^ p - y + 1 = 0 := by exact_mod_cast heq
    linarith
  have hdC := series_deriv_equation p hp t hz
  rw [hs1] at hdC
  have hf : (p : ℂ) * (t : ℂ) * (y : ℂ) ^ (p - 1) - 1 =
      (((p : ℝ) * t * y ^ (p - 1) - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hf, ← Complex.ofReal_pow] at hdC
  have hdR : y ^ p + ((p : ℝ) * t * y ^ (p - 1) - 1) * d = 0 := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re hdC
  have hden : (p : ℝ) * t * y ^ (p - 1) - 1 = -D / 2 := by
    rw [mul_assoc, hty]
    dsimp [p, D]
    push_cast
    ring
  rw [hden] at hdR
  have hd : d = 2 * y ^ p / D := by
    apply (eq_div_iff hD).2
    nlinarith [hdR]
  have htd : t * d = 2 * (y - 1) / D := by
    rw [hd]
    calc
      t * (2 * y ^ p / D) = 2 * (t * y ^ p) / D := by ring
      _ = 2 * (y - 1) / D := by rw [htyP]
  have hxC := series_deriv_zpow p hp x t hz
  rw [hs1] at hxC
  have hfx : (x : ℂ) * (y : ℂ) ^ (x - 1) = (((x : ℝ) * y ^ (x - 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hfx] at hxC
  have hxderiv : (deriv (series p x) t).re = (x : ℝ) * y ^ (x - 1) * d := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using congrArg Complex.re hxC
  have hxsum : (series p x t).re = y ^ x := by
    rw [series_eq_zpow p hp x t (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htb.le), hs1,
      ← Complex.ofReal_zpow, Complex.ofReal_re]
  have hs := difference_hasSum p hp x hx t (by rw [abs_of_pos ht]; exact htb)
  rw [hxsum, hxderiv] at hs
  have hvalue : (2 : ℝ) ^ ((n : ℤ) - 2) *
      (y ^ x + ((p : ℝ) - 2) / x * t * ((x : ℝ) * y ^ (x - 1) * d)) =
      (α - 1) / D * α ^ ((n : ℤ) - 1) := by
    have hcancel : ((p : ℝ) - 2) / x * t * ((x : ℝ) * y ^ (x - 1) * d) =
        ((p : ℝ) - 2) * y ^ (x - 1) * (t * d) := by field_simp
    rw [hcancel, htd]
    have hx1 : x - 1 = -(n : ℤ) := by dsimp [x]; ring
    rw [hx1, zpow_neg, zpow_natCast]
    dsimp [x]
    rw [zpow_sub₀ hy.ne', zpow_one, zpow_natCast,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      zpow_sub₀ hα.ne', zpow_natCast, zpow_one]
    norm_num
    dsimp [y, p]
    rw [div_pow]
    field_simp [hD]
    dsimp [D]
    push_cast
    ring
  have hscaled := hs.mul_left ((2 : ℝ) ^ ((n : ℤ) - 2))
  rw [hvalue] at hscaled
  convert hscaled using 1
  funext ℓ
  have htop : ((p * ℓ : ℕ) : ℤ) + x - 1 = ((k + 1) * ℓ : ℕ) - (n : ℤ) := by
    dsimp [p, x]
    ring
  rw [htop]
  have htℓ : t ^ ℓ = 1 / (2 : ℝ) ^ ((k + 1) * ℓ) := by
    dsimp [t, p]
    rw [← pow_mul, one_div_pow]
  rw [htℓ]
  ring

end

end MetaMathlibExt
