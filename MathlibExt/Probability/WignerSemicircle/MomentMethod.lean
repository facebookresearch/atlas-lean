/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import MathlibExt.Probability.Distributions.Semicircle

/-!
# The method of moments for the semicircle law

If the moments of probability measures `ν_n` on `ℝ` converge to those of the semicircle law `σ`,
then `∫ f dν_n → ∫ f dσ` for every bounded continuous `f`: approximate `f` on `[-3, 3]` by a
polynomial (Weierstrass) and bound the mass outside `[-3, 3]` by the even moments, whose limits
are the Catalan numbers `C_k ≤ 4ᵏ` (Anderson, Guionnet and Zeitouni, *An Introduction to Random
Matrices*, Lemma 2.1.5 and the proof of Theorem 2.1.1; Tao, *Topics in Random Matrix Theory*,
§2.2.3). Also: for probability measures on `ℝ`, convergence of the integrals of every bounded
Lipschitz function implies convergence of the integrals of every bounded continuous function.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Topology NNReal

namespace MomentMethod

/-- A polynomial is integrable against a measure with integrable powers. -/
private lemma integrable_eval {μ : Measure ℝ} (hint : ∀ k, Integrable (fun x : ℝ => x ^ k) μ)
    (p : ℝ[X]) : Integrable (fun x => p.eval x) μ := by
  simp_rw [eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ => (hint i).const_mul (p.coeff i)

/-- The integral of a polynomial is the corresponding combination of moments. -/
private lemma integral_eval {μ : Measure ℝ} (hint : ∀ k, Integrable (fun x : ℝ => x ^ k) μ)
    (p : ℝ[X]) : ∫ x, p.eval x ∂μ =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ x, x ^ i ∂μ := by
  simp_rw [eval_eq_sum_range]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul (p.coeff i)]
  simp_rw [integral_const_mul]

/-- Off `(-1, 1)`, a polynomial of degree at most `2D` is bounded by a multiple of `x ^ (2D)`. -/
private lemma exists_abs_eval_le (p : ℝ[X]) {D : ℕ} (hD : p.natDegree ≤ 2 * D) :
    ∃ S, 0 ≤ S ∧ ∀ x : ℝ, 1 ≤ |x| → |p.eval x| ≤ S * x ^ (2 * D) := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|,
    Finset.sum_nonneg fun i _ => abs_nonneg _, fun x hx => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, ← (even_two_mul D).pow_abs]
  have hi' : i ≤ 2 * D := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hD
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (abs_nonneg _)

/-- For `|x| ≥ 3`, `x ^ (2D) ≤ x ^ (2(D + l)) / 9 ^ l`. -/
private lemma pow_le_pow_div (D l : ℕ) {x : ℝ} (hx : 3 ≤ |x|) :
    x ^ (2 * D) ≤ x ^ (2 * (D + l)) / 9 ^ l := by
  rw [le_div_iff₀ (by positivity), mul_add, pow_add, pow_mul x 2 l]
  have h9 : (9 : ℝ) ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h9 l)
    ((even_two_mul D).pow_nonneg x)

end MomentMethod

/-- **Method of moments for the semicircle law.** Let `ν_n` be probability measures on `ℝ` with
integrable powers whose moments converge to those of the semicircle distribution `σ`. Then
`∫ f dν_n → ∫ f dσ` for every bounded continuous `f : ℝ → ℝ`. -/
theorem tendsto_integral_semicircleReal_of_tendsto_moments {ν : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ν n)] (hint : ∀ n k, Integrable (fun x : ℝ => x ^ k) (ν n))
    (hmom : ∀ k : ℕ, Tendsto (fun n => ∫ x, x ^ k ∂ν n) atTop (𝓝 (∫ x, x ^ k ∂semicircleReal)))
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∃ M, ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂semicircleReal)) := by
  obtain ⟨M, hM⟩ := hfb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable f μ := fun μ _ =>
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  -- Approximate `f` by a polynomial on `[-3, 3]`.
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-3) 3 f hf.continuousOn (ε / 4) hδ
  obtain ⟨D, hD⟩ : ∃ D, p.natDegree ≤ 2 * D := ⟨p.natDegree, by omega⟩
  obtain ⟨S, hS0, hS⟩ := MomentMethod.exists_abs_eval_le p hD
  set K := M + S with hK
  have hK0 : 0 ≤ K := add_nonneg hM0 hS0
  have hc : 0 < 2 * (K + 1) * 4 ^ D :=
    mul_pos (mul_pos two_pos (by linarith)) (pow_pos (by norm_num) D)
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (4 / 9 : ℝ) ^ l < ε / 4 / (2 * (K + 1) * 4 ^ D) :=
    exists_pow_lt_of_lt_one (div_pos hδ hc) (by norm_num)
  have hK9 : 0 ≤ K / 9 ^ l := div_nonneg hK0 (by positivity)
  -- A pointwise bound on `|f - p|` valid on all of `ℝ`.
  have hpt : ∀ x, |f x - p.eval x| ≤ ε / 4 + K / 9 ^ l * x ^ (2 * (D + l)) := by
    intro x
    have h0 : 0 ≤ K / 9 ^ l * x ^ (2 * (D + l)) :=
      mul_nonneg hK9 ((even_two_mul _).pow_nonneg x)
    by_cases hx : |x| ≤ 3
    · have := hp x (abs_le.1 hx)
      rw [abs_sub_comm]
      linarith
    · rw [not_le] at hx
      have h1 : 1 ≤ |x| := by linarith
      have hx1 : 1 ≤ x ^ (2 * D) := by
        rw [← (even_two_mul D).pow_abs]; exact one_le_pow₀ h1
      have hfx0 : |f x| ≤ M := by rw [← Real.norm_eq_abs]; exact hM x
      have hfx : |f x| ≤ M * x ^ (2 * D) := hfx0.trans (le_mul_of_one_le_right hM0 hx1)
      have htail := MomentMethod.pow_le_pow_div D l hx.le
      calc |f x - p.eval x| ≤ |f x| + |p.eval x| := abs_sub _ _
        _ ≤ M * x ^ (2 * D) + S * x ^ (2 * D) := add_le_add hfx (hS x h1)
        _ = K * x ^ (2 * D) := by rw [hK]; ring
        _ ≤ K * (x ^ (2 * (D + l)) / 9 ^ l) := mul_le_mul_of_nonneg_left htail hK0
        _ = K / 9 ^ l * x ^ (2 * (D + l)) := by ring
        _ ≤ ε / 4 + K / 9 ^ l * x ^ (2 * (D + l)) := by linarith
  -- Integrated bound for the measures `ν n`.
  have hbd : ∀ n, |∫ x, f x ∂ν n - ∫ x, p.eval x ∂ν n| ≤
      ε / 4 + K / 9 ^ l * ∫ x, x ^ (2 * (D + l)) ∂ν n := by
    intro n
    have hpi := MomentMethod.integrable_eval (hint n) p
    rw [← integral_sub (hfint (ν n)) hpi]
    calc |∫ x, f x - p.eval x ∂ν n| ≤ ∫ x, |f x - p.eval x| ∂ν n := abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / 4 + K / 9 ^ l * x ^ (2 * (D + l))) ∂ν n :=
          integral_mono ((hfint (ν n)).sub hpi).abs
            ((integrable_const _).add ((hint n _).const_mul _)) hpt
      _ = ε / 4 + K / 9 ^ l * ∫ x, x ^ (2 * (D + l)) ∂ν n := by
          rw [integral_add (integrable_const _) ((hint n _).const_mul _), integral_const_mul]
          simp
  -- The semicircle law lives on `[-2, 2]`, where `p` is `ε / 4`-close to `f`.
  have hσbd : |∫ x, f x ∂semicircleReal - ∫ x, p.eval x ∂semicircleReal| ≤ ε / 4 := by
    rw [← integral_sub (hfint _) (MomentMethod.integrable_eval integrable_pow_semicircleReal p)]
    have hae : ∀ᵐ x ∂semicircleReal, x ∈ Set.Icc (-2 : ℝ) 2 := ae_iff.mpr semicircleReal_compl_Icc
    have := norm_integral_le_of_norm_le_const (μ := semicircleReal) (C := ε / 4)
      (f := fun x => f x - p.eval x) (by
        filter_upwards [hae] with x hx
        change ‖f x - p.eval x‖ ≤ ε / 4
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp x ⟨by linarith [hx.1], by linarith [hx.2]⟩).le)
    simpa using this
  -- Convergence of the integrals of `p`.
  have hpoly : Tendsto (fun n => ∫ x, p.eval x ∂ν n) atTop
      (𝓝 (∫ x, p.eval x ∂semicircleReal)) := by
    have : (fun n => ∫ x, p.eval x ∂ν n) = fun n =>
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ x, x ^ i ∂ν n :=
      funext fun n => MomentMethod.integral_eval (hint n) p
    rw [this, MomentMethod.integral_eval integrable_pow_semicircleReal p]
    exact tendsto_finsetSum _ fun i _ => (hmom i).const_mul _
  -- The `2(D + l)`-th moments are eventually below `4 ^ (D + l) + 1`.
  have hmomlim : ∫ x, x ^ (2 * (D + l)) ∂semicircleReal ≤ 4 ^ (D + l) := by
    rw [integral_pow_two_mul_semicircleReal]; exact_mod_cast catalan_le_four_pow _
  have hev1 : ∀ᶠ n in atTop, ∫ x, x ^ (2 * (D + l)) ∂ν n < 4 ^ (D + l) + 1 :=
    (hmom _).eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hev1, Metric.tendsto_nhds.1 hpoly (ε / 4) hδ] with n h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have hm0 : 0 ≤ ∫ x, x ^ (2 * (D + l)) ∂ν n :=
    integral_nonneg fun x => (even_two_mul _).pow_nonneg x
  have h4 : (1 : ℝ) ≤ 4 ^ (D + l) := one_le_pow₀ (by norm_num)
  have hl' := (lt_div_iff₀ hc).1 hl
  have heq : K / 9 ^ l * (2 * 4 ^ (D + l)) = (4 / 9 : ℝ) ^ l * (2 * K * 4 ^ D) := by
    rw [div_pow, pow_add]; field_simp
  have htail : K / 9 ^ l * ∫ x, x ^ (2 * (D + l)) ∂ν n < ε / 4 := by
    calc K / 9 ^ l * ∫ x, x ^ (2 * (D + l)) ∂ν n ≤ K / 9 ^ l * (2 * 4 ^ (D + l)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK9
      _ = (4 / 9 : ℝ) ^ l * (2 * K * 4 ^ D) := heq
      _ ≤ (4 / 9 : ℝ) ^ l * (2 * (K + 1) * 4 ^ D) :=
          mul_le_mul_of_nonneg_left (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) D])
            (by positivity)
      _ < ε / 4 := hl'
  have hb := hbd n
  rw [abs_le] at hb hσbd
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [hb.1, hb.2, hσbd.1, hσbd.2, h2.1, h2.2]

/-- **Bounded Lipschitz test functions suffice.** Let `ν_n` be probability measures on `ℝ` and
let `ν₀` be an arbitrary measure on `ℝ`. Suppose `∫ f dν_n → ∫ f dν₀` for every Lipschitz
`f : ℝ → ℝ` with `‖f x‖ ≤ M` for some `M` and all `x`. Convergence for the constant-one test
function forces `ν₀` to be a probability measure. Then `∫ f dν_n → ∫ f dν₀` for every
continuous `f : ℝ → ℝ` with `‖f x‖ ≤ M` for some `M` and all `x`. This is Mathlib's Portmanteau
characterization of weak convergence by bounded Lipschitz functions,
`MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`, specialized to probability measures
on `ℝ` and to boundedness in the form `‖f x‖ ≤ M`. -/
theorem tendsto_integral_of_forall_lipschitz {ν : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ν n)] {ν₀ : Measure ℝ}
    (h : ∀ f : ℝ → ℝ, (∃ M, ∀ x, ‖f x‖ ≤ M) → (∃ L, LipschitzWith L f) →
      Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)))
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∃ M, ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) := by
  have h₁ := h (fun _ => (1 : ℝ)) ⟨1, fun _ => by simp⟩ ⟨0, LipschitzWith.const 1⟩
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h₁
  letI : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_iff_real.mpr (tendsto_nhds_unique h₁ tendsto_const_nhds)
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨ν n, inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨ν₀, inferInstance⟩
  have hconv : Tendsto μs atTop (𝓝 μ) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro g ⟨C, hC⟩ hL
    refine h g ⟨‖g 0‖ + C, fun x => ?_⟩ hL
    have := hC x 0
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
  obtain ⟨M, hM⟩ := hfb
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM)

end MathlibExt.Probability.WignerSemicircle
