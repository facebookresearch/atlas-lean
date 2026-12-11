/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Translations of a peak on the real line

The profile keeps its height and width as its center escapes to infinity. It converges to zero
at each fixed point without admitting any uniformly convergent subsequence on the whole line.
-/

public section

open Filter Set Topology

namespace Real

/-- **A rational peak centered at a natural number.**
For $x\in\mathbb R$ and a natural number $n$, the translated peak is
$P_n(x)=1/(1+(x-n)^2)$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.2, p. 176; the sequence is indexed starting at zero here. -/
@[expose] noncomputable def translatedPeak (n : ℕ) (x : ℝ) : ℝ := (1 + (x - n) ^ 2)⁻¹

/-- **A common Lipschitz bound for translated rational peaks.**
Each real function $P_n(x)=1/(1+(x-n)^2)$ is $1$-Lipschitz on the whole real line.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.2, p. 176, asks for uniform equicontinuity; this Lipschitz bound is derived here. -/
theorem lipschitzWith_translatedPeak (n : ℕ) : LipschitzWith 1 (translatedPeak n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u : ℝ := x - n
  let v : ℝ := y - n
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  have he : translatedPeak n x - translatedPeak n y =
      (y - x) * (u + v) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
    change (1 + u ^ 2)⁻¹ - (1 + v ^ 2)⁻¹ = _
    field_simp
    dsimp [u, v]; ring
  have h : |u + v| ≤ (1 + u ^ 2) * (1 + v ^ 2) := by
    have hprod := mul_nonneg (sq_nonneg u) (sq_nonneg v)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (u + 1/2), sq_nonneg (v + 1/2),
      sq_nonneg (u - 1/2), sq_nonneg (v - 1/2)]
  simp only [Real.dist_eq, he, abs_div, abs_mul, abs_of_pos hu, abs_of_pos hv, NNReal.coe_one,
    one_mul, abs_sub_comm y x]
  exact (div_le_iff₀ (mul_pos hu hv)).mpr (mul_le_mul_of_nonneg_left h (abs_nonneg _))

private theorem peak_limit (x : ℝ) : Tendsto (fun n => translatedPeak n x) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + -x) atTop atTop :=
    tendsto_atTop_add_const_right _ (-x) tendsto_natCast_atTop_atTop
  have hs := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp ht
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) hs)
  apply h.congr
  intro n
  change (((n : ℝ) + -x)^2 + 1)⁻¹ = (1 + (x - n)^2)⁻¹
  congr 1
  ring

/-- **Bounded equicontinuous translated peaks need not converge uniformly along a subsequence.**
On $\mathbb R$ the sequence $P_n(x)=1/(1+(x-n)^2)$ takes values of absolute value at most one,
is uniformly equicontinuous and converges pointwise to zero. No subsequence converges uniformly
on $\mathbb R$ to any real-valued function. The domain is not compact.

Source: This counterexample is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.2,
p. 176. Uniform boundedness is requested; the bound $1$ is derived here from the formula. -/
theorem translatedPeak_arzelaAscoli_counterexample :
    (∀ n x, |translatedPeak n x| ≤ 1) ∧ UniformEquicontinuous translatedPeak ∧
    (∀ x, Tendsto (fun n => translatedPeak n x) atTop (𝓝 0)) ∧
    (¬ ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      TendstoUniformly (fun n => translatedPeak (φ n)) g atTop) ∧ ¬ IsCompact (univ : Set ℝ) := by
  refine ⟨?_, LipschitzWith.uniformEquicontinuous _ 1 lipschitzWith_translatedPeak, peak_limit, ?_,
    fun hc => not_bddAbove_univ hc.bddAbove⟩
  · intro n x
    unfold translatedPeak
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x - n)])
  · rintro ⟨φ, g, hφ, hu⟩
    have hg (x : ℝ) : g x = 0 := tendsto_nhds_unique (hu.tendsto_at x)
      ((peak_limit x).comp hφ.tendsto_atTop)
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one).exists
    have h := hn (φ n : ℝ)
    simp [translatedPeak, hg] at h

end Real
