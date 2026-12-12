/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CramerUpperBound
public import MathlibExt.Probability.Distributions.ChiSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Relative deviations of empirical Gaussian second moments -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Real
open MathlibExt.Probability.CramerUpperBound

/-- For `s>0`, `k>0` and measurable independent random variables `X i`, each distributed
as the square of a standard normal under a probability measure `μ`, bound the tail of their
empirical mean `A` on the far side of `s` from `1`: `P((s−1)(A−s) ≥ 0)` is at most
`exp(-k (s−1−log s)/2)`. This includes both tails and gives `1` at `s=1`.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
Proposition 1, (11) (arXiv:1109.4668); the optimized Chernoff bound is derived here. -/
theorem empirical_gaussian_square_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hX : ∀ i, IdentDistrib (X i) (fun x : ℝ => x ^ 2) μ (gaussianReal 0 1))
    {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | 0 ≤ (s - 1) * ((k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, X i ω) - s)} ≤
      exp (-(k : ℝ) * ((s - 1 - log s) / 2)) := by
  let t := (s - 1) / (2 * s)
  have hden : 0 < 2 * s := by positivity
  have ht : t < 1 / 2 := (div_lt_iff₀ hden).2 (by linarith)
  have hInt : Integrable (fun ω => exp (t * X 0 ω)) μ :=
    ((hX 0).comp (show Measurable (fun z : ℝ => exp (t * z)) by fun_prop)).integrable_iff.2
      (integrable_exp_mul_sq_stdGaussian ht)
  have hcg : log (mgf (X 0) μ t) = log s / 2 := by
    rw [mgf_congr_of_identDistrib _ _ (hX 0), mgf_sq_stdGaussian]
    have hsub : 1 - 2 * t = s⁻¹ := by dsimp [t]; field_simp; ring
    rw [hsub, Real.log_inv, Real.log_sqrt (inv_nonneg.mpr hs.le), Real.log_inv]
    ring
  apply measure_empiricalMean_le_of_threshold hm hi (fun i => (hX i).trans (hX 0).symm) hInt hk
  intro ω hω
  let A := (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω
  change 0 ≤ (s - 1) * (A - s) at hω
  change _ ≤ t * A - _
  rw [hcg]
  have hgap : 0 ≤ t * (A - s) := by
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    exact div_nonneg hω hden.le
  have hts : t * s = (s - 1) / 2 := by dsimp [t]; field_simp
  nlinarith

/-- The Gaussian-square tail rate `(s−1−log s)/2` is strictly positive for every `s>0`
other than `1`. Thus either nontrivial relative deviation has an exponentially small tail.

Sources: Mossel, Roch and Sly, Proposition 1, (11) (arXiv:1109.4668); derived here. -/
theorem gaussian_square_rate_pos {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) :
    0 < (s - 1 - log s) / 2 := by linarith [Real.log_lt_sub_one_of_pos hs hne]

end ProbabilityTheory
