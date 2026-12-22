/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attenuation of genetic correlation estimated from GWAS summary statistics

Zhao and Zhu show that cross-trait polygenic-risk-score estimators of genetic correlation built from
marginal GWAS summary statistics are attenuated. In the `0 < a < 1` branch of their published
Theorem 1, under its model conditions, with `p` SNPs, discovery size `n₁` and heritabilities `h²_α`,
`h²_η` (`h_η = √h²_η`), the estimator `G_{αη}` equals `√(n₁/(n₁ + p/h²_α)) · h_η · φ_{αη}` plus an
additive `o_p(1)` error. Rescaling by the inverse factor keeps the error `o_p(1)` when that
correction factor stays bounded: the source's ratio conditions give this with fixed positive
heritabilities (or heritabilities bounded away from zero), as in `corrFactor_le_of_power`, but not
for arbitrary varying heritabilities (for `p = n₁`, `h²_α = 1/2`, `h²_η = 1/n₁` the factor is
`√(3 n₁)`, and an error `1/√n₁ → 0` becomes `√3` after rescaling).

This module formalizes the deterministic part of that argument:

* `attenuation n p h² = √(n/(n + p/h²))`, with `attenuation_pos`, `attenuation_le_one`,
  `attenuation_lt_one` and `attenuation_antitone` (it decreases in `p`; `p = 0` is an algebraic
  endpoint, not a usable score with no SNPs), and `expansion_eq`
  (the printed bias expansion `φ + (A h_η − 1) φ` is `A h_η φ`).
* `corrFactor n₁ p h²_α h²_η = √((n₁ + p/h²_α)/(n₁ h²_η))` and `corrFactor_mul`: the factor exactly
  inverts the attenuation, `A · h_η · F = 1`, so the corrected estimator is `φ + e · F` for an
  additive error `e`.
* `corrected_tendsto`: if the additive error tends to `0` and the factors stay bounded, the
  corrected estimator tends to `φ` — the reason the source's additive `o_p(1)` error survives the
  rescaling.
* `corrFactor_le_of_power`: under `p = c n₁^b` with `b ≤ 1` and `n₁ ≥ 1` the factor is bounded by
  `√((1 + c/h²_α)/h²_η)`.
* The two-trait factor: `corrFactor2` and `corrFactor2_mul` (the two-trait attenuation is the
  product of two `attenuation`s).

The probabilistic statements — the random-matrix expansions of `G_{αη}`, `G_{αβ}` and `φ̂_{αβ}`, the
collapse regimes `a ≥ 1`, and the in-probability consistency — are not formalized here and are not
stated as theorems.

## References

* B. Zhao and H. Zhu, "On genetic correlation estimation with summary statistics from genome-wide
  association studies", Journal of the American Statistical Association 117 (2022), §2.1.1–2.1.3
  (heritabilities, effect assumptions and score estimators) and §2.2, "Asymptotic Bias and
  Correction" (Theorems 1–3, with additive `o_p(1)` errors, and the consistent estimators after
  Theorems 1 and 2). The earlier arXiv:1903.01301v1 prints multiplicative errors; the published
  edition controls.
-/

open Real Filter Topology

namespace Domains.Biology.StatisticalGenetics.SummaryGeneticCorrelationAttenuation

/-- The attenuation factor `√(n/(n + p/h²))` of a marginal-summary-statistic polygenic score built
from `p` SNPs with discovery size `n` and heritability `h²`.

Source: B. Zhao and H. Zhu, "On genetic correlation estimation with summary statistics from
genome-wide association studies", Journal of the American Statistical Association 117 (2022),
§2.2, Theorem 1 (the factor `√(n₁/(n₁ + p/h²_α))`). -/
noncomputable def attenuation (n p h2 : ℝ) : ℝ := √(n / (n + p / h2))

/-- The attenuation factor is positive.

Derived here. -/
theorem attenuation_pos {n p h2 : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hh : 0 < h2) :
    0 < attenuation n p h2 := by
  unfold attenuation
  exact sqrt_pos.mpr (div_pos hn (by positivity))

/-- The attenuation factor is at most `1`.

Derived here. -/
theorem attenuation_le_one {n p h2 : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hh : 0 < h2) :
    attenuation n p h2 ≤ 1 := by
  unfold attenuation
  rw [sqrt_le_one, div_le_one (by positivity)]
  linarith [div_nonneg hp hh.le]

/-- With at least one SNP (`p > 0`) the attenuation is strict.

Derived here. -/
theorem attenuation_lt_one {n p h2 : ℝ} (hn : 0 < n) (hp : 0 < p) (hh : 0 < h2) :
    attenuation n p h2 < 1 := by
  unfold attenuation
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith [div_pos hp hh]

/-- **More SNPs, more attenuation.** The factor decreases as `p` grows.

Derived here.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2,
Theorem 1 (the factor `√(n₁/(n₁ + p/h²_α))`). -/
theorem attenuation_antitone {n h2 : ℝ} (hn : 0 < n) (hh : 0 < h2) :
    AntitoneOn (fun p => attenuation n p h2) (Set.Ici 0) := by
  intro p hp q hq hpq
  have hp' : 0 ≤ p := hp
  have hc : 0 < n + p / h2 := by positivity
  unfold attenuation
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_left hn.le hc
  have := div_le_div_of_nonneg_right hpq hh.le
  linarith

/-- The printed expansion `φ + (A h_η − 1) φ` equals the leading term `A h_η φ`.

Derived here.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2,
Theorem 1 (`G_{αη} = φ_{αη} + (√(n₁/(n₁ + p/h²_α)) h_η − 1) φ_{αη} + o_p(1)`). -/
theorem expansion_eq (A hη φ : ℝ) : φ + (A * hη - 1) * φ = A * hη * φ := by ring

/-- The bias-correction factor `√((n₁ + p/h²_α)/(n₁ h²_η))`.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2
(the consistent estimator `G^A_{αη} = G_{αη} √((n₁ + p/h²_α)/(n₁ h²_η))` after Theorem 1). -/
noncomputable def corrFactor (n1 p h2a h2e : ℝ) : ℝ := √((n1 + p / h2a) / (n1 * h2e))

/-- **The correction inverts the attenuation.** `A · h_η · F = 1` with `h_η = √h²_η`.

Derived here. -/
theorem corrFactor_mul {n1 p h2a h2e : ℝ} (hn : 0 < n1) (hp : 0 ≤ p) (ha : 0 < h2a)
    (he : 0 < h2e) : attenuation n1 p h2a * √h2e * corrFactor n1 p h2a h2e = 1 := by
  unfold attenuation corrFactor
  have h1 : 0 < n1 + p / h2a := by positivity
  rw [← sqrt_mul (div_nonneg hn.le h1.le), ← sqrt_mul (by positivity)]
  rw [show n1 / (n1 + p / h2a) * h2e * ((n1 + p / h2a) / (n1 * h2e)) = 1 by field_simp]
  exact sqrt_one

/-- **The corrected estimator.** For an estimator `G = A h_η φ + e` with additive error `e`, the
corrected estimator is `G F = φ + e F`.

Derived here.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2
(the consistent estimator after Theorem 1, with the additive error of the published version). -/
theorem corrected_eq {n1 p h2a h2e : ℝ} (hn : 0 < n1) (hp : 0 ≤ p) (ha : 0 < h2a)
    (he : 0 < h2e) (φ e : ℝ) :
    (attenuation n1 p h2a * √h2e * φ + e) * corrFactor n1 p h2a h2e =
      φ + e * corrFactor n1 p h2a h2e := by
  have h := corrFactor_mul hn hp ha he
  linear_combination φ * h

/-- **Consistency after correction.** Along any sequence of designs, if the additive error of
`G = A h_η φ + e` tends to `0` and the correction factors stay bounded, the corrected estimator
`G F` tends to `φ`. Boundedness of `F` is a genuine hypothesis: with heritabilities allowed to
vary toward zero, the ratio conditions alone do not bound it.

Derived here: `G F = φ + e F` and `|e F| ≤ C |e|`.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2
(the consistent estimator of `φ_{αη}` after Theorem 1: with fixed positive heritabilities the ratio
conditions keep the factor bounded, so the additive `o_p(1)` error stays `o_p(1)`). -/
theorem corrected_tendsto {n1 p e : ℕ → ℝ} {h2a h2e C : ℝ} (hn : ∀ k, 0 < n1 k)
    (hp : ∀ k, 0 ≤ p k) (ha : 0 < h2a) (he : 0 < h2e) (φ : ℝ)
    (hC : ∀ k, corrFactor (n1 k) (p k) h2a h2e ≤ C) (he0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => (attenuation (n1 k) (p k) h2a * √h2e * φ + e k) *
      corrFactor (n1 k) (p k) h2a h2e) atTop (𝓝 φ) := by
  have hF0 : ∀ k, 0 ≤ corrFactor (n1 k) (p k) h2a h2e := fun k => sqrt_nonneg _
  have h1 : Tendsto (fun k => e k * corrFactor (n1 k) (p k) h2a h2e) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k => C * |e k|)
    · intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 k)]
      nlinarith [abs_nonneg (e k), hC k, hF0 k]
    · have := (he0.abs).const_mul C
      simpa using this
  have h2 := (tendsto_const_nhds (x := φ)).add h1
  rw [add_zero] at h2
  exact h2.congr fun k => (corrected_eq (hn k) (hp k) ha he φ (e k)).symm

/-- **A bounded factor under `p = c n₁^b`, `b ≤ 1`.** For `n₁ ≥ 1`, `c ≥ 0` and `b ≤ 1`,
`F ≤ √((1 + c/h²_α)/h²_η)`.

Derived here.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2
(consistency of `G^A_{αη}` when `p = c n₁^b` with `b ∈ (0, 1]`). -/
theorem corrFactor_le_of_power {n1 c b h2a h2e : ℝ} (hn : 1 ≤ n1) (hc : 0 ≤ c) (hb : b ≤ 1)
    (ha : 0 < h2a) (he : 0 < h2e) :
    corrFactor n1 (c * n1 ^ b) h2a h2e ≤ √((1 + c / h2a) / h2e) := by
  unfold corrFactor
  apply sqrt_le_sqrt
  have hpow : n1 ^ b ≤ n1 := by simpa using Real.rpow_le_rpow_of_exponent_le hn hb
  have key : c * n1 ^ b / h2a ≤ c * n1 / h2a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) ha.le
  have hn0 : 0 < n1 := by linarith
  rw [div_le_div_iff₀ (by positivity) he]
  have e1 : (1 + c / h2a) * (n1 * h2e) = n1 * h2e + c * n1 / h2a * h2e := by ring
  have e2 : (n1 + c * n1 ^ b / h2a) * h2e = n1 * h2e + c * n1 ^ b / h2a * h2e := by ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_right key he.le]

/-- The two-trait correction factor `√((n₁ + p/h²_α)(n₂ + p/h²_β)/(n₁ n₂))`.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2
(the consistent estimator `G^A_{αβ}` after Theorem 2). -/
noncomputable def corrFactor2 (n1 n2 p h2a h2b : ℝ) : ℝ :=
  √((n1 + p / h2a) * (n2 + p / h2b) / (n1 * n2))

/-- **The two-trait correction inverts both attenuations.**
`√(n₁/(n₁ + p/h²_α)) · √(n₂/(n₂ + p/h²_β)) · F₂ = 1`.

Derived here.

Source: B. Zhao and H. Zhu, Journal of the American Statistical Association 117 (2022), §2.2,
Theorem 2 (the factor `√(n₁/(n₁ + p/h²_α) · n₂/(n₂ + p/h²_β))`). -/
theorem corrFactor2_mul {n1 n2 p h2a h2b : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2) (hp : 0 ≤ p)
    (ha : 0 < h2a) (hb : 0 < h2b) :
    attenuation n1 p h2a * attenuation n2 p h2b * corrFactor2 n1 n2 p h2a h2b = 1 := by
  unfold attenuation corrFactor2
  have h1 : 0 < n1 + p / h2a := by positivity
  have h2 : 0 < n2 + p / h2b := by positivity
  rw [← sqrt_mul (div_nonneg hn1.le h1.le), ← sqrt_mul (by positivity)]
  rw [show n1 / (n1 + p / h2a) * (n2 / (n2 + p / h2b)) *
      ((n1 + p / h2a) * (n2 + p / h2b) / (n1 * n2)) = 1 by field_simp]
  exact sqrt_one

end Domains.Biology.StatisticalGenetics.SummaryGeneticCorrelationAttenuation
