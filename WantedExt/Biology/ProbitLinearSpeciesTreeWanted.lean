/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Probit-linear error rate of three-species tree estimation -/

@[expose] public section

namespace WantedExt.Biology.ProbitLinearSpeciesTreeWanted

open Asymptotics Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology

/-- The finite-sample normal proxy from Zhu and Yang, Theorem 1(a), Eq. (6). For `m > 0` loci,
`delta` is the true-tree mean score minus the common mean of the alternative scores, and `S` is
the per-locus covariance matrix. Indices `0`, `1` and `2` denote the true tree and the two
alternatives, with equal alternative variances and equal covariances with the true tree. Write
`v = S 0 0 - 2 * S 0 1 + S 1 1` and `u = (S 1 1 - S 1 2) / π`. The proxy is the standard
normal cdf at `(-delta * √m + √u) / √(v - u)`. This is a definition of the proxy, not a claim
on its accuracy for a finite sample. As a function of all inputs it uses Lean's conventions
that `sqrt x = 0` for `x ≤ 0` and division by zero is zero. The source uses it for finite-locus
calculations and specializes it to multinomial frequencies in Corollary 2, Eq. (8), and to
pooled site-pattern frequencies for independent-sites likelihood and concatenation in “ISML”.

Source: T. Zhu and Z. Yang, “Complexity of the Simplest Species Tree Problem”,
*Molecular Biology and Evolution* 38 (2021), 3993–4009,
https://doi.org/10.1093/molbev/msab009, Theorem 1(a), Corollary 2, and Appendix A(a). -/
noncomputable def momentMatchedErrorProxy (m : ℕ) (delta : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let v := S 0 0 - 2 * S 0 1 + S 1 1
  let u := (S 1 1 - S 1 2) / Real.pi
  cdf (gaussianReal 0 1) ((-delta * Real.sqrt m + Real.sqrt u) / Real.sqrt (v - u))

/-- **Probit-linear error rate of species-tree estimation.** Let `mu₁ > mu₂`. The true
score has mean `mu₁`, and the two alternative scores both have mean `mu₂`. The per-locus
covariance `S` is positive semidefinite, with equal alternative variances and equal covariances
between the true score and either alternative. Coordinates `0`, `1` and `2` represent the true
tree and the alternatives. At each positive locus count `m`, take the mean-score vector to be
exactly Gaussian with mean `(mu₁, mu₂, mu₂)` and covariance `S / m`. Let `zeta m` be the probability
that the true score is strictly below the larger of the other two scores. Write `Phi` for the
standard normal cdf and `probit` for its inverse on `(0, 1)` (`Function.invFun`, used only at
probabilities in its range when `m > 0`).

Set `v = S 0 0 - 2 * S 0 1 + S 1 1`, `s₂² = (S 1 1 - S 1 2) / 2`, `s₁² = v - s₂² > 0`,
where `s₁` and `s₂` are the nonnegative square roots, and `a = s₂ / s₁`. For all `m > 0`,
`h = (mu₁ - mu₂) √m / √v` is also `((mu₁ - mu₂) √m / s₁) / √(1 + a²)`, and
`Phi(-h) * (1 + 2 arctan(a) / π) ≤ zeta m < 2 * Phi(-h)`. In particular `-h ≤ probit (zeta m)`.
As `t → ∞`, `2 * Phi(-t) = Phi(-t + log(2)/t + r(t))` eventually for a remainder
`r(t) = o(1/t)`. The same remainder gives the eventual strict upper bound
`probit (zeta m) < -h + log(2)/h + r(h)`. Thus `probit (zeta m) / √m` tends to
`-(mu₁ - mu₂) / √v` as `m → ∞`. The source does not prove the case `s₂ = 0`: it restricts its
bounds to `a > 0` (Appendix A, after (A15)). When `s₂ = 0`, the alternative scores agree almost
surely and `zeta m = Phi(-h)`. The source also does not prove the limit of `probit (zeta m) / √m`;
its remark after Theorem 1 describes linear decline as suggested by the bounds. Values at `m = 0`
are immaterial to the limits.

These conclusions apply to the exact Gaussian law, not to general finite or asymptotic samples
of i.i.d. scores. The moment-matched approximation from Eq. (6) is the separate proxy
`momentMatchedErrorProxy`; it is not used in the bounds or the limit.

Source: T. Zhu and Z. Yang, “Complexity of the Simplest Species Tree Problem”,
*Molecular Biology and Evolution* 38 (2021), 3993–4009,
https://doi.org/10.1093/molbev/msab009, Theorem 1(b), Eq. (7) and the following remark;
Appendix A, Eqs. (A2), (A11)–(A16), and (A25). -/
public theorem_wanted probit_linear_species_tree_error_rate (mu₁ mu₂ : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (hMean : mu₂ < mu₁) (hS : S.PosSemidef)
    (hAltVar : S 1 1 = S 2 2) (hAltCov : S 0 1 = S 0 2)
    (hCentralVar : 0 < S 0 0 - 2 * S 0 1 + S 1 1 - (S 1 1 - S 1 2) / 2) :
    let delta := mu₁ - mu₂
    let v := S 0 0 - 2 * S 0 1 + S 1 1
    let s₂Sq := (S 1 1 - S 1 2) / 2
    let s₁ := Real.sqrt (v - s₂Sq)
    let a := Real.sqrt s₂Sq / s₁
    let h : ℕ → ℝ := fun m => delta * Real.sqrt m / Real.sqrt v
    let Phi := cdf (gaussianReal 0 1)
    let probit := Function.invFun Phi
    let mu : EuclideanSpace ℝ (Fin 3) := toLp 2 (fun i => if i = 0 then mu₁ else mu₂)
    let zeta : ℕ → ℝ := fun m =>
      (multivariateGaussian mu ((m : ℝ)⁻¹ • S)).real {z | z 0 < max (z 1) (z 2)}
    (∀ m : ℕ, 0 < m →
      h m = (delta * Real.sqrt m / s₁) / Real.sqrt (1 + a ^ 2) ∧
      Phi (-h m) * (1 + 2 / Real.pi * Real.arctan a) ≤ zeta m ∧
      zeta m < 2 * Phi (-h m) ∧ -h m ≤ probit (zeta m)) ∧
    (∃ r : ℝ → ℝ, r =o[atTop] (fun t => t⁻¹) ∧
      (∀ᶠ t in atTop, 2 * Phi (-t) = Phi (-t + Real.log 2 / t + r t)) ∧
      (∀ᶠ m in atTop, probit (zeta m) < -h m + Real.log 2 / h m + r (h m))) ∧
    Tendsto (fun m : ℕ => probit (zeta m) / Real.sqrt m) atTop (𝓝 (-delta / Real.sqrt v))

end WantedExt.Biology.ProbitLinearSpeciesTreeWanted
