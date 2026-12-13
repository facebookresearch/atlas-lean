/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Statistics.Longitudinal.GEE.Unbiasedness

/-!
# Generalized estimating equations for clustered data

For independent clusters of unequal sizes, with known inverse link `h` and variance function `v`,
`generalizedEstimatingEquations` gives the generalized estimating equations at one outcome: the
estimating function, which on the admissible parameter domain is `GEE.geeEstFun` of the clusters'
mean maps and plug-in working covariances, and its set of admissible zeros. On the admissible
domain, working independence gives the independence quasi-score, and singleton clusters give the
scalar quasi-likelihood equation. `pearsonResiduals` gives the Pearson residuals from which the
working correlation and scale are estimated.

## Implementation notes

On the admissible domain, a cluster with identity working correlation or a single observation has
the diagonal working covariance with entries `φ̂ v(μ)`, and at a diagonal working covariance the
estimating function is a sum of weighted residuals. Off the admissible domain the estimating
function is the same `GEE.geeEstFun` expression, which the type of the definition leaves
unconstrained there.

## References

* K.-Y. Liang and S. L. Zeger, "Longitudinal data analysis using generalized linear models",
  Biometrika 73 (1986), 13–22.
-/

@[expose] public section

namespace WantedExt.Biology.GeneralizedEstimatingEquationsWanted

open Matrix MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.Longitudinal
open scoped BigOperators

/-- For cluster `i` and observation `t`, the unscaled Pearson residual at `β` is
`(yᵢₜ − μᵢₜ(β)) / √(v(μᵢₜ(β)))`. It is zero when the variance factor is nonpositive, by the
real square-root and division conventions. -/
noncomputable def pearsonResiduals {K p : ℕ} (n : Fin K → ℕ)
    (μ : (i : Fin K) → (Fin p → ℝ) → Fin (n i) → ℝ) (v : ℝ → ℝ)
    (y : (i : Fin K) → Fin (n i) → ℝ) (β : Fin p → ℝ) :
    (i : Fin K) → Fin (n i) → ℝ :=
  fun i t => (y i t - μ i β t) / Real.sqrt (v (μ i β t))

/-- Generalized estimating equations for independent clusters with unequal cluster sizes,
known inverse link `h` and variance function `v`, and only specified marginal means and
variances. The wanted data are the estimating function and its set of solutions, allowing
an empty solution set. Working correlation and scale estimates are functions of the complete
array of Pearson residuals. The estimating function is `GEE.geeEstFun` of the clusters' mean maps
and plug-in working covariances, with Jacobians `GEE.meanJacobian`.
Working independence yields the ordinary GLM independence quasi-score, and singleton clusters
yield the scalar quasi-likelihood equation regardless of the working correlation parameter.

The equations are specified on the admissible parameter domain: marginal means are
differentiable, variance factors and estimated scale are positive, and working correlations
are positive definite. Admissibility records the regularity and nonsingularity needed
to interpret the displayed derivative and inverse covariance. Square-integrability makes
the two marginal moments finite; no joint response distribution is specified.
The definition does not use that the underlying measure is a probability measure, the
independence of the clusters, the square-integrability of the responses, the positivity of the
scale or the hypotheses on the marginal means and variances; the statement keeps them as part of
the model.

Source: K.-Y. Liang and S. L. Zeger, "Longitudinal data analysis using generalized linear
models", Biometrika 73 (1986), 13–22, https://doi.org/10.1093/biomet/73.1.13. -/
noncomputable def generalizedEstimatingEquations
    (K p q : ℕ) (n : Fin K → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (Y : (i : Fin K) → Ω → Fin (n i) → ℝ)
    (_hIndependent : iIndepFun Y P)
    (_hMoments : ∀ i t, MemLp (fun ω => Y i ω t) 2 P)
    (x : (i : Fin K) → Fin (n i) → Fin p → ℝ) (h v : ℝ → ℝ)
    (βstar : Fin p → ℝ) (φ : ℝ) (_hφ : 0 < φ)
    (_hMean : ∀ i t, ∫ ω, Y i ω t ∂P = h (dotProduct (x i t) βstar))
    (_hVariance : ∀ i t, variance (fun ω => Y i ω t) P =
      φ * v (h (dotProduct (x i t) βstar)))
    (R : (i : Fin K) → (Fin q → ℝ) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hCorrelationDiagonal : ∀ i α t, R i α t t = 1)
    (αEstimate : ((i : Fin K) → Fin (n i) → ℝ) → Fin q → ℝ)
    (φEstimate : ((i : Fin K) → Fin (n i) → ℝ) → ℝ)
    (ω : Ω) :
    let μ : (i : Fin K) → (Fin p → ℝ) → Fin (n i) → ℝ :=
      fun i β t => h (dotProduct (x i t) β)
    let residuals := pearsonResiduals n μ v (fun i => Y i ω)
    let αhat := fun β => αEstimate (residuals β)
    let φhat := fun β => φEstimate (residuals β)
    let A := fun i β => diagonal (fun t => v (μ i β t))
    let sqrtA := fun i β => diagonal (fun t => Real.sqrt (A i β t t))
    let V := fun i β => φhat β • (sqrtA i β * R i (αhat β) * sqrtA i β)
    let D := fun i β => GEE.meanJacobian (μ i) β
    let admissible := fun β =>
      (∀ i, DifferentiableAt ℝ (μ i) β) ∧
      (∀ i t, 0 < v (μ i β t)) ∧ 0 < φhat β ∧ (∀ i, (R i (αhat β)).PosDef)
    { gee : ((Fin p → ℝ) → Fin p → ℝ) × Set (Fin p → ℝ) //
      (∀ β, admissible β →
        gee.1 β = GEE.geeEstFun μ V (fun i => Y i ω) β) ∧
      (∀ βhat, βhat ∈ gee.2 ↔ admissible βhat ∧ gee.1 βhat = 0) ∧
      (∀ β, admissible β → (∀ i, R i (αhat β) = 1) → ∀ k,
        gee.1 β k = ∑ i, ∑ t,
          D i β t k * (Y i ω t - μ i β t) / (φhat β * v (μ i β t))) ∧
      (∀ β, admissible β → (∀ i, n i = 1) →
        ∀ (t₀ : (i : Fin K) → Fin (n i)) k,
          gee.1 β k = ∑ i,
            D i β (t₀ i) k * (Y i ω (t₀ i) - μ i β (t₀ i)) /
              (φhat β * v (μ i β (t₀ i)))) } := by
  intro μ residuals αhat φhat A sqrtA V D admissible
  -- At a working covariance that is diagonal with nonzero entries `d`, the estimating function
  -- is the sum of the Jacobian entries times the residuals divided by `d`.
  have hdiagFun : ∀ β (d : (i : Fin K) → Fin (n i) → ℝ), (∀ i, V i β = diagonal (d i)) →
      (∀ i t, d i t ≠ 0) → ∀ k, GEE.geeEstFun μ V (fun i => Y i ω) β k =
        ∑ i, ∑ t, D i β t k * (Y i ω t - μ i β t) / d i t := by
    intro β d hV hd k
    have hinv : ∀ i, (diagonal (d i))⁻¹ = diagonal (fun t => (d i t)⁻¹) := fun i =>
      inv_eq_left_inv (by
        rw [diagonal_mul_diagonal]
        convert diagonal_one with t
        exact inv_mul_cancel₀ (hd i t))
    simp only [GEE.geeEstFun, GEE.geeWeight, hV, hinv, Finset.sum_apply, mulVec, dotProduct,
      mul_diagonal, transpose_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    rw [div_eq_mul_inv]
    ring
  -- On the admissible domain, the working covariance of a cluster with identity working
  -- correlation or a single observation is diagonal with entries `φ̂ v(μ)`.
  have hdiag : ∀ β, admissible β → ∀ i, (R i (αhat β) = 1 ∨ n i = 1) →
      V i β = diagonal (fun t => φhat β * v (μ i β t)) := by
    rintro β ⟨-, hv, -, -⟩ i hR
    ext s t
    simp only [V, sqrtA, A, diagonal_apply]
    rcases hR with hR | hR
    · simp only [hR]
      by_cases hst : s = t
      · subst hst; simp [Real.mul_self_sqrt (hv i s).le]
      · simp [hst]
    · have : Subsingleton (Fin (n i)) := by rw [hR]; infer_instance
      have hst : s = t := Subsingleton.elim s t
      subst hst
      simp [hCorrelationDiagonal, Real.mul_self_sqrt (hv i s).le]
  have hne : ∀ β, admissible β → ∀ i t, φhat β * v (μ i β t) ≠ 0 := fun β hβ i t =>
    (mul_pos hβ.2.2.1 (hβ.2.1 i t)).ne'
  refine ⟨(fun β => GEE.geeEstFun μ V (fun i => Y i ω) β,
      {βhat | admissible βhat ∧ GEE.geeEstFun μ V (fun i => Y i ω) βhat = 0}),
    fun β _ => rfl, fun βhat => Iff.rfl, ?_, ?_⟩
  · intro β hβ hR k
    exact hdiagFun β _ (fun i => hdiag β hβ i (Or.inl (hR i))) (hne β hβ) k
  · intro β hβ hn t₀ k
    dsimp only
    rw [hdiagFun β _ (fun i => hdiag β hβ i (Or.inr (hn i))) (hne β hβ) k]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Subsingleton (Fin (n i)) := by rw [hn i]; infer_instance
    exact Fintype.sum_subsingleton _ (t₀ i)

end WantedExt.Biology.GeneralizedEstimatingEquationsWanted
