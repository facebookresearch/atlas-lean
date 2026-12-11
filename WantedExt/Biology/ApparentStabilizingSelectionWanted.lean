/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Domains.Biology.PopulationGenetics.Classical.StationaryCumulants
public import Domains.Biology.PopulationGenetics.Classical.GeneticVariance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace WantedExt.Biology.ApparentStabilizingSelectionWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StationaryCumulantsWanted
open WantedExt.Biology.GeneticVarianceWanted
open scoped BigOperators NNReal ENNReal Topology

abbrev Individual := ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ

noncomputable def individualLaw (F : Measure (ℝ × ℝ)) (V_E : ℝ≥0) : Measure Individual :=
  (F.prod F).prod (gaussianReal 0 V_E)

def phenotype (p : Individual) : ℝ := p.1.1.2 + p.1.2.2 + p.2

def logFitness (p : Individual) : ℝ := -(p.1.1.1 + p.1.2.1)

noncomputable def phenotypicVariance (F : Measure (ℝ × ℝ)) (V_E : ℝ≥0) : ℝ :=
  variance phenotype (individualLaw F V_E)

noncomputable def apparentGradient (F : Measure (ℝ × ℝ)) (V_E : ℝ≥0) : ℝ :=
  phenotypicVariance F V_E *
    (covariance logFitness (fun p => phenotype p ^ 2) (individualLaw F V_E) /
      variance (fun p => phenotype p ^ 2) (individualLaw F V_E))

noncomputable def stabilizingWidth (F : Measure (ℝ × ℝ)) (V_E : ℝ≥0) : ℝ :=
  -phenotypicVariance F V_E / (2 * apparentGradient F V_E)

/-- **Lower bound on the width of apparent stabilizing selection under pure pleiotropy.**
Let `m` be a symmetric mutation-effect probability law with `X > 0`, and `ν = nμ > 0`.
The symmetric stationary haplotype law `F`, supported on `X ≥ 0`, is specified by
`M_F(u,v) = exp(ν * ∑ᵢ (M_m(u-i,v) - M_m(-i,0)))` on an open neighbourhood of zero.
Both laws have finite exponential moments there; the age sum is summable, and the
persistence-weighted moments and cumulant interchanges of orders `(0,2)`, `(0,4)`
and `(1,2)` are assumed. These conditions make all displayed moments finite.

Under `(F × F) × N(0,V_E)`, the phenotype is `P = Z + Z' + E` and log-fitness is
`-(X + X')`. Write `κ` for the actual mixed derivatives of the stationary CGF,
`V_P = Var(P)`, `γ̃ = V_P * Cov(logFitness,P²) / Var(P²)` and
`V_s = -V_P / (2γ̃)`. If `V'_m = 2ν E_m[X Z²/S] > 0`, where `S = 1-exp(-X)`, then
`V_G = 2κ₀₂`, `V_P = V_G + V_E`, `V'_m = 2κ₁₂`, and
`V_s = (4κ₀₂² + κ₀₄ + V_E(V_E + 4κ₀₂)) / (2κ₁₂)
     = (V_P² + ν E_m[Z⁴/S]) / V'_m`.
Consequently `V_s ≥ V_P²/V'_m` and `V_s/V_P ≥ V_P/V'_m ≥ V_E/V'_m`.

For a precise small-effect surrogate, if `0 < X ≤ δ` almost surely, then
`A = 2ν E_m[Z²] < V'_m ≤ exp(δ) A`. For `V_m > 0` with `A ≤ 4V_m`, the usual
width and relative-width lower bounds hold with factor `exp(-δ)`; when `V_E > 0`
the relative-width bound is also `exp(-δ) * (4V_m/V_E)⁻¹ / (1-h²)`,
where `h² = V_G/V_P`. If `V_m/V_E < 10⁻²`, this gives
`V_s/V_P > 25 exp(-δ)` and `γ̃ > -exp(δ)/50`.
Under the additional hypothesis `V'_m ≤ 4V_m`, the bounds hold without the error
factor, including `V_s/V_P > 25` and `γ̃ > -1/50` under the same numerical condition.

The dominance convention is `Z = d a`, `0 ≤ d ≤ 1`, and `V_m = (ν/2) E_m[a²]`
with a finite second moment; it gives `A ≤ 4V_m`. It does not bound `V'_m` by
`4V_m`: the ratio of the fourth-cumulant term to `V_P²` tends to zero as `V_E → ∞`.
If `X` is a positive constant and `A = 4V_m`, then `V'_m > 4V_m`, and
`V_s < V_P²/(4V_m)` for every sufficiently large environmental variance.

The numerator corrects the extra `V_E²` in the source's A21–A25 relative to its A20;
A24 bounds the small-effect surrogate, rather than `V'_m`. Thus the corrected
small-effect numerical constant is 25, rather than 50.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on
quantitative traits", Philosophical Transactions of the Royal Society B 360 (2005),
1411–1425, Section 3(c), equations 3.3–3.4, Appendix A(b), equations A19–A25,
https://doi.org/10.1098/rstb.2005.1667. -/
theorem_wanted apparent_stabilizing_selection_width_pure_pleiotropy
    (m F : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] [IsProbabilityMeasure F]
    (ν : ℝ≥0) (hν : 0 < ν)
    (hmutation_pos : ∀ᵐ p ∂m, 0 < p.1)
    (hmutation_symmetric : m.map (fun p => (p.1, -p.2)) = m)
    (hstationary_nonneg : ∀ᵐ p ∂F, 0 ≤ p.1)
    (hstationary_symmetric : F.map (fun p => (p.1, -p.2)) = F)
    (D : Set (ℝ × ℝ)) (hDopen : IsOpen D) (hDzero : (0, 0) ∈ D)
    (hmutation_integrable : ∀ p ∈ D,
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) m)
    (hstationary_integrable : ∀ p ∈ D,
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) F)
    (hsummable : ∀ p ∈ D, Summable (fun i : ℕ => mutationMGFTerm m i p.1 p.2))
    (hstationary_mgf : ∀ p ∈ D, jointMGF F p.1 p.2 =
      Real.exp ((ν : ℝ) * ∑' i : ℕ, mutationMGFTerm m i p.1 p.2))
    (hmoments : ∀ a b : ℕ, (a, b) ∈ ({(0, 2), (0, 4), (1, 2)} : Set (ℕ × ℕ)) →
      Integrable (fun p => p.1 ^ a * p.2 ^ b / selectionCoefficient p) m)
    (hinterchanges : ∀ a b : ℕ, (a, b) ∈ ({(0, 2), (0, 4), (1, 2)} : Set (ℕ × ℕ)) →
      HasCumulantInterchanges m a b)
    (hselection : 0 < 2 * (ν : ℝ) *
      ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m)
    (V_E : ℝ≥0) :
    let κ := fun a b => mixedDerivativeAtZero
      (fun u v => cgf (fun p => u * p.1 + v * p.2) F 1) a b
    let V_P := phenotypicVariance F V_E
    let V_s := stabilizingWidth F V_E
    let γ := apparentGradient F V_E
    let V'_m := 2 * (ν : ℝ) * ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m
    let A := 2 * (ν : ℝ) * ∫ p, p.2 ^ 2 ∂m
    let C := (ν : ℝ) * ∫ p, p.2 ^ 4 / selectionCoefficient p ∂m
    (κ 0 2 = (ν : ℝ) * ∫ p, p.2 ^ 2 / selectionCoefficient p ∂m) ∧
    κ 0 4 = C ∧ V'_m = 2 * κ 1 2 ∧
    diploidVariance F = ENNReal.ofReal (2 * κ 0 2) ∧
    V_P = 2 * κ 0 2 + (V_E : ℝ) ∧ 0 < V_P ∧
    covariance logFitness (fun p => phenotype p ^ 2) (individualLaw F V_E) =
      -2 * κ 1 2 ∧
    variance (fun p => phenotype p ^ 2) (individualLaw F V_E) = 2 * (κ 0 4 + V_P ^ 2) ∧
    γ = -(V_P * V'_m) / (2 * (V_P ^ 2 + C)) ∧ γ < 0 ∧ 0 < V_s ∧
    V_s = (4 * (κ 0 2) ^ 2 + κ 0 4 + (V_E : ℝ) * ((V_E : ℝ) + 4 * κ 0 2)) /
      (2 * κ 1 2) ∧
    V_s = (V_P ^ 2 + C) / V'_m ∧
    V_P ^ 2 / V'_m ≤ V_s ∧ V_P / V'_m ≤ V_s / V_P ∧ (V_E : ℝ) / V'_m ≤ V_P / V'_m ∧
    (∀ᵐ p ∂m, 0 < selectionCoefficient p ∧ selectionCoefficient p < p.1) ∧
    0 < A ∧ A < V'_m ∧
    (∀ δ : ℝ, 0 < δ → (∀ᵐ p ∂m, p.1 ≤ δ) → V'_m ≤ Real.exp δ * A) ∧
    Filter.Tendsto (fun W : ℝ≥0 => C / phenotypicVariance F W ^ 2)
      Filter.atTop (𝓝 0) ∧
    (∀ (a d : (ℝ × ℝ) → ℝ), Measurable a → Measurable d →
      Integrable (fun p => a p ^ 2) m →
      (∀ᵐ p ∂m, 0 ≤ d p ∧ d p ≤ 1 ∧ p.2 = d p * a p) →
      A ≤ 4 * ((ν : ℝ) / 2 * ∫ p, a p ^ 2 ∂m)) ∧
    (∀ V_m : ℝ, 0 < V_m → A ≤ 4 * V_m →
      (∀ δ : ℝ, 0 < δ → (∀ᵐ p ∂m, p.1 ≤ δ) →
        Real.exp (-δ) * V_P ^ 2 / (4 * V_m) ≤ V_s ∧
        Real.exp (-δ) * V_P / (4 * V_m) ≤ V_s / V_P ∧
        Real.exp (-δ) * (V_E : ℝ) / (4 * V_m) ≤ Real.exp (-δ) * V_P / (4 * V_m) ∧
        (0 < V_E →
          Real.exp (-δ) * (4 * V_m / (V_E : ℝ))⁻¹ / (1 - 2 * κ 0 2 / V_P) ≤ V_s / V_P ∧
          (V_m / (V_E : ℝ) < (1 : ℝ) / 100 →
            25 * Real.exp (-δ) < V_s / V_P ∧ -Real.exp δ / 50 < γ))) ∧
      (V'_m ≤ 4 * V_m →
        V_P ^ 2 / (4 * V_m) ≤ V_s ∧ V_P / (4 * V_m) ≤ V_s / V_P ∧
        (V_E : ℝ) / (4 * V_m) ≤ V_P / (4 * V_m) ∧
        (0 < V_E →
          (4 * V_m / (V_E : ℝ))⁻¹ / (1 - 2 * κ 0 2 / V_P) ≤ V_s / V_P ∧
          (V_m / (V_E : ℝ) < (1 : ℝ) / 100 →
            25 < V_s / V_P ∧ -(1 : ℝ) / 50 < γ))) ∧
      (∀ x : ℝ, 0 < x → (∀ᵐ p ∂m, p.1 = x) → A = 4 * V_m →
        4 * V_m < V'_m ∧
        ∃ T : ℝ, ∀ W : ℝ≥0, T < (W : ℝ) →
          stabilizingWidth F W < phenotypicVariance F W ^ 2 / (4 * V_m)))

end WantedExt.Biology.ApparentStabilizingSelectionWanted
