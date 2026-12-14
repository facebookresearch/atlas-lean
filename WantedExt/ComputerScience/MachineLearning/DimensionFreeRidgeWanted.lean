/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Dimension-free ridge regression

Cheng and Montanari show that the variance `V_X(λ)` and bias `B_X(λ)` of ridge regression with
`n` samples concentrate, with relative errors and constants that do not depend on the dimension,
around deterministic equivalents `V_n(λ)` and `B_n(λ)` defined through the effective
regularization `λ⋆(λ)`. This file states their Theorem 1 for features in `ℝ^d`, for every
finite `d`, with every implicit constant made explicit.

## References

[C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Assumption 1 and
Equations (5a), (5b), (7)–(9); §3.1, Equations (24)–(27) and Theorem 1)][cheng2025dimension]
-/

@[expose] public section

open MeasureTheory Matrix

namespace Cslib.MachineLearning.DimensionFreeRidge

variable {d : ℕ}

/-- **Sample covariance.** For `n` feature vectors `x₀, …, x_{n-1} ∈ ℝ^d`, the sample covariance is
`Σ̂ = Xᵀ X / n = (1/n) ∑ᵢ xᵢ xᵢᵀ`, where `X` is the `n × d` data matrix with rows `xᵢ`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, the data matrix and
Equations (5a), (5b))][cheng2025dimension]. -/
noncomputable def sampleCovariance (n : ℕ) (x : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)

/-- **Variance of ridge regression.** For a population covariance `Σ`, a noise level `τ`, a
regularization `λ` and feature vectors `x₀, …, x_{n-1}` with sample covariance `Σ̂`,
`V_X(λ) = (τ²/n) Tr(Σ Σ̂ (Σ̂ + λI)⁻²)`. This is the source's explicit form of the variance of the
ridge estimator given the data; the identification is not proved here.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Equation
(5a))][cheng2025dimension]. -/
noncomputable def ridgeVariance (n : ℕ) (Sig : Matrix (Fin d) (Fin d) ℝ) (τ lam : ℝ)
    (x : Fin n → Fin d → ℝ) : ℝ :=
  τ ^ 2 / n * trace (Sig * sampleCovariance n x * ((sampleCovariance n x + lam • 1)⁻¹) ^ 2)

/-- **Bias of ridge regression.** For a population covariance `Σ`, a signal `β`, a regularization
`λ` and feature vectors with sample covariance `Σ̂`, `B_X(λ) = λ² ⟨β, (Σ̂ + λI)⁻¹ Σ (Σ̂ + λI)⁻¹ β⟩`.
This is the source's explicit form of the bias of the ridge estimator given the data; the
identification is not proved here.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Equation
(5b))][cheng2025dimension]. -/
noncomputable def ridgeBias (n : ℕ) (Sig : Matrix (Fin d) (Fin d) ℝ) (β : Fin d → ℝ) (lam : ℝ)
    (x : Fin n → Fin d → ℝ) : ℝ :=
  lam ^ 2 *
    (β ⬝ᵥ (((sampleCovariance n x + lam • 1)⁻¹ * Sig * (sampleCovariance n x + lam • 1)⁻¹) *ᵥ β))

/-- **Effective regularization.** For a sample size `n`, a covariance `Σ` and a regularization
`λ`, the number `λ⋆` is an effective regularization if `λ⋆ > 0` and
`λ⋆ = λ + (λ⋆/n) Tr(Σ (Σ + λ⋆ I)⁻¹)`, that is, `n (1 - λ/λ⋆) = Tr(Σ (Σ + λ⋆ I)⁻¹)`. The source
defines `λ⋆(λ)` as the unique nonnegative solution; here a solution is a hypothesis.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Equation
(7))][cheng2025dimension]. -/
def IsEffectiveRegularization (n : ℕ) (Sig : Matrix (Fin d) (Fin d) ℝ) (lam lamStar : ℝ) : Prop :=
  0 < lamStar ∧ lamStar = lam + lamStar / n * trace (Sig * (Sig + lamStar • 1)⁻¹)

/-- **Effective variance.** For a sample size `n`, a covariance `Σ`, a noise level `τ` and an
effective regularization `λ⋆`,
`V_n(λ) = τ² Tr(Σ² (Σ + λ⋆ I)⁻²) / (n - Tr(Σ² (Σ + λ⋆ I)⁻²))`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Equation
(8))][cheng2025dimension]. -/
noncomputable def effectiveVariance (n : ℕ) (Sig : Matrix (Fin d) (Fin d) ℝ) (τ lamStar : ℝ) : ℝ :=
  τ ^ 2 * trace (Sig ^ 2 * ((Sig + lamStar • 1)⁻¹) ^ 2) /
    (n - trace (Sig ^ 2 * ((Sig + lamStar • 1)⁻¹) ^ 2))

/-- **Effective bias.** For a sample size `n`, a covariance `Σ`, a signal `β` and an effective
regularization `λ⋆`,
`B_n(λ) = λ⋆² ⟨β, (Σ + λ⋆ I)⁻² Σ β⟩ / (1 - n⁻¹ Tr(Σ² (Σ + λ⋆ I)⁻²))`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Equation
(9))][cheng2025dimension]. -/
noncomputable def effectiveBias (n : ℕ) (Sig : Matrix (Fin d) (Fin d) ℝ) (β : Fin d → ℝ)
    (lamStar : ℝ) : ℝ :=
  lamStar ^ 2 * (β ⬝ᵥ ((((Sig + lamStar • 1)⁻¹) ^ 2 * Sig) *ᵥ β)) /
    (1 - trace (Sig ^ 2 * ((Sig + lamStar • 1)⁻¹) ^ 2) / n)

/-- **Ordered eigenvalues of a covariance.** For a symmetric matrix `Σ` on `ℝ^d`, `σ_l` for
`1 ≤ l ≤ d` is its `l`-th largest eigenvalue, so `σ_1 ≥ σ_2 ≥ ⋯ ≥ σ_d`; `σ_l = 0` for `l > d`,
the convention for an operator of rank at most `d` (the value at `l = 0` is also set to `0` and is
not used by the source).

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Assumption 1, the
eigenvalues in non-increasing order)][cheng2025dimension]. -/
noncomputable def covEigenvalue {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.IsHermitian) (l : ℕ) :
    ℝ :=
  if h : 1 ≤ l ∧ l ≤ d then hSig.eigenvalues₀ ⟨l - 1, by simp only [Fintype.card_fin]; omega⟩
  else 0

/-- **Ratio of effective dimension to regularization.** For a sample size `n`, ordered eigenvalues
`σ`, a parameter `η`, an effective rank parameter `d_Σ` and a regularization `λ`,
`χ_n(λ) = 1 + σ_{⌊ηn⌋} d_Σ log²(d_Σ) / (n λ)`, with Mathlib's natural logarithm.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§3.1, Equation
(24))][cheng2025dimension]. -/
noncomputable def chi (n : ℕ) (σ : ℕ → ℝ) (η dSig lam : ℝ) : ℝ :=
  1 + σ ⌊η * n⌋₊ * dSig * Real.log dSig ^ 2 / (n * lam)

/-- **Ratio of regularization to effective regularization.** For a regularization `λ` and an
effective regularization `λ⋆`, `κ = min (λ/λ⋆) (1 - λ/λ⋆)`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§3.1, Equation
(25))][cheng2025dimension]. -/
noncomputable def kappa (lam lamStar : ℝ) : ℝ :=
  min (lam / lamStar) (1 - lam / lamStar)

/-- **Modified population resolvent.** For the square root `S = Σ^{1/2}` of a covariance, numbers
`ζ`, `μ` and a matrix `Q`, `R₀(ζ, μ; Q) = Tr(Σ^{1/2} Q Σ^{1/2} (ζ I + μ Σ)⁻¹)` with `Σ = S S`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§3.1, Equation
(26))][cheng2025dimension]. -/
noncomputable def modifiedResolvent (S : Matrix (Fin d) (Fin d) ℝ) (ζ μ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  trace (S * Q * S * (ζ • 1 + μ • (S * S))⁻¹)

/-- **Signal alignment ratio.** For the square root `S = Σ^{1/2}` of a covariance, a vector `θ` with
`β = Σ^{1/2} θ` and an effective regularization `λ⋆`,
`ρ(λ) = R₀(λ⋆, 1; θθᵀ/‖θ‖²) / R₀(λ⋆, 1; I)`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§3.1, Equation
(27))][cheng2025dimension]. -/
noncomputable def rho (S : Matrix (Fin d) (Fin d) ℝ) (θ : Fin d → ℝ) (lamStar : ℝ) : ℝ :=
  modifiedResolvent S lamStar 1 ((θ ⬝ᵥ θ)⁻¹ • vecMulVec θ θ) / modifiedResolvent S lamStar 1 1

/-- **Assumption 1 of Cheng and Montanari.** Let `z` have law `μ_z` on `ℝ^d` (with the Euclidean
norm), let `S` be symmetric positive semidefinite with `S S = Σ`, and let the features be
`x = S z = Σ^{1/2} z`. Let `θ, β ∈ ℝ^d`, `d_Σ`, `C_x > 0` and the sample size `n`. The assumption
holds if:

* the coordinates of `z` are square integrable, `E[x] = 0`, `E[x xᵀ] = Σ`, and `‖Σ‖ = σ_1 = 1`;
* `β = Σ^{1/2} θ` with `θ` in the range of `S`, so that `θ = Σ^{-1/2} β` and
  `‖β‖_{Σ⁻¹} = ‖θ‖` is finite;
* (I) `d_Σ ≥ n` and `∑_{l=k}^{d} σ_l ≤ d_Σ σ_k` for all `1 ≤ k ≤ min(n, d)`;
* (II) either (a) the coordinates of `z` are independent with mean `0`, variance `1` and
  sub-Gaussian norm `sup_{p ≥ 1} p^{-1/2} (E|z_j|^p)^{1/p} ≤ C_x`, or (b) for every convex
  `1`-Lipschitz `φ : ℝ^d → ℝ` and every `t > 0`, `P(|φ(z) - E φ(z)| ≥ t) ≤ 2 exp(-t²/C_x²)`.

The source also allows `d = ∞` (a trace-class `Σ` on `ℓ²`); here `d` is finite.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§2, Assumption
1)][cheng2025dimension]. -/
def Assumption1 (Cx : ℝ) (n : ℕ) (μz : Measure (EuclideanSpace ℝ (Fin d)))
    (S Sig : Matrix (Fin d) (Fin d) ℝ) (hSig : Sig.IsHermitian) (θ β : Fin d → ℝ) (dSig : ℝ) :
    Prop :=
  (∀ j, MemLp (fun z : EuclideanSpace ℝ (Fin d) => z j) 2 μz) ∧
  (∀ i, ∫ z, (S *ᵥ z.ofLp) i ∂μz = 0) ∧
  (∀ i j, ∫ z, (S *ᵥ z.ofLp) i * (S *ᵥ z.ofLp) j ∂μz = Sig i j) ∧
  covEigenvalue hSig 1 = 1 ∧
  β = S *ᵥ θ ∧ (∃ w, θ = S *ᵥ w) ∧
  (n : ℝ) ≤ dSig ∧
  (∀ k, 1 ≤ k → k ≤ min n d →
    ∑ l ∈ Finset.Icc k d, covEigenvalue hSig l ≤ dSig * covEigenvalue hSig k) ∧
  ((ProbabilityTheory.iIndepFun (fun (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) => z j) μz ∧
      ∀ j, ∫ z, z j ∂μz = 0 ∧ ∫ z, z j ^ 2 ∂μz = 1 ∧
        ∀ p : ℝ, 1 ≤ p → MemLp (fun z : EuclideanSpace ℝ (Fin d) => z j) (ENNReal.ofReal p) μz ∧
          (∫ z, |z j| ^ p ∂μz) ^ (1 / p) ≤ Cx * Real.sqrt p) ∨
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
      ∀ t : ℝ, 0 < t →
        (μz {z | t ≤ |φ z - ∫ w, φ w ∂μz|}).toReal ≤ 2 * Real.exp (-(t ^ 2 / Cx ^ 2)))

/-- **Dimension-free variance and bias approximation for ridge regression.** For all positive
integers `k` and `D` there are constants `η = η(C_x) ∈ (0, 1/2)` and `C = C(C_x, D) > 0` such that
the following holds. Under Assumption 1 (`Assumption1`), with `n` independent samples, a
regularization `λ > 0`, its effective regularization `λ⋆` and `χ_n(λ)`, `κ`, `ρ(λ)` as above, if
`χ_n(λ)³ log² n ≤ C n κ^{4.5}` and `n^{-2D+1} = O(√(κ³ log² n / (n max{1, λ})))`, then for all
`n = Ω_{k,D}(1)`, with probability `1 - O_k(n^{-D+1})`:

1. `|V_X(λ) - V_n(λ)| = O_{k,C_x,D}(χ_n(λ)³ log² n / (n^{1-1/k} κ^{9.5})) · V_n(λ)`;
2. if moreover `χ_n(λ)³ log² n ≤ C n κ^{4.5} √ρ(λ)` and `λ k n^{-1/k} ≤ κ/2`, then
   `|B_X(λ) - B_n(λ)| = O_{k,C_x,D}(λ⋆^{k+1}/(n κ³) + χ_n(λ)³ log² n / (√ρ(λ) n^{1-1/k} κ^{8.5}))
   · B_n(λ)`.

Every implicit constant is an explicit function of exactly the parameters the source lets it
depend on: `η` of `C_x`, `C` of `C_x` and `D`, the threshold `N₀` of `k` and `D`, the probability
constant `C_p` of `k`, and the approximation constants `C_V`, `C_B` of `k`, `C_x` and `D`. None of
them depends on `d`, `n`, `Σ`, `β`, `τ` or `λ`. The source's hypothesis
`n^{-2D+1} = O(√(κ³ log² n / (n max{1, λ})))` is read with a constant `A`, and `N₀`, `C_p`,
`C_V`, `C_B` may also depend on `A`; the source leaves this dependence implicit. The source's
`σ_{⌊ηn⌋}` is indexed from 1; the statement assumes `η n ≥ 1`, which the source's threshold
`n = Ω_{k,D}(1)` does not ensure because `η` depends on `C_x`. The samples are
`xᵢ = Σ^{1/2} zᵢ` with `zᵢ` independent of law `μ_z`; the noise enters only through `τ`. The
statement is for every finite `d`; the source also covers `d = ∞`.

Source: [C. Cheng and A. Montanari, *Dimension free ridge regression* (§3, "Big-Oh notation";
§3.1, Theorem 1, Equations (28) and (29))][cheng2025dimension]. -/
public theorem_wanted ridge_variance_bias_approximation :
    ∃ (η : ℝ → ℝ) (C : ℝ → ℕ → ℝ) (N₀ : ℕ → ℕ → ℝ → ℕ) (Cp : ℕ → ℝ → ℝ)
      (CV CB : ℕ → ℝ → ℕ → ℝ → ℝ),
      (∀ Cx : ℝ, 0 < Cx → η Cx ∈ Set.Ioo 0 (1 / 2)) ∧ (∀ (Cx : ℝ) (D : ℕ), 0 < Cx → 0 < C Cx D) ∧
      ∀ (Cx : ℝ) (k D : ℕ) (A : ℝ), 0 < Cx → 0 < k → 0 < D → 0 < A →
      ∀ (d n : ℕ) (μz : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μz]
        (S Sig : Matrix (Fin d) (Fin d) ℝ) (hSig : Sig.IsHermitian) (θ β : Fin d → ℝ)
        (dSig τ lam lamStar : ℝ),
      N₀ k D A ≤ n → 1 ≤ η Cx * n → S.PosSemidef → S * S = Sig →
      Assumption1 Cx n μz S Sig hSig θ β dSig →
      0 < lam → IsEffectiveRegularization n Sig lam lamStar →
      chi n (covEigenvalue hSig) (η Cx) dSig lam ^ 3 * Real.log n ^ 2 ≤
        C Cx D * n * kappa lam lamStar ^ (9 / 2 : ℝ) →
      (n : ℝ) ^ (-(2 * D : ℝ) + 1) ≤
        A * Real.sqrt (kappa lam lamStar ^ 3 * Real.log n ^ 2 / (n * max 1 lam)) →
      1 - Cp k A * (n : ℝ) ^ (-(D : ℝ) + 1) ≤
        ((Measure.pi fun _ : Fin n => μz.map fun z => S *ᵥ z.ofLp)
          {x | |ridgeVariance n Sig τ lam x - effectiveVariance n Sig τ lamStar| ≤
              CV k Cx D A * (chi n (covEigenvalue hSig) (η Cx) dSig lam ^ 3 * Real.log n ^ 2 /
                ((n : ℝ) ^ (1 - 1 / (k : ℝ)) * kappa lam lamStar ^ (19 / 2 : ℝ))) *
                effectiveVariance n Sig τ lamStar ∧
            (chi n (covEigenvalue hSig) (η Cx) dSig lam ^ 3 * Real.log n ^ 2 ≤
                C Cx D * n * kappa lam lamStar ^ (9 / 2 : ℝ) * Real.sqrt (rho S θ lamStar) →
              lam * k * (n : ℝ) ^ (-(1 / (k : ℝ))) ≤ kappa lam lamStar / 2 →
              |ridgeBias n Sig β lam x - effectiveBias n Sig β lamStar| ≤
                CB k Cx D A * (lamStar ^ (k + 1) / (n * kappa lam lamStar ^ 3) +
                  chi n (covEigenvalue hSig) (η Cx) dSig lam ^ 3 * Real.log n ^ 2 /
                    (Real.sqrt (rho S θ lamStar) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
                      kappa lam lamStar ^ (17 / 2 : ℝ))) *
                  effectiveBias n Sig β lamStar)}).toReal

end Cslib.MachineLearning.DimensionFreeRidge
