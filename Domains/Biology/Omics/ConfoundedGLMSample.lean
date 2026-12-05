/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMEstimation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Random samples from a confounded exponential-family GLM

The sampling model and the assumptions under which Du, Wasserman and Roeder bound the estimation
errors of the GCATE algorithm. The rows `(x_i, w_i)` of the design and of the latent factors are
independent and identically distributed, with `w_i` orthogonal to `x_i` (`E[w xᵀ] = 0`), and given
`(X, W)` the responses are independent draws from the exponential family with natural parameters
`Θ* = X (B + Γ D)ᵀ + W Γᵀ`. Assumption 1 bounds the parameters, Assumption 2 the covariates and
Assumption 3 the latent factors and loadings.

## Main definitions

* `trueNaturalParam`: `Θ* = X (B + Γ D)ᵀ + W Γᵀ`.
* `IsConfoundedSample`: the sampling model.
* `IsSubGaussianVector`: `‖x‖_ψ₂ ≤ ν`.
* `Assumption1`, `Assumption2`, `Assumption3`: the assumptions of Section 3.

## Implementation notes

The conditional law of the responses is stated with `ProbabilityTheory.condDistrib`, so the
responses take values in `Fin n → Fin p → ℝ`, a standard Borel space. The source's deterministic
sequence `ι_n → 1` of Assumption 1 is a number `ι` here; the error bounds quantify over it.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Sections 2.2 and 3.
-/

@[expose] public section

namespace Domains.Biology.Omics.ConfoundedGLM

open Matrix MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability

/-! ### The random sample and the assumptions of Section 3 -/

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {n p d r : ℕ}

/-- **True natural parameters of a random sample.** For a random design `X`, random latent factors
`W` (orthogonal to `x`, `E[w xᵀ] = 0`, in the sampling model `IsConfoundedSample`) and parameters
`B`, `Γ` and `D` (the source's `B*`, `Γ*` and `D*`), `Θ* = X (B + Γ D)ᵀ + W Γᵀ`, which is
`X Bᵀ + Z Γᵀ` for the confounders `Z = X Dᵀ + W` (`trueNaturalParam_eq`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3. -/
def trueNaturalParam (X : Ω → Matrix (Fin n) (Fin d) ℝ) (W : Ω → Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ) (D : Matrix (Fin r) (Fin d) ℝ)
    (ω : Ω) : Matrix (Fin n) (Fin p) ℝ :=
  naturalParamMatrix (X ω) (B + Γ * D) (W ω) Γ

omit [MeasurableSpace Ω] in
/-- **Two forms of the true natural parameters.** `X (B + Γ D)ᵀ + W Γᵀ = X Bᵀ + (X Dᵀ + W) Γᵀ`: the
natural parameters of the sample in terms of the confounders `Z = X Dᵀ + W`. -/
theorem trueNaturalParam_eq (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (W : Ω → Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (Γ : Matrix (Fin p) (Fin r) ℝ) (D : Matrix (Fin r) (Fin d) ℝ) (ω : Ω) :
    trueNaturalParam X W B Γ D ω = naturalParamMatrix (X ω) B (X ω * Dᵀ + W ω) Γ := by
  simp only [trueNaturalParam, naturalParamMatrix, transpose_add, transpose_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, add_assoc]

/-- **A sample from the confounded GLM.** On a probability space `(Ω, μ)`: the design `X`, the
latent factors `W` and the responses `Y` are measurable; the rows `(x_i, w_i)` are independent and
identically distributed; each `w_i` is orthogonal to `x_i` (`E[w xᵀ] = 0`, that is
`E[x_ia w_ib] = 0`), which makes `D` the projection coefficient `E[z xᵀ] E[x xᵀ]⁻¹` of the
confounders `z_i = D x_i + w_i` on `x_i` when the entries of `x_i x_iᵀ` and `w_i x_iᵀ` are
integrable and `E[x_i x_iᵀ]` is invertible; and given `(X, W)` the responses are independent with
`y_ij` distributed as `F.law θ*_ij` for `Θ* = trueNaturalParam X W B Γ D`: almost surely, the
regular conditional distribution of `Y` given `(X, W)` (`ProbabilityTheory.condDistrib`) is that
product law. The definition does not force `Θ*` into the domain; Assumption 1 bounds the
probability that `Θ*` leaves `R_C`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Sections 2.1 and 2.2. -/
def IsConfoundedSample (F : RegularExpFamily) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (W : Ω → Matrix (Fin n) (Fin r) ℝ)
    (Y : Ω → Fin n → Fin p → ℝ) (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin d) ℝ) : Prop :=
  Measurable X ∧ Measurable W ∧ Measurable Y ∧
    iIndepFun (fun i ω => (X ω i, W ω i)) μ ∧
    (∀ i i', IdentDistrib (fun ω => (X ω i, W ω i)) (fun ω => (X ω i', W ω i')) μ μ) ∧
    (∀ i a b, ∫ ω, X ω i a * W ω i b ∂μ = 0) ∧
    ∀ᵐ ω ∂μ, condDistrib Y (fun ω => (X ω, W ω)) μ (X ω, W ω) =
      Measure.pi fun i => Measure.pi fun j => F.law (trueNaturalParam X W B Γ D ω i j)

/-- **`ν`-sub-Gaussian random vector.** A random vector `x : Ω → ℝ^k` whose Orlicz `ψ₂` norm is at
most `ν > 0`: for every unit vector `u`, `E[exp(⟨u, x⟩² / ν²)] ≤ 2`. The vector need not be
centred, so a constant coordinate (an intercept) is allowed.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Assumptions 2 and 3, with the `ψ₂` norm of the proof of Lemma C.3. -/
def IsSubGaussianVector (μ : Measure Ω) {k : ℕ} (x : Ω → Fin k → ℝ) (ν : ℝ) : Prop :=
  0 < ν ∧ ∀ u : Fin k → ℝ, ∑ a, u a ^ 2 = 1 →
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ a, u a * x ω a) ^ 2 / ν ^ 2)) ∂μ ≤ 2

/-- **Bounded natural parameters and sparse, bounded direct effects (Assumption 1).** For a
constant `C`: the true natural parameters lie in
`R_C^(n×p)` (`boundedDomain`) with probability at least `ι` (in the source, a deterministic
sequence `ι_n → 1`); every column of `B` has at most `s` nonzero entries, for some `1 ≤ s ≤ p`;
and every row `b_j` of `B` has `‖b_j‖₂ ≤ C`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, Assumption 1. -/
def Assumption1 (F : RegularExpFamily) (C : ℝ) (s : ℕ) (μ : Measure Ω)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (W : Ω → Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ) (D : Matrix (Fin r) (Fin d) ℝ)
    (ι : ℝ) : Prop :=
  ι ≤ μ.real {ω | ∀ i j, trueNaturalParam X W B Γ D ω i j ∈ boundedDomain F C} ∧
    1 ≤ s ∧ s ≤ p ∧ (∀ ℓ, (univ.filter fun j => B j ℓ ≠ 0).card ≤ s) ∧
    ∀ j, √(∑ ℓ, B j ℓ ^ 2) ≤ C

/-- **Sub-Gaussian covariates with a well-conditioned second moment (Assumption 2).** The rows `x_i`
of the design are `ν`-sub-Gaussian (`IsSubGaussianVector`) with second moment `Σ_x = E[x_i x_iᵀ]`
satisfying `C⁻¹ ≤ λ_d(Σ_x) ≤ λ_1(Σ_x) ≤ C`, where `λ_k` is the `k`-th largest eigenvalue
(`Matrix.sortedEigenvalue`). Independence and identical distribution of the rows are part of
`IsConfoundedSample`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Section 3, Assumption 2. -/
def Assumption2 (μ : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (C ν : ℝ)
    (Sx : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, IsSubGaussianVector μ (fun ω => X ω i) ν) ∧
    (∀ i a b, ∫ ω, X ω i a * X ω i b ∂μ = Sx a b) ∧
    C⁻¹ ≤ sortedEigenvalue Sx d ∧ sortedEigenvalue Sx 1 ≤ C

/-- **Sub-Gaussian latent factors and well-spread loadings (Assumption 3).** The latent factors
`w_i` are `ν`-sub-Gaussian (`IsSubGaussianVector`) with zero mean and covariance `Σ_w`
satisfying `C⁻¹ ≤ λ_r(Σ_w) ≤ λ_1(Σ_w) ≤ C`, and the loadings satisfy `C⁻¹ ≤ λ_r(p⁻¹ Γ Γᵀ) ≤ C` and
`‖γ_j‖₂ ≤ C` for every row `γ_j` of `Γ`. Here `λ_k` is the `k`-th largest eigenvalue
(`Matrix.sortedEigenvalue`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Section 3, Assumption 3. -/
def Assumption3 (μ : Measure Ω) (W : Ω → Matrix (Fin n) (Fin r) ℝ)
    (Γ : Matrix (Fin p) (Fin r) ℝ) (C ν : ℝ) (Sw : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i, IsSubGaussianVector μ (fun ω => W ω i) ν) ∧
    (∀ i a, ∫ ω, W ω i a ∂μ = 0) ∧
    (∀ i a b, ∫ ω, W ω i a * W ω i b ∂μ = Sw a b) ∧
    C⁻¹ ≤ sortedEigenvalue Sw r ∧ sortedEigenvalue Sw 1 ≤ C ∧
    C⁻¹ ≤ sortedEigenvalue ((p : ℝ)⁻¹ • (Γ * Γᵀ)) r ∧
    sortedEigenvalue ((p : ℝ)⁻¹ • (Γ * Γᵀ)) r ≤ C ∧
    ∀ j, √(∑ k, Γ j k ^ 2) ≤ C

end Sample

end Domains.Biology.Omics.ConfoundedGLM
