/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Data.Matrix.Diagonal

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Biology.StatisticalGenetics.MixedModel

namespace WantedExt.Biology.EigenRotationWanted

/-- **Eigen-rotation of genomic kernel models.** For a positive semidefinite training kernel
`K = U D² Uᵀ`, with orthonormal columns of `U` and positive diagonal entries of `D`, put
`Q = U D` and `R = U D⁻¹`. Independent isotropic Gaussian effects `α` give genetic effects
`Q α` with law `N(0, σg² K)`, and every genetic effect with that law is recovered almost surely
from `Rᵀ g`. The response law is preserved, the number of effects is at most the training-set
size, and for `K = Z Zᵀ` the representative marker effects are `Zᵀ R α`.

The random-effect normal equations support coordinate-wise Gauss–Seidel updates with the fixed
intercept held constant. Positive genetic and residual variances are required only for the
solver and conditional-expectation refinements; the latter is the reduced-model specialization
of `condExp_mixedModel`. Prediction uses `C R α̂` for cross-kernel `C`, agrees with training
prediction, and equals `C K⁻¹ Q α̂` when `K` is nonsingular.

Writing `θ = D α` gives independent Gaussian eigenvector effects with variances `σg² dᵢ²`.
The square-orthogonal specialization additionally assumes `U Uᵀ = I`; it preserves isotropic
residual covariance after premultiplication by `Uᵀ`. The finite index sets, measurable random
vectors, probability measure, and independence of effects and residuals make the source's
Gaussian mixed model explicit. Zero eigenvalues are omitted, without requiring `K` invertible.

Source: A. Xavier, D. E. Runcie and D. Habier, *Megavariate methods capture complex
genotype-by-environment interactions*, Genetics (2024), Efficient parameterizations,
equations (20)–(30), https://doi.org/10.1093/genetics/iyae179. -/
public theorem_wanted eigenRotation
    {n r t : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype t] [DecidableEq t]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (U : Matrix n r ℝ) (d : r → ℝ) (hU : Uᵀ * U = 1) (hd : ∀ i, 0 < d i)
    (hdecomp : K = U * diagonal (fun i => d i ^ 2) * Uᵀ)
    (σg2 σe2 μ : ℝ) (hσg : 0 ≤ σg2) (hσe : 0 ≤ σe2)
    (α : Ω → EuclideanSpace ℝ r) (e : Ω → EuclideanSpace ℝ n)
    (hα : Measurable α) (he : Measurable e) (hind : IndepFun α e P)
    (hαlaw : P.map α = multivariateGaussian 0 (σg2 • (1 : Matrix r r ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (σe2 • (1 : Matrix n n ℝ)))
    (C : Matrix t n ℝ) :
    let D := diagonal d
    let Q := U * D
    let R := U * diagonal (fun i => (d i)⁻¹)
    let mean : EuclideanSpace ℝ n := toLp 2 (fun _ => μ)
    let g := fun ω => toEuclideanLin Q (α ω)
    let y := fun ω => mean + g ω + e ω
    let θ := fun ω => toEuclideanLin D (α ω)
    let Qps := C * R
    let gPS := fun a : EuclideanSpace ℝ r => toEuclideanLin Qps a
    K = Q * Qᵀ ∧
    K * R = Q ∧
    Fintype.card r ≤ Fintype.card n ∧
    P.map g = multivariateGaussian 0 (σg2 • K) ∧
    IndepFun g e P ∧
    (∀ i j, cov[fun ω => (g ω).ofLp i, fun ω => (g ω).ofLp j; P] = σg2 * K i j) ∧
    iIndepFun (fun i ω => (α ω).ofLp i) P ∧
    P.map y = multivariateGaussian mean (σg2 • K + σe2 • (1 : Matrix n n ℝ)) ∧
    (∀ (g₀ : Ω → EuclideanSpace ℝ n), Measurable g₀ →
      IndepFun g₀ e P → P.map g₀ = multivariateGaussian 0 (σg2 • K) →
      let α₀ := fun ω => toEuclideanLin Rᵀ (g₀ ω)
      P.map α₀ = multivariateGaussian 0 (σg2 • (1 : Matrix r r ℝ)) ∧
      iIndepFun (fun i ω => (α₀ ω).ofLp i) P ∧
      IndepFun α₀ e P ∧
      (∀ᵐ ω ∂P, toEuclideanLin Q (α₀ ω) = g₀ ω) ∧
      P.map (fun ω => mean + g₀ ω + e ω) = P.map y) ∧
    (∀ (p : ℕ) (Z : Matrix n (Fin p) ℝ), K = Z * Zᵀ →
      (Fintype.card n < p → Fintype.card r < p) ∧
      ∀ a : EuclideanSpace ℝ r,
        toEuclideanLin Z (toEuclideanLin (Zᵀ * R) a) = toEuclideanLin Q a) ∧
    (∀ a : EuclideanSpace ℝ r,
      toEuclideanLin K (toEuclideanLin R a) = toEuclideanLin Q a) ∧
    (IsUnit K.det → ∀ a : EuclideanSpace ℝ r,
      gPS a = toEuclideanLin (C * K⁻¹) (toEuclideanLin Q a)) ∧
    (0 < σg2 → 0 < σe2 →
      let G : Matrix r r ℝ := σg2 • 1
      let E : Matrix n n ℝ := σe2 • 1
      let H := G * Qᵀ * (phenCov Q G E)⁻¹
      P[α | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        (fun ω => toEuclideanLin H (y ω - mean)) ∧
      P[g | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        (fun ω => toEuclideanLin Q (toEuclideanLin H (y ω - mean))) ∧
      P[(fun ω => gPS (α ω)) | MeasurableSpace.comap y inferInstance] =ᵐ[P]
        (fun ω => gPS (toEuclideanLin H (y ω - mean)))) ∧
    (0 < σg2 → 0 < σe2 → ∀ v : EuclideanSpace ℝ n,
      let A := Qᵀ * Q + (σe2 / σg2) • (1 : Matrix r r ℝ)
      let b := (toEuclideanLin Qᵀ (v - mean)).ofLp
      let aStar := fun i => b i / (d i ^ 2 + σe2 / σg2)
      A = diagonal (fun i => d i ^ 2 + σe2 / σg2) ∧
      (∀ (a : r → ℝ) (i : r), (A *ᵥ Function.update a i (aStar i)) i = b i) ∧
      A *ᵥ aStar = b ∧
      (∀ a : r → ℝ, A *ᵥ a = b ↔ a = aStar) ∧
      aStar = (toEuclideanLin
        ((σg2 • (1 : Matrix r r ℝ)) * Qᵀ *
          (phenCov Q (σg2 • 1) (σe2 • (1 : Matrix n n ℝ)))⁻¹) (v - mean)).ofLp) ∧
    P.map θ = multivariateGaussian 0 (σg2 • diagonal (fun i => d i ^ 2)) ∧
    iIndepFun (fun i ω => (θ ω).ofLp i) P ∧
    (∀ i, Var[fun ω => (θ ω).ofLp i; P] = σg2 * d i ^ 2) ∧
    (∀ ω, y ω = mean + toEuclideanLin U (θ ω) + e ω) ∧
    (U * Uᵀ = 1 →
      (∀ ω, toEuclideanLin Uᵀ (y ω) =
        toEuclideanLin Uᵀ mean + θ ω + toEuclideanLin Uᵀ (e ω)) ∧
      P.map (fun ω => toEuclideanLin Uᵀ (e ω)) =
        multivariateGaussian 0 (σe2 • (1 : Matrix r r ℝ)) ∧
      (∀ i j, cov[fun ω => (toEuclideanLin Uᵀ (e ω)).ofLp i,
        fun ω => (toEuclideanLin Uᵀ (e ω)).ofLp j; P] =
          (σe2 • (1 : Matrix r r ℝ)) i j) ∧
      IndepFun θ (fun ω => toEuclideanLin Uᵀ (e ω)) P)

end WantedExt.Biology.EigenRotationWanted
