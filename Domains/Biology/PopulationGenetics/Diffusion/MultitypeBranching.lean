/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Neutral multitype branching diffusions

A population of `d` allele types, with `X_i(t) ≥ 0` the scaled size of type `i`, evolves as the
**neutral multitype branching diffusion** on `ℝ_+^d` with generator

`𝓛 = ½ ∑ᵢ xᵢ ∂²/∂xᵢ² + α ∑ᵢ xᵢ ∂/∂xᵢ + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂/∂xᵢ`

(Burden and Griffiths 2023, Section 2, Eq. (3); equations, sections and results are numbered as in
arXiv:2107.13197v3 throughout): each type branches as a Feller diffusion with
Malthusian growth parameter `α ∈ ℝ`, and mass of type `j` mutates to type `i ≠ j` at rate `γⱼᵢ`,
for a mutation rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`: nonnegative off-diagonal entries,
rows summing to `0`). The source
obtains it as the diffusion limit of a Bienaymé–Galton–Watson process started from `Y(0)`
individuals, with offspring mean `λ` and variance `σ²`, in which each offspring of a parent of
type `i` has type `j` with probability `r_{ij}`: with `t = σ² τ / Y(0)` and
`X(t) = Y(⌊τ⌋) / Y(0)`, it lets `Y(0) → ∞`, `λ → 1` and `r_{ij} → δᵢⱼ` with
`α = Y(0) log λ / σ²` and `γᵢⱼ = Y(0) (r_{ij} - δᵢⱼ) / σ²` fixed (its Eqs. (1) and (2)). For small
mutation rates it writes `γᵢⱼ = ½ θ (Pᵢⱼ - δᵢⱼ)` for a stochastic matrix `P` and an overall
mutation rate `θ` (its Eq. (27), `mutationRateMatrix`). With `r_{ij} = u Pᵢⱼ` for `i ≠ j`, Eqs. (2)
and (27) give `θ = 2 Y(0) u / σ²`: for `Y(0) = 2N` gene copies and `σ² = 1` this is `θ = 4Nu`, time
is measured in units of `2N` generations, and a lineage of type `i` mutates at rate
`½ θ (1 - Pᵢᵢ)`, which is `θ / 2` when `Pᵢᵢ = 0`, as in the conventions of the Biology library.

The source characterises the laws of `X(t)` through the backward equation
`d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` (its Eq. (4)), which it applies to the exponentials
`f(x) = e^{-φ·x}`, `φᵢ > 0`, whose expectations form the Laplace transform of `X(t)` (its
Eq. (5)). `IsLawFamily α γ x₀ μ` records this: `μ t` is a probability measure on `ℝ_+^d` for each
`t ≥ 0`, `μ 0 = δ_{x₀}`, and `t ↦ ∫ e^{-φ·x} dμ_t` has derivative `∫ 𝓛 e^{-φ·x} dμ_t`. On these
exponentials the generator acts through the branching mechanism `ψ` (`branchingMechanism`):
`𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` with `ψⱼ(φ) = φⱼ² / 2 - α φⱼ - ∑ᵢ γⱼᵢ φᵢ`
(`generator_laplaceTest`).

The population is extinct when its total size `∑ᵢ Xᵢ(t)` is `0`; `survivalLaplace ν φ` is the
Laplace transform at `φ` of a law `ν` of `X(t)` conditioned on survival, `∑ᵢ Xᵢ(t) > 0`, the
quantity whose limit as `t → ∞` the source studies (its Lemma 1).

## Main definitions

* `mutationRateMatrix θ P`: the rate matrix `γ = ½ θ (P - 1)`.
* `generator α γ f x`: the generator `𝓛`, with partial derivatives along the coordinate axes.
* `laplaceTest φ x`: the exponential test function `e^{-φ·x}`.
* `branchingMechanism α γ φ`: the vector `ψ(φ)`.
* `IsLawFamily α γ x₀ μ`: `μ t` is the law at time `t` of the diffusion started at `x₀`.
* `survivalLaplace ν φ`: the Laplace transform of `ν` conditioned on a positive total size.

## Main results

* `generator_laplaceTest`: `𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` at every `x ∈ ℝ^d`.
* `isRateMatrix_mutationRateMatrix`: for `θ ≥ 0` and a stochastic `P`, `½ θ (P - 1)` is a rate
  matrix.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3, Section 2 and Lemma 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

variable {d : ℕ}

/-- The mutation rate matrix `γ = ½ θ (P - 1)` of an overall mutation rate `θ` and a matrix `P`,
`γᵢⱼ = ½ θ (Pᵢⱼ - δᵢⱼ)` (Burden and Griffiths 2023, Eq. (27), numbered as in arXiv:2107.13197v3).
It is meant for `θ ≥ 0` and a stochastic matrix `P` (`Matrix.rowStochastic`); the definition
accepts any real `θ` and any square matrix `P`. -/
noncomputable def mutationRateMatrix (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (θ / 2) • (P - 1)

-- For `θ ≥ 0` and a stochastic matrix `P`, `½ θ (P - 1)` is a rate matrix: its off-diagonal
-- entries `½ θ Pᵢⱼ` are nonnegative and its rows sum to `½ θ (1 - 1) = 0`.
theorem isRateMatrix_mutationRateMatrix {θ : ℝ} (hθ : 0 ≤ θ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) :
    ProbabilityTheory.IsRateMatrix (mutationRateMatrix θ P) where
  nonneg_of_ne i j hij := by
    have h : mutationRateMatrix θ P i j = θ / 2 * P i j := by
      simp [mutationRateMatrix, Matrix.one_apply_ne hij]
    rw [h]
    exact mul_nonneg (by linarith) (Matrix.nonneg_of_mem_rowStochastic hP)
  sum_row i := by
    have h : ∀ j, mutationRateMatrix θ P i j = θ / 2 * (P i j - if i = j then 1 else 0) :=
      fun j => by simp [mutationRateMatrix, Matrix.one_apply]
    simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Matrix.sum_row_of_mem_rowStochastic hP i, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      sub_self, mul_zero]

/-- The generator of the neutral multitype branching diffusion with Malthusian growth parameter
`α` and mutation rate matrix `γ` (Burden and Griffiths 2023, Eq. (3), numbered as in
arXiv:2107.13197v3):

`(𝓛 f)(x) = ½ ∑ᵢ xᵢ ∂²f/∂xᵢ²(x) + α ∑ᵢ xᵢ ∂f/∂xᵢ(x) + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂f/∂xᵢ(x)`.

The partial derivatives are those of `s ↦ f(x₁, …, xᵢ₋₁, s, xᵢ₊₁, …, x_d)` at `s = xᵢ`, taken with
`deriv`, which is `0` where a derivative does not exist (applied twice for `∂²f/∂xᵢ²`). The
intended arguments are `x ∈ ℝ_+^d`, twice differentiable `f`, real `α` and a rate matrix `γ`
(`ProbabilityTheory.IsRateMatrix`); the definition accepts any `f`, `x`, `α` and `γ`. -/
noncomputable def generator (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  1 / 2 * ∑ i, x i * deriv (deriv fun s => f (Function.update x i s)) (x i) +
    α * ∑ i, x i * deriv (fun s => f (Function.update x i s)) (x i) +
    ∑ i, ∑ j, γ j i * x j * deriv (fun s => f (Function.update x i s)) (x i)

/-- The exponential test function `x ↦ e^{-φ·x}`, where `φ·x = ∑ᵢ φᵢ xᵢ`: its integral against
the law of `X(t)` is the Laplace transform of `X(t)` at `φ` (Burden and Griffiths 2023, Eq. (5),
numbered as in arXiv:2107.13197v3). -/
noncomputable def laplaceTest (φ x : Fin d → ℝ) : ℝ :=
  Real.exp (-(φ ⬝ᵥ x))

/-- The branching mechanism of the neutral multitype branching diffusion with Malthusian growth
parameter `α` and mutation rate matrix `γ`, the vector
`ψⱼ(φ) = φⱼ² / 2 - α φⱼ - ∑ᵢ γⱼᵢ φᵢ` for `j = 1, …, d`. The definition accepts any real `α`,
matrix `γ` and vector `φ`. -/
noncomputable def branchingMechanism (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun j => φ j ^ 2 / 2 - α * φ j - (γ *ᵥ φ) j

-- Moving the `i`-th coordinate of `x` to `s` changes `φ·x` by `φᵢ (s - xᵢ)`.
private theorem dotProduct_update (φ x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    φ ⬝ᵥ Function.update x i s = φ ⬝ᵥ x + φ i * (s - x i) := by
  have h : Function.update x i s = x + Pi.single i (s - x i) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [h, dotProduct_add, dotProduct_single]

-- The partial derivative of `e^{-φ·x}` along the `i`-th axis, at every point of the axis.
theorem hasDerivAt_laplaceTest_update (φ x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun s => laplaceTest φ (Function.update x i s))
      (-φ i * laplaceTest φ (Function.update x i s)) s := by
  have hdot : HasDerivAt (fun s => φ ⬝ᵥ Function.update x i s) (φ i) s := by
    simp only [dotProduct_update]
    simpa using (((hasDerivAt_id s).sub_const (x i)).const_mul (φ i)).const_add (φ ⬝ᵥ x)
  have h := hdot.neg.exp
  simp only [Pi.neg_apply] at h
  unfold laplaceTest
  convert h using 1
  ring

-- The first partial derivative of `e^{-φ·x}` along the `i`-th axis.
theorem deriv_laplaceTest_update (φ x : Fin d → ℝ) (i : Fin d) :
    deriv (fun s => laplaceTest φ (Function.update x i s)) =
      fun s => -φ i * laplaceTest φ (Function.update x i s) :=
  funext fun s => (hasDerivAt_laplaceTest_update φ x i s).deriv

-- The second partial derivative of `e^{-φ·x}` along the `i`-th axis.
theorem deriv_deriv_laplaceTest_update (φ x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    deriv (deriv fun s => laplaceTest φ (Function.update x i s)) s =
      φ i ^ 2 * laplaceTest φ (Function.update x i s) := by
  rw [deriv_laplaceTest_update]
  rw [((hasDerivAt_laplaceTest_update φ x i s).const_mul (-φ i)).deriv]
  ring

-- **The generator on exponentials**: `𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` at every `x ∈ ℝ^d`,
-- for every real `α`, matrix `γ` and vector `φ`.
theorem generator_laplaceTest (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (φ x : Fin d → ℝ) :
    generator α γ (laplaceTest φ) x = (x ⬝ᵥ branchingMechanism α γ φ) * laplaceTest φ x := by
  simp only [generator, deriv_deriv_laplaceTest_update]
  simp only [deriv_laplaceTest_update, Function.update_eq_self, branchingMechanism, dotProduct,
    mulVec]
  rw [Finset.sum_comm (f := fun i j => γ j i * x j * (-φ i * laplaceTest φ x))]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg _ (∑ i, _), ← Finset.sum_neg_distrib]
  ring_nf

/-- The laws of the neutral multitype branching diffusion with Malthusian growth parameter `α`
and mutation rate matrix `γ`, started at `x₀` (Burden and Griffiths 2023, Section 2; sections and
equations numbered as in arXiv:2107.13197v3): `μ t` is the law of `X(t)` for `t ≥ 0`. The structure
asks that

* `μ t` be a probability measure on `ℝ^d` carried by `ℝ_+^d`, for every `t ≥ 0`;
* `μ 0` be the point mass at `x₀`;
* for every `φ` with `φᵢ > 0` for all `i` and every `t ≥ 0`, the Laplace transform
  `s ↦ ∫ e^{-φ·x} dμ_s(x)` have derivative `∫ (𝓛 e^{-φ·y})(x) dμ_t(x)` at `t` within `[0, ∞)`,
  the backward equation `d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` of the source (its Eq. (4)) for the
  test functions `f(x) = e^{-φ·x}` of its Laplace transform (its Eq. (5)), where `𝓛` is
  `generator α γ`.

Nothing is asked of `μ t` for `t < 0`. The intended parameters are a real `α`, a rate matrix `γ`
(`ProbabilityTheory.IsRateMatrix`) and `x₀ ∈ ℝ_+^d`; the structure accepts any real `α`, matrix
`γ` and point `x₀`. -/
structure IsLawFamily (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (μ : ℝ → Measure (Fin d → ℝ)) : Prop where
  /-- `μ t` is a probability measure for every `t ≥ 0`. -/
  isProbabilityMeasure (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (μ t)
  /-- `μ t` is carried by `ℝ_+^d` for every `t ≥ 0`. -/
  ae_nonneg (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ t, ∀ i, 0 ≤ x i
  /-- The diffusion starts at `x₀`. -/
  initial : μ 0 = Measure.dirac x₀
  /-- The backward equation for the exponential test functions `e^{-φ·x}`, `φᵢ > 0`. -/
  hasDerivWithinAt (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, laplaceTest φ x ∂μ s)
      (∫ x, generator α γ (laplaceTest φ) x ∂μ t) (Set.Ici 0) t

/-- The Laplace transform at `φ` of a law `ν` of `X(t)` conditioned on survival, that is on a
positive total size `∑ᵢ Xᵢ(t) > 0`: the integral of `e^{-φ·x}` against
`ν[|{x | 0 < ∑ᵢ xᵢ}]`, the restriction of `ν` to `{x | 0 < ∑ᵢ xᵢ}` divided by its mass
(`ProbabilityTheory.cond`). When that set has `ν`-measure `0` or `∞` the conditioned measure is
`0`, and so is this value. The definition accepts any measure `ν` and vector `φ`. -/
noncomputable def survivalLaplace (ν : Measure (Fin d → ℝ)) (φ : Fin d → ℝ) : ℝ :=
  ∫ x, laplaceTest φ x ∂(ν[|{x | 0 < ∑ i, x i}])

end Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
