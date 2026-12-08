/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Basic

@[expose] public section

namespace WantedExt.Biology.SparseCortisolDeconvolutionWanted

open MeasureTheory ProbabilityTheory

abbrev Input := Fin 1440 → ℝ
abbrev Observations := Fin 144 → ℝ

/-- A pair `(θ₁, θ₂)` of real numbers: the infusion rate of cortisol from the adrenal glands
into the blood first, and the clearance rate of cortisol by the liver second. -/
abbrev Rates := ℝ × ℝ

def measurementMinute (r : Fin 144) : ℕ := 10 * (r.val + 1)

noncomputable def kernel (θ : Rates) (s : ℝ) : ℝ :=
  θ.1 / (θ.1 - θ.2) * (Real.exp (-θ.2 * s) - Real.exp (-θ.1 * s))

noncomputable def initialResponse (θ : Rates) : Observations :=
  fun r => Real.exp (-θ.2 * (measurementMinute r : ℝ))

/-- The `144 × 1440` input-response matrix for rates `θ = (θ₁, θ₂)`: its entry in row `r` and
column `j` is `κ(10*(r+1) - j)` when `j < 10*(r+1)` and `0` otherwise, where
`κ(s) = θ₁ / (θ₁ - θ₂) * (exp(-θ₂*s) - exp(-θ₁*s))`, with `x / 0 = 0`, so the matrix is zero
when `θ₁ = θ₂`. Input index `j` denotes `q_{j+1}`; row `r` is sampled at minute `10*(r+1)`. -/
noncomputable def inputResponse (θ : Rates) : Matrix (Fin 144) (Fin 1440) ℝ :=
  fun r j => if j.val < measurementMinute r then
    kernel θ ((measurementMinute r : ℝ) - (j.val : ℝ)) else 0

noncomputable def meanSeries (θ : Rates) (y₀ : ℝ) (u : Input) : Observations :=
  fun r => initialResponse θ r * y₀ + Matrix.mulVec (inputResponse θ) u r

noncomputable def supportCount (u : Input) : ℕ := by
  classical
  exact (Function.support u).toFinset.card

def nonnegativeInputs : Set Input := {u | ∀ j, 0 ≤ u j}

def feasibleRates : Set Rates :=
  {θ | 0 ≤ θ.2 ∧ θ.2 < θ.1 ∧ 4 * θ.2 ≤ θ.1}

def relaxedDomain : Set (Rates × Input) :=
  {x | x.1 ∈ feasibleRates ∧ x.2 ∈ nonnegativeInputs}

noncomputable def sparseDomain : Set (Rates × Input) :=
  {x | x ∈ relaxedDomain ∧ 15 ≤ supportCount x.2 ∧ supportCount x.2 ≤ 22}

noncomputable def squaredResidual (y : Observations) (y₀ : ℝ)
    (θ : Rates) (u : Input) : ℝ :=
  ∑ r : Fin 144, (y r - meanSeries θ y₀ u r) ^ 2

noncomputable def objective (y : Observations) (y₀ lam p : ℝ)
    (θ : Rates) (u : Input) : ℝ :=
  squaredResidual y y₀ θ u / 2 + lam * ∑ j : Fin 1440, Real.rpow |u j| p

/-- Rate and input sequences `θ` and `u` follow the ideal coordinate-descent steps for
`J(η, v) = (1/2) * ∑ r, (y r - (Aη*y₀ + Bη*v) r)^2 + lam * ∑ j, |v j|^p`, with `Aη*y₀ + Bη*v`
the mean series of `initialResponse` and `inputResponse`: `θ 0` is feasible
(`θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`), `u 0` is nonnegative, and for every `l`, `u (l+1)` minimizes
`J(θ l, ·)` over nonnegative inputs and `θ (l+1)` minimizes `J(·, u (l+1))` over feasible rates.
No assertion is made that such sequences exist. -/
noncomputable def idealIterates (y : Observations) (y₀ lam p : ℝ)
    (θ : ℕ → Rates) (u : ℕ → Input) : Prop :=
  θ 0 ∈ feasibleRates ∧ u 0 ∈ nonnegativeInputs ∧
    ∀ l : ℕ,
      u (l + 1) ∈ nonnegativeInputs ∧
      IsMinOn (objective y y₀ lam p (θ l)) nonnegativeInputs (u (l + 1)) ∧
      θ (l + 1) ∈ feasibleRates ∧
      IsMinOn (fun η => objective y y₀ lam p η (u (l + 1)))
        feasibleRates (θ (l + 1))

/-- For a fitted-input path `fit`, giving an input for each weight, the regularization weights
`λ > 0` for which `fit λ` is nonnegative and has at least 15 and at most 22 nonzero entries. -/
noncomputable def sparsityWeights (fit : ℝ → Input) : Set ℝ :=
  {lam | 0 < lam ∧ fit lam ∈ nonnegativeInputs ∧
    15 ≤ supportCount (fit lam) ∧ supportCount (fit lam) ≤ 22}

/-- The data of the sparse cortisol deconvolution model for a noise law `noiseLaw` on the 144
observations, each field fixed by its equation. Write `Aθ*y₀ + Bθ*u` for the mean series of
`initialResponse` and `inputResponse`, call rates feasible when `θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`,
and let `J(θ, u) = (1/2) * ∑ r, (y r - (Aθ*y₀ + Bθ*u) r)^2 + lam * ∑ j, |u j|^p`.
* `observationLaw θ y₀ u`, for `θ₁ > θ₂ ≥ 0` and a nonnegative input `u`, is the law of
  `Aθ*y₀ + Bθ*u + v` for `v` drawn from `noiseLaw`.
* `sparseInfimum y y₀` is the infimum of `∑ r, (y r - (Aθ*y₀ + Bθ*u) r)^2` over feasible rates
  and nonnegative inputs with at least 15 and at most 22 nonzero entries.
* For `lam > 0` and `0 < p ≤ 2`, `relaxedSolutions y y₀ lam p` is the set of minimizers of `J`
  over feasible rates and nonnegative inputs, and `coordinateIterations y y₀ lam p` is the set
  of sequence pairs satisfying `idealIterates y y₀ lam p`.
* `cappedInputOutputs cap` is the set of nonnegative inputs with at most `cap` nonzero entries,
  the admissible outputs of the source's FOCUSS-type reweighted-norm update, not identified
  with the ideal input minimizer.
* `selectableWeights fit` is `sparsityWeights fit`, and `gcvChoices fit gcvScore` is the set of
  weights in `sparsityWeights fit` at which the supplied score `gcvScore` is least on that set;
  no score formula or existence of a least weight is imposed. -/
structure DeconvolutionSpecification (noiseLaw : Measure Observations) where
  observationLaw : Rates → ℝ → Input → Measure Observations
  observationLaw_eq : ∀ (θ : Rates) (y₀ : ℝ) (u : Input),
    0 ≤ θ.2 → θ.2 < θ.1 → u ∈ nonnegativeInputs →
      observationLaw θ y₀ u = noiseLaw.map (fun v => meanSeries θ y₀ u + v)
  sparseInfimum : Observations → ℝ → ℝ
  sparseInfimum_eq : ∀ (y : Observations) (y₀ : ℝ),
    sparseInfimum y y₀ =
      sInf ((fun x : Rates × Input => squaredResidual y y₀ x.1 x.2) '' sparseDomain)
  relaxedSolutions : Observations → ℝ → ℝ → ℝ → Set (Rates × Input)
  relaxedSolutions_eq : ∀ (y : Observations) (y₀ lam p : ℝ),
    0 < lam → 0 < p → p ≤ 2 →
      relaxedSolutions y y₀ lam p = {x | x ∈ relaxedDomain ∧
        IsMinOn (fun z : Rates × Input => objective y y₀ lam p z.1 z.2) relaxedDomain x}
  coordinateIterations : Observations → ℝ → ℝ → ℝ →
    Set ((ℕ → Rates) × (ℕ → Input))
  coordinateIterations_eq : ∀ (y : Observations) (y₀ lam p : ℝ),
    0 < lam → 0 < p → p ≤ 2 →
      coordinateIterations y y₀ lam p = {x | idealIterates y y₀ lam p x.1 x.2}
  cappedInputOutputs : ℕ → Set Input
  cappedInputOutputs_eq : ∀ cap : ℕ,
    cappedInputOutputs cap = {u | u ∈ nonnegativeInputs ∧ supportCount u ≤ cap}
  selectableWeights : (ℝ → Input) → Set ℝ
  selectableWeights_eq : ∀ fit : ℝ → Input, selectableWeights fit = sparsityWeights fit
  gcvChoices : (ℝ → Input) → (ℝ → ℝ) → Set ℝ
  gcvChoices_eq : ∀ (fit : ℝ → Input) (gcvScore : ℝ → ℝ),
    gcvChoices fit gcvScore = {lam | lam ∈ sparsityWeights fit ∧
      IsMinOn gcvScore (sparsityWeights fit) lam}

/-- **Sparse deconvolution of pulsatile cortisol.** Sparse deconvolution recovers the times and
sizes of the secretory events behind a sampled cortisol series by fitting a two-compartment model
driven by impulses, under the constraint that only a few impulses occur. The estimation is a
sparsity-constrained least-squares problem, relaxed by a power-norm penalty and approached using
coordinate descent.

**Definition.** Let $\mathbf u=(q_1,\dots,q_N)\ge0$, with $N=1440$, be the vector of minute-grid
input amounts over $24$ hours. Let $y_{t_k}$ be the measured serum cortisol concentration at minute
$k\in\{10,20,\dots,10M\}$, with $M=144$, let $y_0$ be the initial serum level, and let $\mathbf v$
be Gaussian measurement noise. Write $\theta_1$ for the infusion rate from the adrenal glands into
serum and $\theta_2$ for the clearance rate, restricted here to $\theta_1>\theta_2\ge0$. The
source's discrete input-output model is

$$\mathbf y=A_\theta\,y_0+B_\theta\,\mathbf u+\mathbf v,\qquad a_{t_k}=e^{-\theta_2k},$$

where the row of $B_\theta$ for the measurement at minute $k$ is

$$b_{t_k}=\bigl(\kappa(k),\ \kappa(k-1),\ \dots,\ \kappa(1),\
\underbrace{0,\dots,0}_{N-k}\bigr),\qquad
\kappa(s)=\frac{\theta_1}{\theta_1-\theta_2}\bigl(e^{-\theta_2s}-e^{-\theta_1s}\bigr).$$

The *deconvolution problem* is

$$\inf_{\theta,\mathbf u}\ \|\mathbf y-A_\theta y_0-B_\theta\mathbf u\|_2^2\quad\text{subject
to}\quad 15\le\|\mathbf u\|_0\le22,\ \ \mathbf u\ge0,\ \ 4\theta_2\le\theta_1,\ \
\theta_1>\theta_2\ge0,$$

with $\|\mathbf u\|_0$ the number of nonzero entries; attainment of this infimum is not asserted.
Its relaxation uses a regularization parameter $\lambda>0$ and seeks minimizers of

$$J_\lambda(\theta,\mathbf u)=\tfrac12\|\mathbf y-A_\theta y_0-B_\theta\mathbf
u\|_2^2+\lambda\,\|\mathbf u\|_p^p,\qquad 0<p\le2,$$

over $\mathbf u\ge0$ and the same constraints on $\theta$. The ideal coordinate-minimization steps
are $\mathbf u^{(l+1)}\in\arg\min_{\mathbf u\ge0}J_\lambda(\theta^{(l)},\mathbf u)$ and
$\theta^{(l+1)}\in\arg\min_\theta J_\lambda(\theta,\mathbf u^{(l+1)})$, with the latter minimization
over feasible $\theta$. The source carries out the first step by a re-weighted-norm (FOCUSS-type)
method; only its admissible outputs, nonnegative inputs with at most the prescribed number of
nonzeros, are specified. For a supplied fitted-input path $\lambda\mapsto\mathbf u(\lambda)$, the
selectable weights are the $\lambda>0$ with $\mathbf u(\lambda)\ge0$ and
$15\le\|\mathbf u(\lambda)\|_0\le22$; the generalized cross-validation choices are those at which a
supplied score is least.

Source: R. T. Faghih, M. A. Dahleh, G. K. Adler, E. B. Klerman and E. N. Brown, "Deconvolution of
Serum Cortisol Levels by Using Compressed Sensing", *PLoS ONE* 9(1) (2014) e85204,
<https://doi.org/10.1371/journal.pone.0085204>; open-access published version: Methods, "Model
formulation", Equations (1)–(5) and the definitions of $a_{t_k}$, $b_{t_k}$, $A_\theta$, $B_\theta$;
"Estimation", the constraints, problem (6), the relaxation (7), the coordinate-descent steps
(8)–(9), the FOCUSS variant and the choice of $\lambda$. -/
public def_wanted sparse_deconvolution (noiseLaw : Measure Observations)
    (hGaussian : IsGaussian noiseLaw) : DeconvolutionSpecification noiseLaw

end WantedExt.Biology.SparseCortisolDeconvolutionWanted
