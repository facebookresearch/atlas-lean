/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.SnedecorF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Power gain from a correlated unaffected trait in two-trait QTL tests -/

@[expose] public section

namespace WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- The common within-genotype covariance matrix of the two traits, with standard deviations
$\sigma_1, \sigma_2$ and correlation $\rho$:
$$\Sigma = \begin{pmatrix} \sigma_1^2 & \rho\sigma_1\sigma_2 \\
\rho\sigma_1\sigma_2 & \sigma_2^2 \end{pmatrix}.$$ -/
def covariance (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ₁ ^ 2, ρ * σ₁ * σ₂; ρ * σ₁ * σ₂, σ₂ ^ 2]

/-- The noncentrality of the single-trait test, with group sizes $n_1, n_2$:
$$\lambda_1 = \frac{n_1 n_2}{n_1 + n_2} \cdot \frac{\delta_1^2}{\sigma_1^2},$$
with $x/0 = 0$. -/
noncomputable def singleTraitNoncentrality (n₁ n₂ : ℕ) (δ₁ σ₁ : ℝ) : ℝ :=
  ((n₁ : ℝ) * n₂ / (n₁ + n₂)) * δ₁ ^ 2 / σ₁ ^ 2

/-- The noncentrality of the joint test for the effect vector $\delta = (\delta_1, 0)$:
$$\lambda_2 = \frac{n_1 n_2}{n_1 + n_2}\, \delta^{\mathsf T} \Sigma^{-1} \delta,$$
with $\Sigma$ the within-genotype covariance matrix of the two traits and $x/0 = 0$. For
singular $\Sigma$ the inverse is taken to be the zero matrix. Cheng, Borevitz and Doerge (2013)
use it for nonsingular $\Sigma$ ($\sigma_1, \sigma_2 > 0$, $|\rho| < 1$). -/
noncomputable def jointNoncentrality (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ ρ : ℝ) : ℝ :=
  ((n₁ : ℝ) * n₂ / (n₁ + n₂)) *
    dotProduct ![δ₁, 0] ((covariance σ₁ σ₂ ρ)⁻¹.mulVec ![δ₁, 0])

/-- Noncentral `F(2,d;λ)` law: `(Z₁² + Z₂²)/2` divided by `V/d`, with independent
`Z₁ ~ N(√λ,1)`, `Z₂ ~ N(0,1)`, and `V ~ χ²_d`. The interpretation uses `λ ≥ 0`;
for negative inputs `Real.sqrt` is totalized to zero. Positive `d` makes this a probability
measure, and division on the null event `V = 0` retains Lean's totalized value. -/
noncomputable def noncentralFMeasure (d : ℕ) (hd : 0 < d) (nc : ℝ) :
    ProbabilityMeasure ℝ := by
  letI := isProbabilityMeasure_chiSquareMeasure hd
  exact ⟨(((gaussianReal (Real.sqrt nc) 1).prod (gaussianReal 0 1)).prod
    (chiSquareMeasure d)).map
      (fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)),
    inferInstance⟩

/-- Rejection probability for the joint test's alternative `F(2,d;λ)` law at the fixed
finite threshold `c`. The rejection event is the Borel set `Ioi c`. -/
noncomputable def jointPower (d : ℕ) (hd : 0 < d) (nc c : ℝ) : ℝ :=
  (noncentralFMeasure d hd nc : Measure ℝ).real (Ioi c)

/-- **Power gain from a correlated unaffected trait.** In a backcross or recombinant-inbred
population, take two nonempty genotype groups with total size `n = n₁ + n₂ > 3`, normal traits
within each group, common covariance `covariance σ₁ σ₂ ρ`, and mean difference `(δ₁,0)`.
The exact distributional formulation of the joint two-trait Hotelling test is
`F(2,n-3;λ₂)`, where `λ₂ = (n₁n₂/n) δᵀΣ⁻¹δ`. At zero noncentrality this is the prerequisite
central Snedecor law. With positive standard deviations and `δ₁ ≠ 0`, for `-1 < ρ < 1`,
`λ₂ = (n₁n₂/n) δ₁²/(σ₁²(1-ρ²)) = λ₁/(1-ρ²)`.
The noncentrality diverges and joint rejection probability tends to one as `ρ` approaches
either endpoint from within `(-1,1)`. Sample sizes, degrees of freedom, effect, standard
deviations, and the positive finite rejection threshold stay fixed during both limits.
The sample-size condition ensures a positive denominator degree of freedom; the singular
endpoint covariances are excluded. This is the joint test, rather than the incremental-trait
statistic.

Source: R. Cheng, J. Borevitz and R. W. Doerge, "Selecting informative traits for multivariate
quantitative trait locus mapping helps to gain optimal power", Genetics 195(3) (2013),
683–691, Equations (1)–(2) and Proposition 1, https://doi.org/10.1534/genetics.113.155937. -/
public theorem_wanted jointPower_tendsto_one (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ c : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : 3 < n₁ + n₂)
    (hδ₁ : δ₁ ≠ 0) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hc : 0 < c) :
    let d := n₁ + n₂ - 3
    let hd : 0 < d := Nat.sub_pos_of_lt hn
    let lambda₁ := singleTraitNoncentrality n₁ n₂ δ₁ σ₁
    let lambda₂ := jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂
    (noncentralFMeasure d hd 0 : Measure ℝ) = snedecorFMeasure 2 d ∧
    (∀ ρ ∈ Ioo (-1 : ℝ) 1,
      0 < lambda₂ ρ ∧
      lambda₂ ρ = ((n₁ : ℝ) * n₂ / (n₁ + n₂)) * δ₁ ^ 2 / (σ₁ ^ 2 * (1 - ρ ^ 2)) ∧
      lambda₂ ρ = lambda₁ / (1 - ρ ^ 2)) ∧
    Tendsto lambda₂ (𝓝[Ioo (-1 : ℝ) 1] 1) atTop ∧
    Tendsto lambda₂ (𝓝[Ioo (-1 : ℝ) 1] (-1)) atTop ∧
    Tendsto (fun ρ => jointPower d hd (lambda₂ ρ) c) (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 1) ∧
    Tendsto (fun ρ => jointPower d hd (lambda₂ ρ) c) (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 1)

end WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted
