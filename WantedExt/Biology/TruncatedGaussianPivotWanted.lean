/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.BinarySegmentation
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

namespace WantedExt.Biology.TruncatedGaussianPivotWanted

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- The saturated data law: `θ + ε`, with independent `N(0, σ²)` noise coordinates. -/
noncomputable def dataLaw {n : ℕ} (θ : Fin n → ℝ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.map (fun ε => θ + ε)
    (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)

/-- Orthogonal projection onto `vᗮ`, using the Euclidean squared norm `v ⬝ᵥ v`. -/
noncomputable def orthogonalProjection {n : ℕ} (v y : Fin n → ℝ) : Fin n → ℝ :=
  y - ((v ⬝ᵥ y) / (v ⬝ᵥ v)) • v

/-- The coefficients `ρ = Γ v / (vᵀv)` of the contrast in the selection inequalities. -/
noncomputable def rho {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    Fin r → ℝ :=
  fun j => (Γ *ᵥ v) j / (v ⬝ᵥ v)

/-- `τ = σ * √(v ⬝ᵥ v)`, that is `σ ‖v‖₂`: the scale that standardises the contrast `vᵀy`;
it is the contrast's standard deviation under `dataLaw θ σ` when `σ ≥ 0`. -/
noncomputable def tau {n : ℕ} (v : Fin n → ℝ) (σ : ℝ) : ℝ :=
  σ * Real.sqrt (v ⬝ᵥ v)

/-- Lower truncation bound `vᵀy - min_{ρⱼ > 0} (Γy)ⱼ / ρⱼ`.
The infimum is in the extended reals; an empty infimum is `+∞`, giving bound `-∞`. -/
noncomputable def lowerBound {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v y : Fin n → ℝ) : EReal :=
  (↑(v ⬝ᵥ y) : EReal) -
    ⨅ j : {j : Fin r // 0 < rho Γ v j}, (↑((Γ *ᵥ y) j / rho Γ v j) : EReal)

/-- Upper truncation bound `vᵀy - max_{ρⱼ < 0} (Γy)ⱼ / ρⱼ`.
The supremum is in the extended reals; an empty supremum is `-∞`, giving bound `+∞`. -/
noncomputable def upperBound {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v y : Fin n → ℝ) : EReal :=
  (↑(v ⬝ᵥ y) : EReal) -
    ⨆ j : {j : Fin r // rho Γ v j < 0}, (↑((Γ *ᵥ y) j / rho Γ v j) : EReal)

/-- The real interval between the possibly infinite truncation bounds. -/
noncomputable def truncationInterval {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v y : Fin n → ℝ) : Set ℝ :=
  {t | lowerBound Γ v y ≤ (t : EReal) ∧ (t : EReal) ≤ upperBound Γ v y}

/-- `Φ(x / τ)`, extended to `-∞` and `+∞` by `0` and `1`. -/
noncomputable def endpointCDF (τ : ℝ) (x : EReal) : ℝ :=
  if x = ⊥ then 0 else if x = ⊤ then 1 else cdf (gaussianReal 0 1) (x.toReal / τ)

/-- The upper-tail truncated-Gaussian pivot at mean `0`,
`(Φ(U / τ) - Φ(vᵀy / τ)) / (Φ(U / τ) - Φ(L / τ))`, with `τ = tau v σ`, `L = lowerBound Γ v y`
and `U = upperBound Γ v y` evaluated at the same data `y`, `Φ` the standard Gaussian CDF, and
`Φ(-∞) = 0`, `Φ(+∞) = 1` as in `endpointCDF`. Real division is totalized (`x / 0 = 0`) outside
the positive-mass, positive-scale setting. -/
noncomputable def selectivePValue {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v : Fin n → ℝ) (σ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (endpointCDF (tau v σ) (upperBound Γ v y) -
      cdf (gaussianReal 0 1) ((v ⬝ᵥ y) / tau v σ)) /
    (endpointCDF (tau v σ) (upperBound Γ v y) -
      endpointCDF (tau v σ) (lowerBound Γ v y))

/-- **Polyhedral selective Gaussian law and exact one-sided pivot.** Fix a selected record;
the selection matrix and nonzero contrast depend only on that record. Under the saturated
Gaussian model, suppose its measurable selection event has positive probability and agrees
with the closed selection cone up to a Lebesgue-null set. Conditional on selection, the regular
conditional law of `vᵀY` given its orthogonal projection is, almost everywhere, `N(vᵀθ, τ²)`
restricted to the indicated interval and normalized. Its normalizing mass is positive.
Under `vᵀθ = 0`, the upper-tail pivot is uniform on `[0,1]` conditional on selection, and
rejection at `p ≤ α` has conditional probability exactly `α` for every `α ∈ [0,1]`.

The nondegenerate case assumes `σ > 0`; positive selection probability and an almost-everywhere
conditional law avoid conditioning by normalization on a null projection singleton.
For binary segmentation, the cone hypothesis is supplied by
`MathlibExt.Probability.Statistics.BinarySegmentation.exists_polyhedral_selectionEvent`
with its existing `selectionEvent` and feasible ordered locations and directions. For wild
binary segmentation, Hyun et al. (2021, Section 3.1.2, Proposition 2) give a polyhedral selection
event when the selected record also contains the sampled intervals and the winning interval at
each step.

Sources: S. Hyun, K. Z. Lin, M. G'Sell and R. J. Tibshirani, "Post-selection inference for
changepoint detection algorithms with application to copy number variation data", Biometrics
77 (2021), 1037–1049, published Eqs. 5, 8–9 and Section 3.1.2, Proposition 2,
DOI: 10.1111/biom.13422; J. D. Lee, D. L. Sun, Y. Sun and J. E. Taylor, "Exact post-selection
inference, with application to the lasso", Annals of Statistics 44 (2016), 907–927,
DOI: 10.1214/15-AOS1371. -/
public theorem_wanted selective_gaussian_pivot {n r : ℕ} {Record : Type*}
    (select : (Fin n → ℝ) → Record) (selected : Record)
    (matrices : Record → Matrix (Fin r) (Fin n) ℝ)
    (contrasts : Record → (Fin n → ℝ)) (θ : Fin n → ℝ) (σ : ℝ)
    (hσ : 0 < σ) (hv : contrasts selected ≠ 0)
    (hselection : MeasurableSet {y | select y = selected})
    (hcselection : 0 < dataLaw θ σ {y | select y = selected})
    (hpoly : volume (symmDiff {y | select y = selected}
      {y | ∀ j, 0 ≤ (matrices selected *ᵥ y) j}) = 0) :
    let Γ := matrices selected
    let v := contrasts selected
    let μ := (dataLaw θ σ)[|{y | select y = selected}]
    let ν := gaussianReal (v ⬝ᵥ θ) (tau v σ ^ 2).toNNReal
    (∀ᵐ y ∂μ,
      0 < ν (truncationInterval Γ v y) ∧
      0 < endpointCDF (tau v σ) (upperBound Γ v y) -
        endpointCDF (tau v σ) (lowerBound Γ v y) ∧
      condDistrib (fun z => v ⬝ᵥ z) (orthogonalProjection v) μ (orthogonalProjection v y) =
        ν[|truncationInterval Γ v y]) ∧
    (v ⬝ᵥ θ = 0 →
      HasLaw (selectivePValue Γ v σ) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        μ {y | selectivePValue Γ v σ y ≤ α} = ENNReal.ofReal α)

end WantedExt.Biology.TruncatedGaussianPivotWanted
