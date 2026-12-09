/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.BarronSpace
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibExt.Probability.Statistics.Resampling.BootstrapMeanCLT

/-!
# Mean-field representation of two-layer neural networks

Integral representations, empirical networks, and the convex squared-loss risk functional.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CSLibExt.MachineLearning.NeuralNetworks

/-- For a parameter measure `μ`, `f_μ(x) = ∫ Φ(θ, x) dμ(θ)`, the real Bochner integral (zero if
the section is not integrable). -/
noncomputable def meanFieldNetwork {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (μ : Measure Θ) (x : X) : ℝ :=
  ∫ θ, Φ (θ, x) ∂μ

/-- A probability measure `μ` represents `f` under an input measure `ρ` if, for `ρ`-almost every
`x`, `Φ(·, x)` is `μ`-integrable and `f(x) = ∫ Φ(θ, x) dμ(θ)`. -/
def IsMeanFieldRepresentation {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (ρ : Measure X) (f : X → ℝ) (μ : Measure Θ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂ρ,
    Integrable (fun θ ↦ Φ (θ, x)) μ ∧ f x = ∫ θ, Φ (θ, x) ∂μ

/-- A probability parameter measure represents its mean-field network when the neuron output is
integrable in the parameter for almost every input under the input measure `ρ`. -/
theorem isMeanFieldRepresentation_meanFieldNetwork {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (Φ : Θ × X → ℝ) (ρ : Measure X) (μ : Measure Θ)
    (hμ : IsProbabilityMeasure μ) (hInt : ∀ᵐ x ∂ρ, Integrable (fun θ ↦ Φ (θ, x)) μ) :
    IsMeanFieldRepresentation Φ ρ (meanFieldNetwork Φ μ) μ :=
  ⟨hμ, hInt.mono fun _ hx ↦ ⟨hx, rfl⟩⟩

/-- For positive width `m` and parameters `θ₀, θ₁, …`, the empirical law of `θ₀, …, θ_{m-1}`
(`ProbabilityTheory.empiricalLaw θ m`) is a probability measure, every neuron output is
integrable against it, and the mean-field network at it is the normalized finite sum
`(1/m) ∑_{j < m} Φ(θⱼ, x)`. -/
theorem meanFieldNetwork_empiricalLaw {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace X] (Φ : Θ × X → ℝ) (θ : ℕ → Θ) {m : ℕ}
    (hm : 0 < m) :
    IsProbabilityMeasure (ProbabilityTheory.empiricalLaw θ m) ∧
      ∀ x : X, Integrable (fun η ↦ Φ (η, x)) (ProbabilityTheory.empiricalLaw θ m) ∧
        meanFieldNetwork Φ (ProbabilityTheory.empiricalLaw θ m) x =
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, Φ (θ j, x) :=
  ⟨ProbabilityTheory.isProbabilityMeasure_empiricalLaw θ hm, fun x ↦
    ⟨ProbabilityTheory.integrable_empiricalLaw θ m _,
      ProbabilityTheory.integral_empiricalLaw θ m (fun η ↦ Φ (η, x))⟩⟩

/-- For a data measure `D`, the feature second moment at `θ` is the extended nonnegative integral
`M_D(θ) = ∫ |Φ(θ, x)|² dD(x, y)`. -/
noncomputable def meanFieldFeatureMoment {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, ‖Φ (θ, z.1)‖ₑ ^ 2 ∂D

/-- Probability parameter measures with finite integrated feature second moment. -/
def IsMeanFieldAdmissible {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ : Measure Θ) : Prop :=
  IsProbabilityMeasure μ ∧ (∫⁻ θ, meanFieldFeatureMoment Φ D θ ∂μ) < ∞

/-- For a data measure `D`, the linear potential is `V(θ) = -∫ y Φ(θ, x) dD(x, y)`, the real
Bochner integral against `D` (zero if the integrand is not integrable). -/
noncomputable def meanFieldPotential {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ : Θ) : ℝ :=
  -(∫ z, z.2 * Φ (θ, z.1) ∂D)

/-- For a data measure `D`, the interaction kernel is `U(θ, θ') = ∫ Φ(θ, x) Φ(θ', x) dD(x, y)`,
the real Bochner integral against `D` (zero if the integrand is not integrable). -/
noncomputable def meanFieldInteraction {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ θ' : Θ) : ℝ :=
  ∫ z, Φ (θ, z.1) * Φ (θ', z.1) ∂D

/-- For a data measure `D` and parameter measure `μ`, the risk is
`R_D(μ) = ½ ∫ (f_μ(x) - y)² dD(x, y)`, with value zero if the squared residual is not
integrable. -/
noncomputable def meanFieldRisk {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ : Measure Θ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, (meanFieldNetwork Φ μ z.1 - z.2) ^ 2 ∂D

/-- **Mean-field risk of two-layer networks.** Let the neuron feature `Φ` be jointly measurable
and let `D` be a probability measure on inputs and labels with finite label second moment. Then
the interaction kernel is symmetric; `y Φ(θ, x)` is `D`-integrable whenever the feature second
moment at `θ` is finite; and `Φ(θ, x) Φ(θ', x)` is `D`-integrable whenever the feature second
moments at both `θ` and `θ'` are finite. For every probability parameter measure `μ` with finite
integrated feature second moment, `μ` represents its mean-field network under the input
marginal; the squared residual, the potential, the interaction kernel on `μ ⊗ μ` and its inner
integral are integrable; and the risk is
`½ ∫ y² dD + ∫ V dμ + ½ ∫∫ U(θ, θ') dμ(θ') dμ(θ)`. The set of such measures is closed under
mixtures `t μ + (1 - t) ν` with `t ∈ [0, 1]`, and the risk is convex along them.

The abstract measurable parameter space includes measurable subsets of Euclidean space.
Joint measurability supplies the measurability required for integration and Fubini; the extended
nonnegative moments encode genuine finiteness.

Chizat and Bach supply the particle formulation in a Euclidean parameter domain. The arbitrary
measurable-space formulation and the explicit finite-moment hypotheses below are the formulation
used here.

Sources: S. Mei, A. Montanari and P.-M. Nguyen, *A mean field view of the landscape of two-layer
neural networks*, PNAS 115(33) (2018), E7665–E7671, §2,
https://doi.org/10.1073/pnas.1806579115; L. Chizat and F. Bach, *On the global convergence of
gradient descent for over-parameterized models using optimal transport*, NeurIPS 31 (2018), §2,
https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html. -/
public theorem_wanted meanField_representation {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) :
    (∀ (D : Measure (X × ℝ)) (hD : IsProbabilityMeasure D)
      (hLabel : (∫⁻ z, ‖z.2‖ₑ ^ 2 ∂D) < ∞),
      (∀ θ θ' : Θ, meanFieldInteraction Φ D θ θ' = meanFieldInteraction Φ D θ' θ) ∧
      (∀ θ : Θ, meanFieldFeatureMoment Φ D θ < ∞ →
        Integrable (fun z ↦ z.2 * Φ (θ, z.1)) D) ∧
      (∀ θ θ' : Θ, meanFieldFeatureMoment Φ D θ < ∞ →
        meanFieldFeatureMoment Φ D θ' < ∞ →
        Integrable (fun z ↦ Φ (θ, z.1) * Φ (θ', z.1)) D) ∧
      (∀ (μ : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ),
        IsMeanFieldRepresentation Φ (D.map Prod.fst) (meanFieldNetwork Φ μ) μ ∧
        Integrable (fun z ↦ (meanFieldNetwork Φ μ z.1 - z.2) ^ 2) D ∧
        Integrable (meanFieldPotential Φ D) μ ∧
        Integrable (fun p : Θ × Θ ↦ meanFieldInteraction Φ D p.1 p.2) (μ.prod μ) ∧
        Integrable (fun θ ↦ ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ) μ ∧
        meanFieldRisk Φ D μ =
          (1 / 2 : ℝ) * (∫ z, z.2 ^ 2 ∂D) + (∫ θ, meanFieldPotential Φ D θ ∂μ) +
            (1 / 2 : ℝ) * ∫ θ, ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ ∂μ) ∧
      (∀ (μ ν : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ)
        (hν : IsMeanFieldAdmissible Φ D ν) (t : ℝ) (ht : t ∈ Set.Icc 0 1),
        IsMeanFieldAdmissible Φ D (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) ∧
        meanFieldRisk Φ D (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) ≤
          t * meanFieldRisk Φ D μ + (1 - t) * meanFieldRisk Φ D ν))

end CSLibExt.MachineLearning.NeuralNetworks
