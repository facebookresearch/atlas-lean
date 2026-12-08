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

/-!
# Mean-field representation of two-layer neural networks

Integral representations, empirical networks, and the convex squared-loss risk functional.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CSLibExt.MachineLearning.NeuralNetworks

/-- The mean-field network associated with a parameter measure. Its representation domain
consists of probability measures with integrable neuron outputs at almost every input. -/
noncomputable def meanFieldNetwork {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (μ : Measure Θ) (x : X) : ℝ :=
  ∫ θ, Φ (θ, x) ∂μ

/-- An integral representation under a probability measure, with integrability and equality
at almost every input under the input distribution `ρ`. -/
def IsMeanFieldRepresentation {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (ρ : Measure X) (f : X → ℝ) (μ : Measure Θ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂ρ,
    Integrable (fun θ ↦ Φ (θ, x)) μ ∧ f x = ∫ θ, Φ (θ, x) ∂μ

/-- The empirical parameter measure in mean-field scaling; it has mass one for positive width. -/
noncomputable def meanFieldEmpiricalMeasure {Θ : Type*} [MeasurableSpace Θ]
    {m : ℕ} (θ : Fin m → Θ) : Measure Θ :=
  (m : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (θ j)

/-- The feature second moment under the joint input-label distribution, valued in `[0, ∞]`. -/
noncomputable def meanFieldFeatureMoment {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, ‖Φ (θ, z.1)‖ₑ ^ 2 ∂D

/-- Probability parameter measures with finite integrated feature second moment. -/
def IsMeanFieldAdmissible {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ : Measure Θ) : Prop :=
  IsProbabilityMeasure μ ∧ (∫⁻ θ, meanFieldFeatureMoment Φ D θ ∂μ) < ∞

/-- The linear potential `V(θ) = -𝔼[y Φ(θ, x)]`. -/
noncomputable def meanFieldPotential {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ : Θ) : ℝ :=
  -(∫ z, z.2 * Φ (θ, z.1) ∂D)

/-- The interaction kernel `U(θ, θ') = 𝔼[Φ(θ, x) Φ(θ', x)]`. -/
noncomputable def meanFieldInteraction {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ θ' : Θ) : ℝ :=
  ∫ z, Φ (θ, z.1) * Φ (θ', z.1) ∂D

/-- The squared-loss population risk in mean-field scaling. -/
noncomputable def meanFieldRisk {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ : Measure Θ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, (meanFieldNetwork Φ μ z.1 - z.2) ^ 2 ∂D

/-- **Mean-field representation of two-layer networks.** A jointly measurable neuron feature
represents networks by integration against probability parameter measures. For positive width,
the empirical measure gives exactly the normalized finite sum. With finite label second moment,
the risk on the finite integrated feature-second-moment domain has the linear-potential and
symmetric-interaction expansion and is convex under probability-measure mixtures.

The abstract measurable parameter space includes measurable subsets of Euclidean space.
Joint measurability supplies the measurability required for integration and Fubini; the extended
nonnegative moments encode genuine finiteness. Integrability of the potential and interaction
is asserted so the real-valued integrals in the expansion are well-defined on this domain.

Sources: S. Mei, A. Montanari and P.-M. Nguyen, *A mean field view of the landscape of two-layer
neural networks*, PNAS 115(33) (2018), E7665–E7671, §2,
https://doi.org/10.1073/pnas.1806579115; L. Chizat and F. Bach, *On the global convergence of
gradient descent for over-parameterized models using optimal transport*, NeurIPS 31 (2018), §2,
https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html. -/
public theorem_wanted meanField_representation {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) :
    (∀ (D : Measure (X × ℝ)) (μ : Measure Θ)
      (hμ : IsProbabilityMeasure μ)
      (hInt : ∀ᵐ x ∂(D.map Prod.fst), Integrable (fun θ ↦ Φ (θ, x)) μ),
      IsMeanFieldRepresentation Φ (D.map Prod.fst) (meanFieldNetwork Φ μ) μ) ∧
    (∀ (m : ℕ) (hm : 0 < m) (θ : Fin m → Θ),
      IsProbabilityMeasure (meanFieldEmpiricalMeasure θ) ∧
      ∀ x : X, Integrable (fun η ↦ Φ (η, x)) (meanFieldEmpiricalMeasure θ) ∧
        meanFieldNetwork Φ (meanFieldEmpiricalMeasure θ) x =
          (1 / (m : ℝ)) * ∑ j, Φ (θ j, x)) ∧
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
