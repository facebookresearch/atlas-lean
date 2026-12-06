/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Operations
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace WantedExt.Biology.VariationalFreeEnergyWanted

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- The law represented by a nonnegative, finite-valued density. -/
noncomputable def densityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ≥0) : Measure α :=
  μ.withDensity fun u => (q u : ℝ≥0∞)

/-- Evidence for fixed sensory data and a fixed model, obtained by integrating the joint density. -/
noncomputable def evidence {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint : α → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u, (joint u : ℝ≥0∞) ∂μ

/-- The posterior density when the evidence is positive and finite. -/
noncomputable def posteriorDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint : α → ℝ≥0) (u : α) : ℝ≥0 :=
  joint u / (evidence μ joint).toNNReal

/-- A measurable recognition density of mass one, absolutely continuous with respect to
 the posterior law. -/
def IsRecognitionDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint q : α → ℝ≥0) : Prop :=
  Measurable q ∧ (∫⁻ u, (q u : ℝ≥0∞) ∂μ) = 1 ∧
    densityMeasure μ q ≪ densityMeasure μ (posteriorDensity μ joint)

/-- The log ratio on the support of the recognition law. Values at zero densities are irrelevant
 under the absolute continuity assumption. -/
noncomputable def logRatio {α : Type*} (joint q : α → ℝ≥0) (u : α) : ℝ :=
  Real.log ((q u : ℝ) / (joint u : ℝ))

/-- Variational free energy, defined independently of KL divergence by the signed log-ratio
 integral. The negative part is finite under the hypotheses of `variationalFreeEnergy_bound`,
 so this value lies in `(-∞, +∞]`, including infinite divergence. -/
noncomputable def freeEnergy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint q : α → ℝ≥0) : EReal :=
  ((∫⁻ u, ENNReal.ofReal (logRatio joint q u) ∂(densityMeasure μ q)) : EReal) -
    ((∫⁻ u, ENNReal.ofReal (-logRatio joint q u) ∂(densityMeasure μ q)) : EReal)

/-- Expected negative log likelihood plus negative log prior; used only when integrable. -/
noncomputable def energy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (likelihood prior q : α → ℝ≥0) : ℝ :=
  -∫ u, Real.log (likelihood u : ℝ) + Real.log (prior u : ℝ) ∂(densityMeasure μ q)

/-- Recognition entropy; used only when the log density is integrable. -/
noncomputable def entropy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ≥0) : ℝ :=
  -∫ u, Real.log (q u : ℝ) ∂(densityMeasure μ q)

/-- **Variational free energy bounds surprise.** For fixed sensory data and model, the joint
 density is likelihood times prior. The prior is normalized, all densities are measurable and
 finite-valued, and the base measure is sigma-finite. Positive finite evidence normalizes the
 posterior. Every probability recognition density absolutely continuous with respect to this
 posterior has a well-defined extended free energy equal to surprise plus posterior KL divergence;
 equality in the bound holds exactly at the posterior, almost everywhere with respect to the
 base measure. Integrability of the two log expectations gives the finite energy–entropy formula.

 Comparing recognition densities, including members of any parametric family, orders free energy
 exactly as it orders posterior KL divergence. The scalar-parameter gradient-flow instance assumes
 finite free energy throughout the family and the stated derivatives; both free energy and KL
 have instantaneous derivative `-c * g^2`. It asserts no convergence.
 In Gaussian latent coordinates,
 the mean and covariance parameters are recognition moments; they are exact conditional posterior
 moments when the bound is attained. A restricted Gaussian family need not attain it.

 Sources: S. J. Kiebel, J. Daunizeau and K. J. Friston, "A hierarchy of time-scales and the brain"
 (2008), Methods, "Variational Inversion", equations (3)–(5),
 https://doi.org/10.1371/journal.pcbi.1000209; K. Friston, "Hierarchical models in the brain"
 (2008), https://doi.org/10.1371/journal.pcbi.1000211. -/
public theorem_wanted variationalFreeEnergy_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (likelihood prior : α → ℝ≥0)
    (hLikelihood : Measurable likelihood) (hPrior : Measurable prior)
    (hPriorMass : (∫⁻ u, (prior u : ℝ≥0∞) ∂μ) = 1)
    (hEvidencePos : 0 < evidence μ (fun u => likelihood u * prior u))
    (hEvidenceFinite : evidence μ (fun u => likelihood u * prior u) < ⊤) :
    let joint := fun u => likelihood u * prior u
    let r := posteriorDensity μ joint
    let R := densityMeasure μ r
    let surprise : ℝ := -Real.log (evidence μ joint).toReal
    IsProbabilityMeasure R ∧
    (∀ (q : α → ℝ≥0), IsRecognitionDensity μ joint q →
      (∫⁻ u, ENNReal.ofReal (-logRatio joint q u) ∂(densityMeasure μ q)) < ⊤ ∧
      freeEnergy μ joint q ≠ ⊥ ∧
      freeEnergy μ joint q = (surprise : EReal) + (klDiv (densityMeasure μ q) R : EReal) ∧
      (surprise : EReal) ≤ freeEnergy μ joint q ∧
      (freeEnergy μ joint q = (surprise : EReal) ↔ q =ᵐ[μ] r) ∧
      (Integrable (fun u => Real.log (likelihood u : ℝ) + Real.log (prior u : ℝ))
          (densityMeasure μ q) →
        Integrable (fun u => Real.log (q u : ℝ)) (densityMeasure μ q) →
        freeEnergy μ joint q = ((energy μ likelihood prior q - entropy μ q : ℝ) : EReal)) ∧
      (∀ (q' : α → ℝ≥0), IsRecognitionDensity μ joint q' →
        (freeEnergy μ joint q' ≤ freeEnergy μ joint q ↔
          klDiv (densityMeasure μ q') R ≤ klDiv (densityMeasure μ q) R)) ∧
      (∀ (n : ℕ) (X : α → EuclideanSpace ℝ (Fin n))
          (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
        Measurable X → S.PosSemidef →
        (densityMeasure μ q).map X = multivariateGaussian m S →
        (∫ u, X u ∂(densityMeasure μ q)) = m ∧
        (∀ i j, covariance (fun u => X u i) (fun u => X u j) (densityMeasure μ q) = S i j) ∧
        (freeEnergy μ joint q = (surprise : EReal) →
          (∫ u, X u ∂R) = m ∧
          ∀ i j, covariance (fun u => X u i) (fun u => X u j) R = S i j))) ∧
    (∀ (family : ℝ → α → ℝ≥0),
      (∀ s, IsRecognitionDensity μ joint (family s)) →
      (∀ s, freeEnergy μ joint (family s) ≠ ⊤) →
      ∀ (param : ℝ → ℝ) (t g c : ℝ), 0 < c →
        HasDerivAt (fun s => (freeEnergy μ joint (family s)).toReal) g (param t) →
        HasDerivAt param (-c * g) t →
        HasDerivAt (fun s => (freeEnergy μ joint (family (param s))).toReal) (-c * g ^ 2) t ∧
        HasDerivAt (fun s => (klDiv (densityMeasure μ (family (param s))) R).toReal)
          (-c * g ^ 2) t ∧
        -c * g ^ 2 ≤ 0)

end WantedExt.Biology.VariationalFreeEnergyWanted
