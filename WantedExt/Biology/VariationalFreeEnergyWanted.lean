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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace WantedExt.Biology.VariationalFreeEnergyWanted

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- The measure $q \cdot \mu$ with density $q$ with respect to the base measure $\mu$, for a
nonnegative, finite-valued density $q$: it assigns $\int_A q \, d\mu$ to a measurable set $A$. -/
noncomputable def densityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ≥0) : Measure α :=
  μ.withDensity fun u => (q u : ℝ≥0∞)

/-- The evidence $p(y) = \int p(y, u) \, \mu(du) \in [0, \infty]$: the integral of the joint density
$p(y, u)$ against the base measure $\mu$, for fixed sensory data $y$ and a fixed model.

Source: Kiebel, Daunizeau and Friston (2008), Methods, "Variational Inversion",
Equations (3)–(4). -/
noncomputable def evidence {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint : α → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u, (joint u : ℝ≥0∞) ∂μ

/-- The posterior density $r(u) = p(y, u) / p(y)$, the joint density divided by the evidence
$p(y) = \int p(y, u) \, \mu(du)$; it is $0$ when the evidence is $0$ or $\infty$, and the posterior
density when the evidence is positive and finite. -/
noncomputable def posteriorDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint : α → ℝ≥0) (u : α) : ℝ≥0 :=
  joint u / (evidence μ joint).toNNReal

/-- A recognition density $q$: a measurable function $q \ge 0$ with $\int q(u) \, \mu(du) = 1$,
whose law $q \cdot \mu$ is absolutely continuous with respect to the posterior law $r \cdot \mu$,
where $r(u) = p(y, u) / p(y)$ is the posterior density. -/
def IsRecognitionDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint q : α → ℝ≥0) : Prop :=
  Measurable q ∧ (∫⁻ u, (q u : ℝ≥0∞) ∂μ) = 1 ∧
    densityMeasure μ q ≪ densityMeasure μ (posteriorDensity μ joint)

/-- The log ratio $\ln(q(u) / p(y, u))$ of the recognition density to the joint density, with
$x / 0 = 0$ and $\ln 0 = 0$; it is $0$ where either density vanishes. -/
noncomputable def logRatio {α : Type*} (joint q : α → ℝ≥0) (u : α) : ℝ :=
  Real.log ((q u : ℝ) / (joint u : ℝ))

/-- The variational free energy
$F(q, y) = \int \ln(q(u) / p(y, u)) \, (q \cdot \mu)(du)$, the integral of the log ratio against
the recognition law $q \cdot \mu$, taken in $[-\infty, +\infty]$ as the integral of its positive
part minus the integral of its negative part, each in $[0, \infty]$, with
$\infty - \infty = -\infty$, as in `EReal`. It is defined independently of KL divergence.

Source: Kiebel, Daunizeau and Friston (2008), Methods, "Variational Inversion",
Equation (4). -/
noncomputable def freeEnergy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (joint q : α → ℝ≥0) : EReal :=
  ((∫⁻ u, ENNReal.ofReal (logRatio joint q u) ∂(densityMeasure μ q)) : EReal) -
    ((∫⁻ u, ENNReal.ofReal (-logRatio joint q u) ∂(densityMeasure μ q)) : EReal)

/-- The energy $U = -\int (\ln p(y \mid u) + \ln p(u)) \, (q \cdot \mu)(du)$, the expected
negative log likelihood plus negative log prior under the recognition law $q \cdot \mu$, with
$\ln 0 = 0$; the integral is taken to be $0$ when the integrand is not integrable.

Source: Kiebel, Daunizeau and Friston (2008), Methods, "Variational Inversion",
the sentence after Equation (4). -/
noncomputable def energy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (likelihood prior q : α → ℝ≥0) : ℝ :=
  -∫ u, Real.log (likelihood u : ℝ) + Real.log (prior u : ℝ) ∂(densityMeasure μ q)

/-- The recognition entropy $S = -\int \ln q(u) \, (q \cdot \mu)(du)$ under the recognition law
$q \cdot \mu$, with $\ln 0 = 0$; the integral is taken to be $0$ when the integrand is not
integrable.

Source: Kiebel, Daunizeau and Friston (2008), Methods, "Variational Inversion",
the sentence after Equation (4). -/
noncomputable def entropy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ≥0) : ℝ :=
  -∫ u, Real.log (q u : ℝ) ∂(densityMeasure μ q)

/-- **Variational free energy bounds surprise.** For fixed sensory data and model, the joint
 density is likelihood times prior. The prior is normalized, as the source's prior density
 $p(u \mid m)$ is, though no conclusion uses this hypothesis. All densities are measurable and
 finite-valued, and the base measure is sigma-finite. Positive finite evidence normalizes the
 posterior. Every probability recognition density absolutely continuous with respect to this
 posterior has a well-defined extended free energy equal to surprise plus posterior KL divergence;
 equality in the bound holds exactly at the posterior, almost everywhere with respect to the
 base measure. Integrability of the two log expectations gives the finite energy–entropy formula.

 Comparing recognition densities, including members of any parametric family, orders free energy
 exactly as it orders posterior KL divergence. The gradient-flow clause is stated for a vector of
 `k` variational parameters in `ℝᵏ`: it assumes finite free energy throughout the family, a
 gradient `g` of the free energy at the current parameter and the flow `λ̇ = -c g`, and then both
 free energy and KL have instantaneous derivative `-c ‖g‖²`. It asserts no convergence.
 In Gaussian latent coordinates,
 the mean and covariance parameters are recognition moments; they are exact conditional posterior
 moments when the bound is attained.
 The sources do not prove the equality case, that the free energy is well defined with a finite
 negative part, the derivatives of the free energy and the divergence along the flow, or that the
 Gaussian moments are posterior moments when the bound is attained.

 Sources: S. J. Kiebel, J. Daunizeau and K. J. Friston, "A hierarchy of time-scales and the brain"
 (2008), Methods, "Variational Inversion", equations (3)–(5),
 https://doi.org/10.1371/journal.pcbi.1000209; K. Friston, "Hierarchical models in the brain"
 (2008), https://doi.org/10.1371/journal.pcbi.1000211. -/
public theorem_wanted variationalFreeEnergy_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (likelihood prior : α → ℝ≥0)
    (hLikelihood : Measurable likelihood) (hPrior : Measurable prior)
    (_hPriorMass : (∫⁻ u, (prior u : ℝ≥0∞) ∂μ) = 1)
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
    (∀ (k : ℕ) (family : EuclideanSpace ℝ (Fin k) → α → ℝ≥0),
      (∀ l, IsRecognitionDensity μ joint (family l)) →
      (∀ l, freeEnergy μ joint (family l) ≠ ⊤) →
      ∀ (param : ℝ → EuclideanSpace ℝ (Fin k)) (g : EuclideanSpace ℝ (Fin k)) (t c : ℝ),
        0 < c →
        HasGradientAt (fun l => (freeEnergy μ joint (family l)).toReal) g (param t) →
        HasDerivAt param (-c • g) t →
        HasDerivAt (fun s => (freeEnergy μ joint (family (param s))).toReal)
          (-c * ‖g‖ ^ 2) t ∧
        HasDerivAt (fun s => (klDiv (densityMeasure μ (family (param s))) R).toReal)
          (-c * ‖g‖ ^ 2) t ∧
        -c * ‖g‖ ^ 2 ≤ 0)

end WantedExt.Biology.VariationalFreeEnergyWanted
