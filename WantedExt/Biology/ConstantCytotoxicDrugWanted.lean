/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.ConstantCytotoxicDrugWanted

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal ContDiff

noncomputable def populationMass (u : ℝ → ℝ) : ℝ := ∫ x, u x

noncomputable def meanPhenotype (u : ℝ → ℝ) : ℝ :=
  (populationMass u)⁻¹ * ∫ x, x * u x

noncomputable def phenotypeVariance (u : ℝ → ℝ) : ℝ :=
  (populationMass u)⁻¹ * (∫ x, x ^ 2 * u x) - meanPhenotype u ^ 2

noncomputable def effectiveFitness (γ η C : ℝ) : ℝ := γ - η * C / (η + C)

noncomputable def effectiveSelection (η C : ℝ) : ℝ := η + C

noncomputable def selectedPhenotype (η C : ℝ) : ℝ := C / (η + C)

noncomputable def equilibriumVariance (β η C : ℝ) : ℝ :=
  Real.sqrt (β / effectiveSelection η C)

/-- The mass expression is totalized; it represents a positive population only
when the effective fitness exceeds the diffusion-selection threshold. -/
noncomputable def equilibriumMass (β γ η d C : ℝ) : ℝ :=
  (effectiveFitness γ η C - Real.sqrt (β * effectiveSelection η C)) / d

/-- `gaussianPDFReal` takes variance, rather than standard deviation. -/
noncomputable def equilibriumDensity (β γ η d C : ℝ) (x : ℝ) : ℝ :=
  equilibriumMass β γ η d C *
    gaussianPDFReal (selectedPhenotype η C)
      ⟨equilibriumVariance β η C, Real.sqrt_nonneg _⟩ x

def SpatialDecay (u : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (iteratedDeriv k u) atTop (𝓝 0) ∧
    Tendsto (iteratedDeriv k u) atBot (𝓝 0)

/-- The time coordinate is the first argument of `n`. The initial trace is taken
in `L¹`; no finite initial first or second moment is required. -/
def IsClassicalSolution (β γ η d C : ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x, 0 ≤ n t x) ∧
  (∀ t ≥ 0, Integrable (n t)) ∧
  MemLp (n 0) 1 volume ∧ MemLp (n 0) ∞ volume ∧
  (∃ K : Set ℝ, IsCompact K ∧ 0 < volume K ∧
    ∀ᵐ x ∂volume.restrict K, 0 < n 0 x) ∧
  Tendsto (fun t => ∫ x, |n t x - n 0 x|) (𝓝[>] 0) (𝓝 0) ∧
  (∀ t > 0, ContDiff ℝ ∞ (n t)) ∧
  (∀ t ≥ 0, SpatialDecay (n t)) ∧
  (∀ t > 0, ∀ x, HasDerivAt (fun s => n s x)
    (β * iteratedDeriv 2 (n t) x +
      (γ - η * x ^ 2 - d * populationMass (n t) - C * (x - 1) ^ 2) * n t x) t)

def IsNontrivialEquilibrium (β γ η d C : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ Integrable u ∧ MemLp u ∞ volume ∧
  0 < populationMass u ∧ ContDiff ℝ ∞ u ∧ SpatialDecay u ∧
  (∀ x, β * iteratedDeriv 2 u x +
    (γ - η * x ^ 2 - d * populationMass u - C * (x - 1) ^ 2) * u x = 0)

/-- Equilibrium phenotype distribution under a constant cytotoxic drug on all of `ℝ`.
For nonnegative dose, effective fitness at or below the diffusion-selection threshold
gives extinction, including equality. Above it, mass, mean and variance converge to
the stated values, and the unique nontrivial nonnegative equilibrium is Gaussian.
The selected phenotype increases from zero towards one, while equilibrium variance
and the mass expression decrease with dose. Zero dose gives the drug-free formulas.

The admissible solution class spells out spatial smoothness, the classical time
derivative, finite population mass, and the initial `L¹` trace. The compact set in
the initial positivity assumption has positive Lebesgue measure, making the initial
population nontrivial. Positive-time moment integrability is a conclusion, not an
extra finite-moment assumption on the initial density. Equilibrium uniqueness is
within the integrable, bounded, smooth, decaying nonnegative class defined above.

Source: T. Lorenzi, R. H. Chisholm and J. Clairambault, "Tracking the evolution of
cancer cell populations through the mathematical lens of phenotype-structured
equations", Biology Direct (2016), Methods Eqs. (1)–(7); Results, Theorems 1–2,
Eqs. (9)–(18); Appendix 1, Lemmas 1–2, Eqs. (19)–(23); Appendix 2, Eq. (25).
https://doi.org/10.1186/s13062-016-0143-4, PMCID PMC4994266. -/
public theorem_wanted constantCytotoxicDrug_equilibrium
    (β γ η d : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hη : 0 < η) (hd : 0 < d) :
    (∀ (C : ℝ) (hC : 0 ≤ C) (n : ℝ → ℝ → ℝ),
      IsClassicalSolution β γ η d C n →
      (∀ t > 0, Integrable (fun x => x * n t x) ∧
        Integrable (fun x => x ^ 2 * n t x)) ∧
      (effectiveFitness γ η C ≤ Real.sqrt (β * effectiveSelection η C) →
        Tendsto (fun t => populationMass (n t)) atTop (𝓝 0)) ∧
      (Real.sqrt (β * effectiveSelection η C) < effectiveFitness γ η C →
        0 < equilibriumMass β γ η d C ∧
        Tendsto (fun t => populationMass (n t)) atTop
          (𝓝 (equilibriumMass β γ η d C)) ∧
        IsNontrivialEquilibrium β γ η d C (equilibriumDensity β γ η d C) ∧
        (∀ u : ℝ → ℝ, IsNontrivialEquilibrium β γ η d C u →
          u = equilibriumDensity β γ η d C) ∧
        populationMass (equilibriumDensity β γ η d C) = equilibriumMass β γ η d C ∧
        meanPhenotype (equilibriumDensity β γ η d C) = selectedPhenotype η C ∧
        phenotypeVariance (equilibriumDensity β γ η d C) = equilibriumVariance β η C ∧
        Tendsto (fun t => meanPhenotype (n t)) atTop (𝓝 (selectedPhenotype η C)) ∧
        Tendsto (fun t => phenotypeVariance (n t)) atTop (𝓝 (equilibriumVariance β η C)))) ∧
    (∀ C ≥ 0, ∀ x : ℝ, equilibriumDensity β γ η d C x =
      equilibriumMass β γ η d C *
        Real.rpow (effectiveSelection η C / β) (1 / 4 : ℝ) / Real.sqrt (2 * Real.pi) *
        Real.exp (-(1 / 2 : ℝ) * Real.sqrt (effectiveSelection η C / β) *
          (x - selectedPhenotype η C) ^ 2)) ∧
    StrictMonoOn (selectedPhenotype η) (Set.Ici 0) ∧
    selectedPhenotype η 0 = 0 ∧
    (∀ C > 0, 0 < selectedPhenotype η C ∧ selectedPhenotype η C < 1) ∧
    Tendsto (selectedPhenotype η) atTop (𝓝 1) ∧
    StrictAntiOn (equilibriumVariance β η) (Set.Ici 0) ∧
    StrictAntiOn (equilibriumMass β γ η d) (Set.Ici 0) ∧
    (∀ C ≥ 0, HasDerivAt (effectiveFitness γ η)
      (-(η ^ 2) / (η + C) ^ 2) C ∧ -(η ^ 2) / (η + C) ^ 2 < 0) ∧
    StrictMonoOn (effectiveSelection η) (Set.Ici 0) ∧
    effectiveFitness γ η 0 = γ ∧ effectiveSelection η 0 = η ∧
    equilibriumVariance β η 0 = Real.sqrt (β / η) ∧
    equilibriumMass β γ η d 0 = (γ - Real.sqrt (β * η)) / d ∧
    (effectiveFitness γ η 0 ≤ Real.sqrt (β * effectiveSelection η 0) ↔ γ ^ 2 ≤ β * η)

end WantedExt.Biology.ConstantCytotoxicDrugWanted
