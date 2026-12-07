/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace WantedExt.Biology.PoissonDNDSWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Six base substitutions, two neighbouring bases, and transcription strand. -/
abbrev SubstitutionClass := Fin 6 × (Fin 4 × Fin 4) × Bool

/-- `none` is synonymous; `some 0`, `some 1`, `some 2` are missense, nonsense, splice. -/
abbrev Impact := Option (Fin 3)

abbrev Cell := SubstitutionClass × Impact

/-- Natural parameters, or their coordinatewise logarithms when used as coefficients. -/
structure Parameters where
  density : ℝ
  rate : SubstitutionClass → ℝ
  omega : Fin 3 → ℝ

def Admissible (i₀ : SubstitutionClass) (p : Parameters) : Prop :=
  0 < p.density ∧ (∀ i, 0 < p.rate i) ∧ p.rate i₀ = 1 ∧ ∀ k, 0 < p.omega k

def impactFactor (p : Parameters) : Impact → ℝ
  | none => 1
  | some k => p.omega k

noncomputable def mean (L : Cell → ℕ) (p : Parameters) (c : Cell) : ℝ :=
  p.density * p.rate c.1 * L c * impactFactor p c.2

noncomputable def countLaw (L : Cell → ℕ) (p : Parameters) : Measure (Cell → ℕ) :=
  Measure.pi fun c => poissonMeasure (Real.toNNReal (mean L p c))

noncomputable def likelihood (L n : Cell → ℕ) (p : Parameters) : ℝ :=
  (countLaw L p).real {n}

noncomputable def logParameters (p : Parameters) : Parameters :=
  ⟨Real.log p.density, Real.log ∘ p.rate, Real.log ∘ p.omega⟩

noncomputable def expParameters (β : Parameters) : Parameters :=
  ⟨Real.exp β.density, Real.exp ∘ β.rate, Real.exp ∘ β.omega⟩

/-- The exposure offset is fixed by `L`; only the intercept and class effects are fitted. -/
noncomputable def predictor (L : Cell → ℕ) (β : Parameters) (c : Cell) : ℝ :=
  Real.log (L c : ℝ) + β.density + β.rate c.1 +
    (c.2.elim 0 fun k => β.omega k)

/-- Full canonical Poisson log likelihood on positive-exposure cells. Zero-exposure
cells contribute probability one when their observed counts are zero. -/
noncomputable def regressionLogLik (L n : Cell → ℕ) (β : Parameters) : ℝ :=
  ∑ c : Cell, if 0 < L c then
    (n c : ℝ) * predictor L β c - Real.exp (predictor L β c) -
      Real.log ((n c).factorial : ℝ)
    else 0

def logDomain (i₀ : SubstitutionClass) : Set Parameters :=
  {β | β.rate i₀ = 0}

def logNull (i₀ : SubstitutionClass) : Set Parameters :=
  {β | β.rate i₀ = 0 ∧ ∀ k, β.omega k = 0}

def logAlternative (i₀ : SubstitutionClass) : Set Parameters :=
  {β | β.rate i₀ = 0 ∧ β.omega 1 = β.omega 2}

/-- The missense effect and the common nonsense/essential-splice effect. -/
def alternativeEffects : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun k => LinearMap.proj (if k = 0 then (0 : Fin 2) else 1)

def alternativeOmega : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.range alternativeEffects

def nullOmega : Submodule ℝ (Fin 3 → ℝ) := ⊥

/-- The cohort dN/dS model has independent Poisson counts with spectrum- and
composition-adjusted means `t * rᵢ * Lᵢₖ * ωₖ`, with synonymous factor one.
Its joint likelihood is the canonical Poisson regression likelihood under the
logarithmic parameterization, with fixed offsets `log Lᵢₖ`. Maximizers correspond
when they exist; existence or uniqueness is not asserted. Zero site counts are
allowed: their counts are almost surely zero, and the log-linear identities and
regression sum use positive-exposure cells. Observed counts must be zero at zero
exposure. No full-rank design assumption is imposed.

Neutrality, positive selection and negative selection are interpreted as ratios
equal to, greater than and less than one, respectively. The likelihood-ratio
comparison fixes all three ratios to one under the null, and frees missense and
the shared nonsense/essential-splice ratio under the alternative. The omega images
of these logarithmic parameter domains are real subspaces of dimensions zero and
two, respectively, giving two additional selection coefficients. This is the
parameter count used for the usual two degrees of freedom; no exact finite-sample
chi-square distribution is asserted. The final identity applies to any pair in
these domains, hence also to fitted maximizers when they exist.

I. Martincorena, K. M. Raine, M. Gerstung et al., "Universal Patterns of Selection
in Cancer and Somatic Tissues", Cell 171 (2017),
https://doi.org/10.1016/j.cell.2017.09.042, STAR Methods: "Poisson framework",
"Substitution models", and "Likelihood ratio tests for the inference of selection". -/
public theorem_wanted poisson_dN_dS_logLinear (L n : Cell → ℕ)
    (i₀ : SubstitutionClass) (p : Parameters) (hp : Admissible i₀ p)
    (hzero : ∀ c, L c = 0 → n c = 0) :
    Fintype.card SubstitutionClass = 192 ∧
    Fintype.card Impact = 4 ∧
    iIndepFun (fun c : Cell => fun x : Cell → ℕ => x c) (countLaw L p) ∧
    (∀ c, HasLaw (fun x : Cell → ℕ => x c)
      (poissonMeasure (Real.toNNReal (mean L p c))) (countLaw L p)) ∧
    (∀ i, mean L p (i, none) = p.density * p.rate i * L (i, none)) ∧
    (∀ i k, mean L p (i, some k) =
      p.density * p.rate i * L (i, some k) * p.omega k) ∧
    (∀ c, L c = 0 → ∀ᵐ x ∂countLaw L p, x c = 0) ∧
    (∀ c, 0 < L c → Real.log (mean L p c) = predictor L (logParameters p) c) ∧
    likelihood L n p =
      ∏ c : Cell, Real.exp (-mean L p c) * mean L p c ^ n c /
        ((n c).factorial : ℝ) ∧
    0 < likelihood L n p ∧
    Real.log (likelihood L n p) = regressionLogLik L n (logParameters p) ∧
    logParameters p ∈ logDomain i₀ ∧
    expParameters (logParameters p) = p ∧
    (∀ β ∈ logDomain i₀,
      Admissible i₀ (expParameters β) ∧ logParameters (expParameters β) = β) ∧
    (IsMaxOn (likelihood L n) {q | Admissible i₀ q} p ↔
      IsMaxOn (regressionLogLik L n) (logDomain i₀) (logParameters p)) ∧
    (logParameters p ∈ logNull i₀ ↔ ∀ k, p.omega k = 1) ∧
    (logParameters p ∈ logAlternative i₀ ↔ p.omega 1 = p.omega 2) ∧
    logNull i₀ ⊆ logAlternative i₀ ∧
    Function.Injective alternativeEffects ∧
    (alternativeOmega : Set (Fin 3 → ℝ)) = {w | w 1 = w 2} ∧
    Parameters.omega '' logAlternative i₀ = (alternativeOmega : Set (Fin 3 → ℝ)) ∧
    Parameters.omega '' logNull i₀ = (nullOmega : Set (Fin 3 → ℝ)) ∧
    Module.finrank ℝ alternativeOmega = 2 ∧
    Module.finrank ℝ nullOmega = 0 ∧
    Module.finrank ℝ alternativeOmega - Module.finrank ℝ nullOmega = 2 ∧
    (∀ β₀ ∈ logNull i₀, ∀ β₁ ∈ logAlternative i₀,
      2 * (regressionLogLik L n β₁ - regressionLogLik L n β₀) =
        2 * Real.log (likelihood L n (expParameters β₁) /
          likelihood L n (expParameters β₀)))

end WantedExt.Biology.PoissonDNDSWanted
