/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # ENLOC enrichment parameterization of colocalization priors -/

@[expose] public section

namespace WantedExt.Biology.EnlocEnrichmentWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- The per-SNP probability of complex-trait indicator `γ` and molecular-trait indicator `d`.
Trait 1 is molecular and trait 2 is complex. With one variant, the categorical configuration
prior has exactly four cells, so its null mass is the per-SNP `p₀₀`. -/
def snpMass (P : ColocPrior Unit) (γ d : Bool) : ℝ :=
  P.categoricalPrior (if d then some () else none, if γ then some () else none)

/-- The molecular-trait marginal probability at indicator `d`. -/
def molecularMass (P : ColocPrior Unit) (d : Bool) : ℝ :=
  snpMass P false d + snpMass P true d

/-- The complex-trait marginal probability at indicator `γ`. -/
def complexMass (P : ColocPrior Unit) (γ : Bool) : ℝ :=
  snpMass P γ false + snpMass P γ true

/-- Conditional complex-trait causality given molecular-trait indicator `d`.
The enrichment model requires positive mass for the conditioning event. -/
noncomputable def conditionalComplex (P : ColocPrior Unit) (d : Bool) : ℝ :=
  snpMass P true d / molecularMass P d

/-- Log odds, used on probabilities strictly between zero and one. -/
noncomputable def logOdds (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- The per-SNP prior `P` follows ENLOC's logistic enrichment model with real parameters `α₀` and `α₁`: for each molecular-trait indicator `d`, the marginal `molecularMass P d` is positive and the conditional complex-trait probability `conditionalComplex P d` equals `sigmoid (α₀ + α₁ d)`, with `d` read as 0 or 1. -/
def HasEnrichment (P : ColocPrior Unit) (α₀ α₁ : ℝ) : Prop :=
  ∀ d : Bool, 0 < molecularMass P d ∧
    conditionalComplex P d = Real.sigmoid (α₀ + α₁ * (if d then 1 else 0))

/-- ENLOC's finite log-odds parameterization is equivalent to a strictly positive four-cell
per-SNP prior with the stated coloc parameter conversion. It gives the joint causal
probability, determines the complex-trait marginal from `(p_d, α₀, α₁)`, identifies `α₁` as
the log odds ratio of molecular causality conditional on complex-trait causality, and makes
zero enrichment equivalent to prior independence, as in eCAVIAR.

The domain of finite log odds is expressed by the equivalence, rather than interpreting
totalized real logarithms at zero as finite odds. `ColocPrior Unit` represents one SNP's
four-cell distribution; its categorical null mass agrees with `1 - p_mol - p_cx - p₁₂`.
This identification does not apply to a general regional `ColocPrior`.

Source: A. Hukku et al., "Probabilistic colocalization of genetic variants from complex and
molecular traits: promise and limitations", American Journal of Human Genetics 108 (2021),
25–35, Equations 1–5 and "Specification of enrichment prior",
https://doi.org/10.1016/j.ajhg.2020.11.012. The coloc conversion is rederived from Equation 4.
The source's evidence-dependent sensitivity observations over enrichment values `[0, 5]`
and recommendation to estimate parameters by multiple imputation are empirical context. -/
public theorem_wanted enrichment_parameterization (P : ColocPrior Unit) (α₀ α₁ : ℝ) :
    let p₀₀ := snpMass P false false
    let p_d := molecularMass P true
    let p_γ := complexMass P true
    (HasEnrichment P α₀ α₁ ↔
      (∀ γ d : Bool, 0 < snpMass P γ d) ∧
      α₀ = Real.log (P.p2 / p₀₀) ∧
      α₁ = Real.log (P.p12 * p₀₀ / (P.p1 * P.p2))) ∧
    (HasEnrichment P α₀ α₁ →
      (∀ d : Bool, logOdds (conditionalComplex P d) =
        α₀ + α₁ * (if d then 1 else 0)) ∧
      P.p12 = conditionalComplex P true * p_d ∧
      p_d = P.p1 + P.p12 ∧
      p₀₀ = 1 - P.p1 - P.p2 - P.p12 ∧
      p_γ = (1 - p_d) * Real.sigmoid α₀ + p_d * Real.sigmoid (α₀ + α₁) ∧
      α₁ = logOdds (snpMass P true true / complexMass P true) -
        logOdds (snpMass P false true / complexMass P false) ∧
      (α₁ = 0 ↔ ∀ γ d : Bool, snpMass P γ d = complexMass P γ * molecularMass P d) ∧
      (α₁ = 0 ↔ P.p12 = p_γ * p_d))

end WantedExt.Biology.EnlocEnrichmentWanted
