/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

/-!
# Chance accuracy of linear discriminant analysis under nested subclasses

Two classes with `K` nested subclasses each, projected onto the discriminant axis.
Subclass means are Gaussian around the class means; trials within a subclass add
further Gaussian noise. In the limit of many trials per subclass, the empirical class
means are the averages of the subclass means, and with no class effect the expected
correct classification rate of the midpoint-threshold rule with balanced class priors
and ties counted as one half is a closed function of `K` and the intraclass
correlation `ρ`, equal to `1 / 2` at `ρ = 0`.
-/

@[expose] public section

namespace WantedExt.Biology.NestedSubclassAccuracyWanted

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators

/-- Within-subclass variance `σW ^ 2` of the projected trials around their subclass mean. -/
def withinVar (σW : ℝ) : NNReal := ⟨σW ^ 2, sq_nonneg _⟩

/-- Subclass-mean variance `σS ^ 2` around the class mean. -/
def subclassVar (σS : ℝ) : NNReal := ⟨σS ^ 2, sq_nonneg _⟩

/-- Total variance `σ ^ 2 = σW ^ 2 + σS ^ 2` of a trial around its class mean. -/
def totalVar (σW σS : ℝ) : ℝ := σW ^ 2 + σS ^ 2

/-- Intraclass correlation `ρ = σS ^ 2 / σ ^ 2`, where `σ ^ 2 = σW ^ 2 + σS ^ 2`, with value `0`
when `σS = 0`. -/
noncomputable def icc (σW σS : ℝ) : ℝ := σS ^ 2 / totalVar σW σS

/-- Empirical class mean: the average of the `K` subclass means, i.e. the limit of the
class-mean estimate as the number of trials per subclass tends to infinity (the
`σW ^ 2 / N` error of the empirical means is neglected). -/
noncomputable def empiricalMean {K : ℕ} {Ω : Type*} (X : Fin K → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ i, X i ω) / (K : ℝ)

/-- Test trial drawn from subclass `i₀`: its subclass mean plus fresh within-subclass
noise. The test trial shares its subclass mean with the training data. -/
noncomputable def testTrial {K : ℕ} {Ω : Type*} (X : Fin K → Ω → ℝ) (W : Ω → ℝ)
    (i₀ : Fin K) : Ω → ℝ :=
  fun ω => X i₀ ω + W ω

/-- Midpoint threshold `θ = (μBar + νBar) / 2` of the two empirical class means. -/
noncomputable def midThreshold {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) : Ω → ℝ :=
  fun ω => (empiricalMean X ω + empiricalMean Y ω) / 2

/-- Correct-classification event for a test trial from class `x`: the test trial lies
strictly on its own empirical mean's side of the midpoint threshold. -/
def correctSetX {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) :
    Set Ω :=
  {ω | 0 < (testTrial X W i₀ ω - midThreshold X Y ω)
    * (empiricalMean X ω - empiricalMean Y ω)}

/-- Tie event for a test trial from class `x`: the test trial is at the threshold or the
empirical means coincide. -/
def tieSetX {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) :
    Set Ω :=
  {ω | (testTrial X W i₀ ω - midThreshold X Y ω)
    * (empiricalMean X ω - empiricalMean Y ω) = 0}

/-- Correct-classification event for a test trial from class `y`: the test trial lies
strictly on its own empirical mean's side of the midpoint threshold. -/
def correctSetY {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (j₀ : Fin K) :
    Set Ω :=
  {ω | 0 < (testTrial Y W j₀ ω - midThreshold X Y ω)
    * (empiricalMean Y ω - empiricalMean X ω)}

/-- Tie event for a test trial from class `y`: the test trial is at the threshold or the
empirical means coincide. -/
def tieSetY {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (j₀ : Fin K) :
    Set Ω :=
  {ω | (testTrial Y W j₀ ω - midThreshold X Y ω)
    * (empiricalMean Y ω - empiricalMean X ω) = 0}

/-- Expected accuracy for test trials from class `x`: the probability of `correctSetX`
plus one half the probability of `tieSetX`. -/
noncomputable def classAccuracyX {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) : ℝ :=
  (P (correctSetX X Y W i₀)).toReal + (P (tieSetX X Y W i₀)).toReal / 2

/-- Expected accuracy for test trials from class `y`: the probability of `correctSetY`
plus one half the probability of `tieSetY`. -/
noncomputable def classAccuracyY {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (j₀ : Fin K) : ℝ :=
  (P (correctSetY X Y W j₀)).toReal + (P (tieSetY X Y W j₀)).toReal / 2

/-- Expected correct classification rate (CCR) with balanced class priors: the average of
the two per-class accuracies, counting ties as one half. -/
noncomputable def chanceAccuracy {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K) : ℝ :=
  (classAccuracyX P X Y Wx i₀ + classAccuracyY P X Y Wy j₀) / 2

/-- Closed-form chance accuracy as a function of the number `K` of subclasses per class
and the intraclass correlation `ρ`: `1 / 2` at `ρ = 0` and
`1 - (1 / π) * arctan √(2 * (K / ρ - 1))` otherwise. -/
noncomputable def closedForm (K : ℕ) (ρ : ℝ) : ℝ :=
  if ρ = 0 then 1 / 2 else 1 - (1 / π) * arctan √(2 * ((K : ℝ) / ρ - 1))

/-- The combined noise family: the `K` subclass means of class `x`, the `K` subclass
means of class `y`, and the within-subclass noises of the two test trials. -/
abbrev noiseFamily {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) :
    Fin K ⊕ (Fin K ⊕ (Fin 1 ⊕ Fin 1)) → Ω → ℝ :=
  Sum.elim X (Sum.elim Y (Sum.elim (fun _ => Wx) (fun _ => Wy)))

/-- **Chance accuracy of LDA under nested subclasses** (Jamalabadi et al. 2018,
Corollary 1, Eq. 1; Appendix A, Theorem 1). With `K ≥ 1` subclasses per class, no class
effect (both class means equal `μ`), and the empirical class means taken as the
averages of the subclass means (limit of many trials per subclass), with independent
Gaussian subclass means `N(μ, σS ^ 2)` and test-trial noises `N(0, σW ^ 2)`, independent of
them, the expected
correct classification rate of the midpoint-threshold rule with balanced class priors
and ties counted as one half is `closedForm K ρ`, i.e. `1 / 2` at `ρ = 0` and
`1 - (1 / π) * arctan √(2 * (K / ρ - 1))` for positive `ρ`, depending only on `K` and
the intraclass correlation `ρ`. The hypotheses `0 ≤ σS` and `0 < σW ^ 2 + σS ^ 2`
include the zero-ICC case with positive total variance. Moreover `closedForm K` is
strictly increasing in `ρ` on `[0, 1]`, equals `1 / 2` only at `ρ = 0`, strictly
decreases in positive integer `K` for each positive `ρ`, and tends to `1 / 2` as
`K → ∞`. The formula is not exact for finite trials per subclass.

Source: H. Jamalabadi, S. Alizadeh, M. Schönauer, C. Leibold and S. Gais,
"Multivariate classification of neuroimaging data with nested subclasses: Biased
accuracy and implications for hypothesis testing", PLoS Computational Biology (2018),
https://doi.org/10.1371/journal.pcbi.1006486. -/
public theorem_wanted chanceAccuracy_nestedSubclasses
    (K : ℕ) (hK : 1 ≤ K) (μ σW σS : ℝ) (hS : 0 ≤ σS)
    (hTot : 0 < totalVar σW σS)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K)
    (hXmeas : ∀ i, Measurable (X i)) (hYmeas : ∀ i, Measurable (Y i))
    (hWxmeas : Measurable Wx) (hWymeas : Measurable Wy)
    (hXlaw : ∀ i, HasLaw (X i) (gaussianReal μ (subclassVar σS)) P)
    (hYlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (subclassVar σS)) P)
    (hWxlaw : HasLaw Wx (gaussianReal 0 (withinVar σW)) P)
    (hWylaw : HasLaw Wy (gaussianReal 0 (withinVar σW)) P)
    (hindep : iIndepFun (noiseFamily X Y Wx Wy) P) :
    chanceAccuracy P X Y Wx Wy i₀ j₀ = closedForm K (icc σW σS)
    ∧ StrictMonoOn (closedForm K) (Set.Icc (0 : ℝ) 1)
    ∧ (∀ ρ ∈ Set.Icc (0 : ℝ) 1, closedForm K ρ = 1 / 2 ↔ ρ = 0)
    ∧ (∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ K₁ K₂ : ℕ, 1 ≤ K₁ → K₁ < K₂ →
        closedForm K₂ ρ < closedForm K₁ ρ)
    ∧ (∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun K' : ℕ => closedForm K' ρ) atTop (𝓝 (1 / 2 : ℝ)))

end WantedExt.Biology.NestedSubclassAccuracyWanted
