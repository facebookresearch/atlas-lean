/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.Loewner.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Stopping

/-! # Two-boundary Wiener diffusion decision process -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WantedExt.Biology.TwoBoundaryWienerDiffusionWanted

/-- Free evidence at nonnegative time, with constant drift and diffusion coefficient. -/
noncomputable def freeEvidence {Ω : Type*} (v z s : ℝ) (W : ℝ → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => z + v * (t : ℝ) + s * W t ω

/-- First exit from the open interval, including time zero; `⊤` means no exit. -/
noncomputable def decisionTime {Ω : Type*} (v a z s : ℝ) (W : ℝ → Ω → ℝ) :
    Ω → ℝ≥0∞ :=
  hittingAfter (freeEvidence v z s W) (Set.Ioo 0 a)ᶜ 0

/-- Evidence stopped at the decision time, so an attained boundary is absorbing. -/
noncomputable def absorbedEvidence {Ω : Type*} (v a z s : ℝ) (W : ℝ → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  stoppedProcess (freeEvidence v z s W) (decisionTime v a z s W)

/-- Specification of the random pair `(C,T)`: `Sum.inl true` is upper, `Sum.inl false` is lower,
and `Sum.inr ()` denotes an undefined choice at infinite time. Path assertions are almost sure. -/
structure IsDecisionProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v a z s : ℝ) (W : ℝ → Ω → ℝ) (D : Ω → (Bool ⊕ Unit) × ℝ≥0∞) : Prop where
  measurable : AEMeasurable D P
  decision_time : ∀ ω, (D ω).2 = decisionTime v a z s W ω
  initial_evidence : ∀ᵐ ω ∂P, freeEvidence v z s W 0 ω = z
  infinite_choice : ∀ᵐ ω ∂P, (D ω).1 = Sum.inr () ↔ (D ω).2 = ⊤
  finite_choice : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (D ω).2 = (t : ℝ≥0∞) →
    ((D ω).1 = Sum.inl true ↔ freeEvidence v z s W t ω = a) ∧
      ((D ω).1 = Sum.inl false ↔ freeEvidence v z s W t ω = 0)
  absorbing : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (D ω).2 ≤ (t : ℝ≥0∞) →
    ((D ω).1 = Sum.inl true → absorbedEvidence v a z s W t ω = a) ∧
      ((D ω).1 = Sum.inl false → absorbedEvidence v a z s W t ω = 0)
  lower_start : z = 0 → ∀ᵐ ω ∂P, D ω = (Sum.inl false, 0)
  upper_start : z = a → ∀ᵐ ω ∂P, D ω = (Sum.inl true, 0)
  increment_law : ∀ t h : ℝ≥0,
    HasLaw (fun ω => freeEvidence v z s W (t + h) ω - freeEvidence v z s W t ω)
      (gaussianReal (v * (h : ℝ)) (s ^ 2 * (h : ℝ)).toNNReal) P

/-- The two-boundary Wiener diffusion decision process with constant real drift `v`,
separation `a > 0`, start `z ∈ [0,a]`, diffusion coefficient `s > 0`, and a standard
Brownian driver. It is the random pair of boundary choice and first exit time of
`X_t = z + v*t + s*W_t`, with evidence stopped at that time. This is also the integrated
form of `dX_t = v dt + s dW_t`, with initial value `z`. Free increments have mean `v*h`
and variance `s²*h`. Boundary starts terminate immediately. Zero drift is allowed;
a time-varying drift is outside this definition.

The probability-measure condition makes the random-pair interpretation explicit.
Measurability and path conclusions are almost sure because the Brownian prerequisite
only requires continuous paths and the initial value almost surely. Choice is undefined
when the exit time is infinite. The noise coefficient is a standard deviation per square
root of unit time: `s = 0.1` and `s = 1` are common conventions, whose parameter values
must be rescaled before comparison; neither convention restricts the positive parameter.

Sources: R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for
two-choice decision tasks", Neural Computation 20(4) (2008), 873–922, Section 2 and Figure 1,
https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/;
R. P. P. P. Grasman, E.-J. Wagenmakers and H. L. J. van der Maas, "On the mean and variance
of response times under the diffusion model with an application to parameter estimation",
Journal of Mathematical Psychology 53(2) (2009), 55–68, Equation (1) and Section 3.1;
D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage times in
Wiener diffusion models", Journal of Mathematical Psychology 53(4) (2009), 222–230,
Section 1 and footnote 1; R. Ratcliff and F. Tuerlinckx, "Estimating parameters of the
diffusion model: Approaches to dealing with contaminant reaction times and parameter
variability", Psychonomic Bulletin & Review 9(3) (2002), 438–481, "The Diffusion Model". -/
public def_wanted twoBoundaryWienerDiffusionDecisionProcess
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v a z s : ℝ) (ha : 0 < a) (hz : z ∈ Set.Icc 0 a) (hs : 0 < s)
    (W : ℝ → Ω → ℝ) (hW : StatMech.SLE.IsStandardBrownianMotion W P) :
    {D : Ω → (Bool ⊕ Unit) × ℝ≥0∞ // IsDecisionProcess P v a z s W D}

end WantedExt.Biology.TwoBoundaryWienerDiffusionWanted
