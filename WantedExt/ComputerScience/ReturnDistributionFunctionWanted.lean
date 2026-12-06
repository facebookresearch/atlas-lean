/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.ReinforcementLearning

/-- A family of Borel probability laws indexed by finite state–action pairs. -/
def ReturnDistributionFunction (X A : Type*) [Finite X] [Finite A] :=
  (X × A) → ProbabilityMeasure ℝ

/-- The finite absolute moment condition, used for real exponents `q ≥ 1`. -/
def HasFiniteMoment (q : ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  MemLp (fun t : ℝ ↦ t) (ENNReal.ofReal q) (ν : Measure ℝ)

/-- Return-distribution families whose components have finite absolute `q`th moments. -/
def MomentReturnDistributionFunction (X A : Type*) [Finite X] [Finite A] (q : ℝ) :=
  {η : ReturnDistributionFunction X A // ∀ xa, HasFiniteMoment q (η xa)}

/-- The componentwise mean of a return-distribution family with finite first moments. -/
noncomputable def returnDistributionMean {X A : Type*} [Finite X] [Finite A]
    (η : MomentReturnDistributionFunction X A 1) (xa : X × A) : ℝ :=
  ∫ t : ℝ, t ∂(η.val xa : Measure ℝ)

/-- **Return-distribution functions.** For finite states `X` and actions `A`, a family
`η : ReturnDistributionFunction X A` assigns a Borel probability law on `ℝ` to each
state–action pair. For every finite real `q ≥ 1`, `HasFiniteMoment q` is precisely
finiteness of the absolute `q`th moment, and the family refinement imposes it componentwise.
For first-moment families, the identity is integrable and `returnDistributionMean` is its
componentwise integral. Each component CDF is its mass on the closed lower interval `(-∞, t]`.
Equality of families means equality of their component laws.

Sources: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh,
*An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018,
arXiv:1802.08163v1, Section 2.2, equation (2); M. G. Bellemare, W. Dabney and R. Munos,
*A Distributional Perspective on Reinforcement Learning*, ICML 2017,
arXiv:1707.06887v1, Sections 3–3.2. -/
theorem_wanted returnDistributionFunction (X A : Type*) [Finite X] [Finite A]
    (q : ℝ) (hq : 1 ≤ q) :
    (∀ ν : ProbabilityMeasure ℝ, HasFiniteMoment q ν ↔
      ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ q) ∂(ν : Measure ℝ) < ∞) ∧
    (∀ η : ReturnDistributionFunction X A,
      (∀ xa, HasFiniteMoment q (η xa)) ↔
        ∀ xa, ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ q) ∂(η xa : Measure ℝ) < ∞) ∧
    (∀ (η : MomentReturnDistributionFunction X A 1) (xa : X × A),
      Integrable (fun t : ℝ ↦ t) (η.val xa : Measure ℝ) ∧
        returnDistributionMean η xa = ∫ t : ℝ, t ∂(η.val xa : Measure ℝ)) ∧
    (∀ (η : ReturnDistributionFunction X A) (xa : X × A) (t : ℝ),
      ENNReal.ofReal (cdf (η xa : Measure ℝ) t) = (η xa : Measure ℝ) (Set.Iic t)) ∧
    (∀ η ζ : ReturnDistributionFunction X A,
      η = ζ ↔ ∀ xa, (η xa : Measure ℝ) = (ζ xa : Measure ℝ))

end Cslib.ReinforcementLearning

end
