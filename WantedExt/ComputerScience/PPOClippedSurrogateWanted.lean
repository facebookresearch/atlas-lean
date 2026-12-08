/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PPOClippedSurrogate
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

namespace Cslib.MachineLearning.PPO

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- **PPO clipped surrogate objective, with its clipping refinements.** For a nonempty finite
batch sampled from the old policy, almost surely all sampled old-policy masses or densities are
positive. On this event the ratios equal one at the old parameter, the conservative and clipped
objectives are the empirical averages below, and each clipped term has the stated sign-dependent
piecewise form. At a parameter strictly beyond the matching clipping threshold, continuity of
the ratio on the open parameter domain implies local constancy and zero gradient.

The real-valued policy is nonnegative, measurable in actions, and normalized against a reference
measure `ν`. Taking a finite nonempty action type with its discrete measurable structure and
`ν = Measure.count` gives probability masses. Taking `A = EuclideanSpace ℝ (Fin m)`, `1 ≤ m`,
and `ν = volume` gives finite-valued Lebesgue probability densities. States form any measurable
space, and `Â` consists of arbitrary real advantage estimates. The old policy is jointly
measurable in state and action. The composition-product law expresses conditional sampling from
the old policy without requiring independence between timesteps. The policy is defined on the
ambient parameter space, and its probability-law hypotheses are restricted to the open domain `U`.

Sources: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov,
*Proximal Policy Optimization Algorithms*, arXiv:1707.06347v2, Section 3, equations (6) and (7),
and Section 5; Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, UAI 2019,
PMLR 115, Section 4, equations (4), (7a) and (7b), and Theorem 2; Y. Mroueh et al.,
*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*,
ICLR 2026, Section 2.
PPO optimizes this objective by several epochs of minibatch stochastic gradient ascent.
The gradient conclusion uses strict ratio inequalities, since threshold equality can be a kink. -/
public theorem_wanted clippedSurrogate_spec
    {S A T Ω : Type*} [Fintype T] [Nonempty T]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A)
    (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (πfun : EuclideanSpace ℝ (Fin d) → S → A → ℝ)
    (θold : EuclideanSpace ℝ (Fin d)) (hθold : θold ∈ U)
    (hπnonneg : ∀ θ ∈ U, ∀ x b, 0 ≤ πfun θ x b)
    (hπmeas : ∀ θ ∈ U, ∀ x, Measurable (πfun θ x))
    (hπnorm : ∀ θ ∈ U, ∀ x, ∫⁻ b, ENNReal.ofReal (πfun θ x b) ∂ν = 1)
    (hπold : Measurable (fun p : S × A => πfun θold p.1 p.2))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : T → Measure S) [∀ t, IsProbabilityMeasure (μ t)]
    (κ : Kernel S A) [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = ν.withDensity
      (fun b => ENNReal.ofReal (πfun θold x b)))
    (s : T → Ω → S) (a : T → Ω → A)
    (hs : ∀ t, Measurable (s t)) (ha : ∀ t, Measurable (a t))
    (hlaw : ∀ t, P.map (fun ω => (s t ω, a t ω)) = μ t ⊗ₘ κ)
    (Â : T → Ω → ℝ) :
    ∀ᵐ ω ∂P,
      let states := fun t => s t ω
      let actions := fun t => a t ω
      let adv := fun t => Â t ω
      let r := ratio πfun θold states actions
      let term := fun t θ => clipTerm ε (r t θ) (adv t)
      (∀ t, 0 < πfun θold (states t) (actions t)) ∧
      (∀ t θ, r t θ = πfun θ (states t) (actions t) /
        πfun θold (states t) (actions t)) ∧
      (∀ t, r t θold = 1) ∧
      (∀ θ ∈ U, conservativeSurrogate πfun θold states actions adv θ =
        (∑ t, r t θ * adv t) / Fintype.card T) ∧
      (∀ θ ∈ U, clippedSurrogate πfun θold states actions adv ε θ =
        (∑ t, min (r t θ * adv t)
          (min (max (r t θ) (1 - ε)) (1 + ε) * adv t)) / Fintype.card T) ∧
      (∀ t θ, term t θ =
        if r t θ ≤ 1 - ε ∧ adv t < 0 then (1 - ε) * adv t
        else if 1 + ε ≤ r t θ ∧ 0 < adv t then (1 + ε) * adv t
        else r t θ * adv t) ∧
      (∀ t θ₀, θ₀ ∈ U → ContinuousWithinAt (r t) U θ₀ →
        (r t θ₀ < 1 - ε ∧ adv t < 0 ∨ 1 + ε < r t θ₀ ∧ 0 < adv t) →
        (∀ᶠ θ in 𝓝 θ₀, θ ∈ U ∧ term t θ = term t θ₀) ∧
          HasGradientAt (term t) 0 θ₀)

end Cslib.MachineLearning.PPO
