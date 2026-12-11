/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import CSLibExt.Algorithms.Lean.MDP.RewardTransitionKernel
public import MathlibExt.Probability.MarkovChainPathMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

noncomputable def policyReturn {X A : Type*} (γ : ℝ) (ω : ℕ → X × A × ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * (ω (t + 1)).2.2

open Classical in
theorem policyReturn_eq {X A : Type*} (γ : ℝ) (ω : ℕ → X × A × ℝ) :
    policyReturn γ ω =
      if Summable (fun t : ℕ => |γ ^ t * (ω (t + 1)).2.2|)
      then ∑' t : ℕ, γ ^ t * (ω (t + 1)).2.2 else 0 := by
  unfold policyReturn
  split_ifs with h
  · rfl
  · exact tsum_eq_zero_of_not_summable (fun hs => h hs.abs)

theorem measurable_policyReturn {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (γ : ℝ) : Measurable (policyReturn (X := X) (A := A) γ) := by
  exact Measurable.tsum fun t =>
    measurable_const.mul ((measurable_pi_apply (t + 1)).snd.snd)

theorem policyReturnPathLaw_probability {X A : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    (κ : Kernel (X × A × ℝ) (X × A × ℝ)) (hκ : IsMarkovKernel κ) (x : X) (a : A) :
    IsProbabilityMeasure
      (@MathlibExt.Probability.MarkovChainPath.MarkovChainPathMeasure
        (X × A × ℝ) _ (Measure.dirac (x, a, (0 : ℝ))) κ hκ) := by
  let : IsMarkovKernel κ := hκ
  infer_instance

noncomputable def policyReturnPathLaw {X A : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    (κ : Kernel (X × A × ℝ) (X × A × ℝ)) (hκ : IsMarkovKernel κ) (x : X) (a : A) :
    ProbabilityMeasure (ℕ → X × A × ℝ) :=
  ⟨@MathlibExt.Probability.MarkovChainPath.MarkovChainPathMeasure
    (X × A × ℝ) _ (Measure.dirac (x, a, (0 : ℝ))) κ hκ,
    policyReturnPathLaw_probability κ hκ x a⟩

/-- **Return distribution of a policy.** For finite nonempty state and action spaces with
all subsets measurable, a reward–transition kernel `p` with `p.rewardMoment 1 < ∞`, a discount
`0 ≤ γ < 1`, and a stochastic policy `π`, the return distribution is the family
`η : ReturnDistribution X A` with
`η x a = (policyReturnPathLaw κ hκ x a).map (policyReturn γ)`, where the Markov kernel on
`X × A × ℝ` satisfies
`κ (x, a, s) ({x'} ×ˢ ({a'} ×ˢ B)) = p.rewardMeasure x a x' B * ENNReal.ofReal (π.prob x' a')`
for every Borel set `B`. The type records this kernel as a witness to the defining conditions.

The path law starts at `(x, a, 0)` with a Dirac initial law. Coordinate `ω t` is
`(X_t, A_t, R_{t-1})`, so the return is `∑' t, γ ^ t * (ω (t + 1)).2.2` when the series is
absolutely summable, and zero elsewhere (`policyReturn_eq`). Its measurability is
`measurable_policyReturn`. Every starting pair is included, without conditioning on an
initial-state event or restricting to pairs visited by `π`.

Sources: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh,
*An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018,
[arXiv:1802.08163v1](https://arxiv.org/abs/1802.08163v1), §§2.1–2.2, equations (1)–(2);
M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, [arXiv:1707.06887v1](https://arxiv.org/abs/1707.06887v1), §2.1,
equation (1). -/
def_wanted returnDistributionOfPolicy
    (X A : Type*) [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]
    [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass X] [MeasurableSingletonClass A]
    (p : RewardTransitionKernel X A) (_hp : p.rewardMoment 1 < ∞)
    (γ : ℝ) (_hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) (π : Simplex.StochasticPolicy X A) :
    {η : ReturnDistribution X A //
      ∃ (κ : Kernel (X × A × ℝ) (X × A × ℝ)) (hκ : IsMarkovKernel κ),
        (∀ (x : X) (a : A) (s : ℝ) (x' : X) (a' : A) (B : Set ℝ), MeasurableSet B →
          κ (x, a, s) ({x'} ×ˢ ({a'} ×ˢ B)) =
            p.rewardMeasure x a x' B * ENNReal.ofReal (π.prob x' a')) ∧
        ∀ (x : X) (a : A),
          η x a = (policyReturnPathLaw κ hκ x a).map (policyReturn γ)}

end Cslib.Algorithms.Lean.MarkovDecision
