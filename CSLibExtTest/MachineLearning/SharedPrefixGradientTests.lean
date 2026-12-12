/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SharedPrefixGradient
public import CSLibExt.MachineLearning.PPOClippedSurrogate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for shared-prefix gradients under group weights

- With equal clipping parameters, the term of the group surrogate is the PPO clipped term.
- Two responses over a one-token vocabulary, of lengths $1$ and $2$ and with rewards $1$ and $0$,
  scored by the positive function $e^{\theta_1}$ of $\theta \in \mathbb R^1$ in place of a
  probability, at $\theta = 0$ with constants $k_{i,t} = 1$ and clipping parameters $1/5$: every
  ratio is $1$, so the hypotheses of `sharedPrefix_gradient` hold. With the length weights
  $\alpha_{i,t} = 1/|o_i|$ the weighted sum on the shared first token is
  $1 \cdot \frac12 + \frac12 \cdot (-\frac12) = \frac14$, and with equal weights the contribution of
  the shared first token is $0$.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.SharedPrefixGradientTests

open Cslib.MachineLearning.SharedPrefixGradient
open MathlibExt.Probability.FiniteProbability (sampleMean)
open scoped Gradient

/-- With equal clipping parameters, the term is the PPO clipped term. -/
example (ε s adv : ℝ) : clipTerm ε ε s adv = Cslib.MachineLearning.PPO.clipTerm ε s adv := rfl

/-- The score $e^{\theta_1}$ of every token, for $\theta \in \mathbb R^1$. -/
noncomputable def expScore (θ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) (_ : List Unit) (_ : Unit) :
    ℝ :=
  Real.exp (EuclideanSpace.proj (0 : Fin 1) θ)

/-- The lengths $1$ and $2$ of the two responses. -/
def lengths : Fin 2 → ℕ := ![1, 2]

/-- The rewards $1$ and $0$ of the two responses. -/
def rewards : Fin 2 → ℝ := ![1, 0]

/-- The group mean of the rewards is $\frac12$. -/
theorem sampleMean_rewards : sampleMean rewards = 1 / 2 := by
  rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]
  simp [rewards, Fin.sum_univ_two]

/-- Every score is positive and differentiable, and every ratio is $1$ at $\theta = 0$. -/
theorem tokenProb_expScore (o : ℕ → Unit) (t : ℕ) :
    0 < tokenProb expScore () o t 0 ∧ DifferentiableAt ℝ (tokenProb expScore () o t) 0 ∧
      tokenProb expScore () o t 0 = 1 := by
  refine ⟨Real.exp_pos _, ?_, by simp [tokenProb, expScore]⟩
  exact (EuclideanSpace.proj (0 : Fin 1)).differentiableAt.exp

/-- The hypotheses hold for the two responses, with the constants $k_{i,t} = 1$ and the clipping
parameters $1/5$, at $\theta = 0$. -/
theorem hypotheses :
    (∀ i, ∀ t < lengths i, 0 < tokenProb expScore () (fun _ => ()) t 0 ∧
      DifferentiableAt ℝ (tokenProb expScore () (fun _ => ()) t) 0) ∧
    ∀ i, ∀ t < lengths i,
      (0 < rewards i - sampleMean rewards →
          (fun _ _ => (1 : ℝ)) i t * tokenProb expScore () (fun _ => ()) t 0 < 1 + 1 / 5) ∧
        (rewards i - sampleMean rewards < 0 →
          1 - 1 / 5 < (fun _ _ => (1 : ℝ)) i t * tokenProb expScore () (fun _ => ()) t 0) := by
  refine ⟨fun i t _ => ⟨(tokenProb_expScore _ t).1, (tokenProb_expScore _ t).2.1⟩,
    fun i t _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;>
  · rw [(tokenProb_expScore _ t).2.2]
    norm_num

/-- With the length weights $\alpha_{i,t} = 1/|o_i|$, the weighted sum on the shared first token
is $\frac14$, and the shared first token contributes $\frac14$ times its score function. -/
example :
    ∑ i, (1 / (lengths i : ℝ)) * (1 * tokenProb expScore () (fun _ => ()) 0 0) *
        (rewards i - sampleMean rewards) = 1 / 4 ∧
      ∑ i, (rewards i - sampleMean rewards) • ∑ t ∈ Finset.range 1,
          ((1 / (lengths i : ℝ)) * (1 * tokenProb expScore () (fun _ => ()) t 0)) •
            ∇ (fun θ' => Real.log (tokenProb expScore () (fun _ => ()) t θ')) 0 =
        (1 / 4 : ℝ) • ∇ (fun θ' => Real.log (tokenProb expScore () (fun _ => ()) 0 θ')) 0 := by
  have hw : ∑ i, (1 / (lengths i : ℝ)) * (1 * tokenProb expScore () (fun _ => ()) 0 0) *
      (rewards i - sampleMean rewards) = 1 / 4 := by
    rw [sampleMean_rewards]
    simp only [(tokenProb_expScore _ 0).2.2, Fin.sum_univ_two, lengths, rewards]
    norm_num
  have h := (sharedPrefix_gradient expScore () (fun _ => fun _ => ()) lengths rewards
    (fun i _ => 1 / (lengths i : ℝ)) (fun _ _ => 1) (1 / 5) (1 / 5) 0 hypotheses.1
    hypotheses.2).2.2.2.1 Finset.univ (fun _ => ()) 1 fun i _ => ⟨by
      fin_cases i <;> simp [lengths], fun _ _ => rfl⟩
  refine ⟨hw, ?_⟩
  rw [h, Finset.sum_range_one, hw]

/-- With equal weights $\alpha_{i,t} = 1$, the shared first token contributes nothing. -/
example :
    ∑ i, (rewards i - sampleMean rewards) • ∑ t ∈ Finset.range 1,
        ((fun (_ : Fin 2) (_ : ℕ) => (1 : ℝ)) i t *
          (1 * tokenProb expScore () (fun _ => ()) t 0)) •
          ∇ (fun θ' => Real.log (tokenProb expScore () (fun _ => ()) t θ')) 0 = 0 :=
  (sharedPrefix_gradient expScore () (fun _ => fun _ => ()) lengths rewards (fun _ _ => 1)
    (fun _ _ => 1) (1 / 5) (1 / 5) 0 hypotheses.1 hypotheses.2).2.2.2.2.1 (fun _ => ()) 1
    (fun i => ⟨by fin_cases i <;> simp [lengths], fun _ _ => rfl⟩) fun _ _ _ _ => rfl

end CSLibExtTest.MachineLearning.SharedPrefixGradientTests
