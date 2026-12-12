/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.RandomReshuffling
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace RandomReshuffling

open scoped ENNReal

-- An index below an epoch boundary `t ≤ T` is an epoch index below `T`.
theorem orderPrefix_lt (T : ℕ) (t : Fin (T + 1)) (j : Fin t.val) : j.val < T :=
  Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp t.isLt)

/-- **Order prefix.** For an order history `ω` of `T` epochs and an epoch boundary `t ≤ T`, the
orders `ω 0, …, ω (t - 1)` of the epochs before `t`; for `t = 0` it is the empty history. -/
def orderPrefix (n T : ℕ) (ω : Fin T → Equiv.Perm (Fin n)) (t : Fin (T + 1)) :
    Fin t.val → Equiv.Perm (Fin n) :=
  fun j => ω ⟨j.val, orderPrefix_lt T t j⟩

/-- **Conditional law of the next reshuffling order.** Let `n ≥ 1`, let `f k : ℝ^d → ℝ` be
differentiable for each label `k : Fin n` (label `k + 1` in one-based notation), and fix a step
size `γ > 0`, an initial point `x₀` and a number `T` of epochs. In the random reshuffling run
`Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T`, take the law of its order history
(the first component of its joint law). For every epoch `t < T` and every history of the
orders before `t` with positive probability, each order `σ` of the `n` labels is the order of
epoch `t` with conditional probability `1 / n!`, the joint mass of the history and `σ` divided
by the mass of the history.

Source: K. Mishchenko, A. Khaled and P. Richtárik, *Random Reshuffling: Simple Analysis with
Vast Improvements*, Advances in Neural Information Processing Systems 33 (2020), equation (1)
and §1.1, p. 2, Algorithm 1. Mishchenko, Khaled and Richtárik assume after (1) that each
component is "differentiable and smooth"; the fresh draw of each epoch's order in §1.1,
Algorithm 1, does not use smoothness. -/
theorem_wanted epoch_iteration (n d T : ℕ) [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ) :
    let orders : PMF (Fin T → Equiv.Perm (Fin n)) :=
      PMF.map Prod.fst (Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T).val.law
    ∀ t : Fin T,
      let past := fun ω : Fin T → Equiv.Perm (Fin n) => orderPrefix n T ω t.castSucc
      ∀ history : Fin t.val → Equiv.Perm (Fin n), 0 < PMF.map past orders history →
        ∀ σ : Equiv.Perm (Fin n),
          PMF.map (fun ω => (past ω, ω t)) orders (history, σ) / PMF.map past orders history =
            (Nat.factorial n : ℝ≥0∞)⁻¹

end RandomReshuffling
