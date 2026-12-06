/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Hedge
public import MathlibExt.GameTheory.MixedNashExistence

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.HedgeGameDynamicsWanted

open Convexity
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff)

/-- Expected cost of action `a` against the other players' independent mixed strategies.
The acting player's distribution is replaced by the point mass at `a`. -/
noncomputable def expectedCost {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (c : ι → (∀ j, Fin (n j)) → ℝ) (p : ∀ j, StdSimplex ℝ (Fin (n j)))
    (i : ι) (a : Fin (n i)) : ℝ :=
  expectedPayoff c (Function.update p i (StdSimplex.single a)) i

/-- **Hedge dynamics in a finite cost-minimization game.** There are finitely many players,
each with a finite nonempty action set, represented by `Fin (n i)` with `n i > 0`.
Costs lie in `[-M, M]`, and each player has a positive learning rate. The requested run
assigns weights and a mixed strategy to every player in every round, starting at round zero.
Every action starts with weight one. Weights and their sums stay strictly positive, and each
mixed strategy is obtained by dividing the weights by their sum. Each successor uses one
round of `Cslib.MachineLearning.Hedge.weights`: action `a` is multiplied by
`exp (-η i * expectedCost c p i a)`. All players use the same round's old profile, so their
expected-cost sequences are adaptive through the joint profile and deterministic.

Sources: Tim Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture #17: No-Regret Dynamics,
Stanford University, Fall 2013, §3, p. 7; Sanjeev Arora, Elad Hazan and Satyen Kale,
*The Multiplicative Weights Update Method: a Meta-Algorithm and Applications*,
Theory of Computing 8 (2012), §2.1, equation (2.6).
Finiteness and nonempty action sets are the finite-game conditions in Roughgarden's setup. -/
def_wanted gameDynamics {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (M : ℝ) (hM : 0 ≤ M)
    (c : ι → (∀ j, Fin (n j)) → Set.Icc (-M) M) (η : ι → Set.Ioi (0 : ℝ)) :
    {r : ℕ → ∀ i, (Fin (n i) → ℝ) × StdSimplex ℝ (Fin (n i)) //
      (∀ i a, (r 0 i).1 a = 1) ∧
      (∀ t i a, 0 < (r t i).1 a) ∧
      (∀ t i, 0 < ∑ a, (r t i).1 a) ∧
      (∀ t i a, (r t i).2.weights a = (r t i).1 a / ∑ b, (r t i).1 b) ∧
      (∀ t i, (r (t + 1) i).1 =
        Cslib.MachineLearning.Hedge.weights (η i).val
          [expectedCost (fun j s => (c j s).val) (fun j => (r t j).2) i] (r t i).1)}

end Cslib.MachineLearning.HedgeGameDynamicsWanted
