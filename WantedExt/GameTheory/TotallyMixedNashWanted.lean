/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MixedNashExistence

@[expose] public section

namespace MathlibExt.GameTheory.TotallyMixedNashWanted

open Convexity MathlibExt.GameTheory.MixedNashExistence

/-- A totally mixed Nash equilibrium of a finite game with finite nonempty action sets and
real costs `c` is a mixed Nash equilibrium with strictly positive probability for every action
of every player. Negated costs adapt the payoff-maximizing predicate `IsMixedNash` to cost
minimization. Source: Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of
Operations Research 28(3) (2003), 424–432, §2. -/
def IsTotallyMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (c : ι → (∀ j, A j) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (A i)) : Prop :=
  IsMixedNash (fun i s => -c i s) σ ∧ ∀ i (a : A i), 0 < (σ i).weights a

/-- **Totally mixed Nash equilibrium.** For finitely many players with finite nonempty pure
strategy sets and real costs, a profile of probability vectors is totally mixed Nash exactly
when no unilateral mixed deviation lowers expected cost and every pure strategy of every
player has strictly positive probability.

Source: Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
28(3) (2003), 424–432, §2, the positivity condition accompanying equation (1). -/
theorem_wanted isTotallyMixedNash_iff_forall_cost_le_and_weights_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (c : ι → (∀ j, A j) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (A i)) :
    IsTotallyMixedNash c σ ↔
      (∀ i (τ : StdSimplex ℝ (A i)),
        expectedPayoff c σ i ≤ expectedPayoff c (Function.update σ i τ) i) ∧
      ∀ i (a : A i), 0 < (σ i).weights a

end MathlibExt.GameTheory.TotallyMixedNashWanted
