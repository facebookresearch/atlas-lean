/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence

/-!
# Totally mixed Nash equilibrium

For finitely many players with finite nonempty action sets and real costs, a totally mixed Nash
profile is a mixed Nash equilibrium that gives every pure action of every player positive weight.
We use the existing simplex profiles and negate costs to use the payoff-maximizing Nash predicate.

## References

* Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
  28(3) (2003), 424–432, §2, the positivity condition accompanying equation (1).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity

/-- **Totally mixed Nash equilibrium.** In a finite game with finite nonempty pure action sets
and real costs `c`, a profile `σ` of independent standard-simplex strategies is totally mixed
Nash if it is a mixed Nash equilibrium for the payoffs `-c` (no unilateral mixed deviation lowers
expected cost) and every player's weight on every pure action is strictly positive. A player
with only one action may give it weight `1`. See Datta (2003), §2, the positivity condition
accompanying equation (1). -/
def IsTotallyMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (c : ι → (∀ j, A j) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (A i)) : Prop :=
  IsMixedNash (fun i s => -c i s) σ ∧ ∀ i (a : A i), 0 < (σ i).weights a

/-- **Cost criterion for a totally mixed Nash equilibrium.** In a finite game with finite
nonempty pure action sets and real costs `c`, a profile `σ` of independent mixed strategies is
totally mixed Nash exactly when no unilateral mixed deviation lowers a player's expected cost
and every pure action of every player has positive weight. -/
theorem isTotallyMixedNash_iff_forall_cost_le_and_weights_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c : ι → (∀ j, A j) → ℝ) (σ : ∀ i, StdSimplex ℝ (A i)) :
    IsTotallyMixedNash c σ ↔
      (∀ i (τ : StdSimplex ℝ (A i)),
        expectedPayoff c σ i ≤ expectedPayoff c (Function.update σ i τ) i) ∧
      ∀ i (a : A i), 0 < (σ i).weights a := by
  simp only [IsTotallyMixedNash, IsMixedNash, expectedPayoff_neg, neg_le_neg_iff]

end MathlibExt.GameTheory.MixedNashExistence
