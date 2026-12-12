/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.GameTheory.DominantStrategy
public import MathlibExt.GameTheory.StrategicGame

/-!
# Strict, weak and ε-strict dominance by mixed strategies

In a strategic game with finitely many players, nonempty finite strategy sets, and real payoffs,
use the negative payoff as cost. A supplied probability distribution over player `i`'s pure
strategies is compared with a pure strategy of `i` against each admissible pure opponent profile.
Strict domination means lower expected cost everywhere. Weak domination means no higher cost
anywhere and lower cost somewhere. The margin version requires expected cost plus a given real
`ε` to be at most the pure cost everywhere; a positive `ε` gives a strict improvement.

A restriction `R` constrains only opponents' pure strategies. Neither the pure strategy being
compared nor the support of the mixture is restricted to `R i`. Taking each `R j` to be
`Set.univ` gives unrestricted play. A point mass is the special case of a pure deviating strategy.

## References

* Eva Tardos and Vijay V. Vazirani, *Basic Solution Concepts and Computational Issues*, in
  *Algorithmic Game Theory*, edited by Noam Nisan, Tim Roughgarden, Eva Tardos and
  Vijay V. Vazirani, Cambridge University Press, 2007, Sections 1.3.1 and 1.3.4,
  pp. 10–11 and 13.
  These sections provide background on dominance and mixed strategies. The opponent restrictions
  and uniform margin are conventions of this formulation.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity
open scoped BigOperators

namespace StrategicGame

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- **Strict domination by a mixed strategy.** In a finite strategic game `G` with real payoffs,
`a` is strictly dominated by `q` if at every profile `σ` with `σ j ∈ R j` for all `j ≠ i`,
the expected cost `∑ b, q.weights b * (-G.payoff i (Function.update σ i b))` is less than
`-G.payoff i (Function.update σ i a)`. By default the sets `R j` are unrestricted. `R i` is
ignored, so `a` and the support of `q` need not lie in it. If no opponent profile is admissible,
the condition holds vacuously. See Tardos and Vazirani (2007), §§1.3.1 and 1.3.4, for the
background on dominance and mixed strategies. -/
def IsStrictlyDominatedByMixed (G : StrategicGame ι S) (i : ι) (a : S i)
    (q : StdSimplex ℝ (S i)) (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) : Prop :=
  ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) < -G.payoff i (Function.update σ i a)

/-- **Weak domination by a mixed strategy.** In a finite strategic game `G` with real payoffs,
`a` is weakly dominated by `q` if the expected cost of `q`, computed by weighting the negative
payoffs by `q`, is at most the cost of `a` at every admissible pure opponent profile and is less
at some such profile. Admissibility means `σ j ∈ R j` for all `j ≠ i`, with no restriction by
default. `R i` is ignored, including for the support of `q`. If no opponent profile is admissible,
weak domination fails. See Tardos and Vazirani (2007), §§1.3.1 and 1.3.4, for the background. -/
def IsWeaklyDominatedByMixed (G : StrategicGame ι S) (i : ι) (a : S i)
    (q : StdSimplex ℝ (S i)) (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) : Prop :=
  (∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) ≤
      -G.payoff i (Function.update σ i a)) ∧
  (∃ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) ∧
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) <
      -G.payoff i (Function.update σ i a))

/-- **ε-strict domination by a mixed strategy.** In a finite strategic game `G` with real
payoffs, at every pure profile `σ` satisfying `σ j ∈ R j` for all `j ≠ i`, the expected cost
of `q` (the weighted negative payoff) plus `ε` is at most the cost of `a`. The restriction
is unrestricted by default, ignores `R i` even for the support of `q`, and makes the condition
vacuous when no opponent profile is admissible. The margin may be any real number: positive `ε`
forces strict improvement, and `ε = 0` imposes only the everywhere-nonstrict comparison.
The margin supplements the mixed-strategy convention of Tardos and Vazirani (2007), §1.3.4. -/
def IsEpsilonStrictlyDominatedByMixed (G : StrategicGame ι S) (i : ι) (a : S i)
    (q : StdSimplex ℝ (S i)) (ε : ℝ) (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) : Prop :=
  ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
    (∑ b, q.weights b * (-G.payoff i (Function.update σ i b))) + ε ≤
      -G.payoff i (Function.update σ i a)

end StrategicGame

namespace DominantStrategy

/-- **A strictly dominant strategy strictly dominates each alternative.** In a finite strategic
game `G` with real payoffs, if `b` is strictly dominant for `i` and `a ≠ b`, then the point mass
at `b` strictly dominates `a` in the negative-payoff cost convention against all opponent
profiles. -/
theorem IsStrictlyDominant.isStrictlyDominatedByMixed_single
    {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    {G : StrategicGame ι S} {i : ι} {a b : S i}
    (h : letI := G.strategy_nonempty; IsStrictlyDominant G.payoff i b) (hne : a ≠ b) :
    G.IsStrictlyDominatedByMixed i a (StdSimplex.single b) := by
  intro σ _
  have hsum : (∑ c : S i, (StdSimplex.single (R := ℝ) b).weights c *
      (-G.payoff i (Function.update σ i c))) = -G.payoff i (Function.update σ i b) := by
    rw [← Finsupp.sum_fintype _ (fun c p ↦ p * (-G.payoff i (Function.update σ i c)))
      (fun _ ↦ zero_mul _)]
    simp
  rw [hsum, neg_lt_neg_iff]
  exact h σ a hne

end DominantStrategy

end MathlibExt.GameTheory
