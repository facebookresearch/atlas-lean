/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma

/-!
# Finite extensive-form games with information sets

A game tree has terminal payoffs, chance nodes with probabilities, and decisions labeled by
player and information set. All occurrences of an information set use the same action type.
The occurrences of terminal nodes are distinguished even when their payoffs agree.

Pure strategies choose one action per information set. A mixed strategy samples a whole pure
plan, whereas a behavior strategy specifies a distribution for each information set. Behavior
play draws an action locally on each visit, including on repeated visits if the tree has them.
We do not impose perfect recall or assert realization equivalence of the two randomizations.

## References

* B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.7, pp. 66–68
  (information sets and strategies), and §3.10, p. 71 (leaf probabilities and payoffs).
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Finset

universe u v w

/-- An extensive-form tree with players `ι`, information sets `I i` for each player and actions
`A i h` at each information set. For finite action types, this is a finite rooted game tree. -/
inductive ExtensiveFormGame (ι : Type u) (I : ι → Type v) (A : ∀ i, I i → Type w) where
  /-- A terminal node with a real payoff for each player. -/
  | terminal (payoff : ι → ℝ) : ExtensiveFormGame ι I A
  /-- Chance samples one of the children according to a probability mass function. -/
  | chance {n : ℕ} (law : PMF (Fin n)) (next : Fin n → ExtensiveFormGame ι I A) :
      ExtensiveFormGame ι I A
  /-- Player `i` chooses an action at information set `h`, selecting the corresponding child. -/
  | decision (i : ι) (h : I i) (next : A i h → ExtensiveFormGame ι I A) :
      ExtensiveFormGame ι I A

namespace ExtensiveFormGame

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- A terminal history is a path from the root to a leaf, including its choice of branch at
all prior chance and decision nodes. -/
def Leaf : ExtensiveFormGame ι I A → Type w
  | .terminal _ => PUnit
  | .chance _ next => Σ a, Leaf (next a)
  | .decision _ _ next => Σ a, Leaf (next a)

/-- There are finitely many terminal histories when each action type is finite. -/
noncomputable instance instFintypeLeaf [∀ i h, Fintype (A i h)]
    (t : ExtensiveFormGame ι I A) : Fintype t.Leaf := by
  induction t with
  | terminal _ => exact inferInstanceAs (Fintype PUnit)
  | chance _ next ih =>
    let _ : ∀ a, Fintype (next a).Leaf := ih
    exact inferInstanceAs (Fintype (Σ a, (next a).Leaf))
  | decision i h next ih =>
    let _ : ∀ a, Fintype (next a).Leaf := ih
    exact inferInstanceAs (Fintype (Σ a : A i h, (next a).Leaf))

/-- The payoff vector at the end of the terminal history. -/
def leafPayoff : (t : ExtensiveFormGame ι I A) → t.Leaf → ι → ℝ
  | .terminal v, _ => v
  | .chance _ next, l => leafPayoff (next l.1) l.2
  | .decision _ _ next, l => leafPayoff (next l.1) l.2

/-- A pure strategy of `i` plans one action at every information set of that player. -/
abbrev PureStrategy (A : ∀ i, I i → Type w) (i : ι) := ∀ h : I i, A i h

/-- A mixed strategy of `i` is a probability distribution over complete pure plans. -/
abbrev MixedStrategy (A : ∀ i, I i → Type w) (i : ι) := PMF (PureStrategy A i)

/-- A behavior strategy specifies a local action distribution at each information set of `i`. -/
abbrev BehaviorStrategy (A : ∀ i, I i → Type w) (i : ι) := ∀ h : I i, PMF (A i h)

/-- Behavior play induces a probability distribution on terminal histories. Chance and each
visit to an information set draw a branch from the corresponding local distribution. -/
noncomputable def behaviorDistribution (σ : ∀ i, BehaviorStrategy A i) :
    (t : ExtensiveFormGame ι I A) → PMF t.Leaf
  | .terminal _ => PMF.pure PUnit.unit
  | .chance law next =>
    law.bind fun a => (behaviorDistribution σ (next a)).map (Sigma.mk a)
  | .decision i h next =>
    (σ i h).bind fun a => (behaviorDistribution σ (next a)).map (Sigma.mk a)

/-- A pure profile induces a terminal-history distribution by making each player's choices
deterministic and retaining all chance probabilities. -/
noncomputable def pureDistribution (t : ExtensiveFormGame ι I A) (σ : ∀ i, PureStrategy A i) :
    PMF t.Leaf :=
  t.behaviorDistribution fun i h => PMF.pure (σ i h)

/-- The product distribution on pure profiles for independently sampled complete pure plans. -/
noncomputable def mixedProfileDistribution [Fintype ι] [∀ i, Fintype (I i)]
    [∀ i h, Fintype (A i h)] (σ : ∀ i, MixedStrategy A i) : PMF (∀ i, PureStrategy A i) := by
  classical
  refine PMF.ofFintype (fun s => ∏ i, σ i (s i)) ?_
  rw [← Fintype.prod_sum]
  have h (i : ι) : ∑ s, σ i s = 1 := by
    simpa only [tsum_fintype] using (σ i).tsum_coe
  simp only [h, prod_const_one]

/-- Mixed play induces a distribution on terminal histories by first drawing each player's
complete pure plan, then playing that profile with the given chance probabilities. -/
noncomputable def mixedDistribution [Fintype ι] [∀ i, Fintype (I i)]
    [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A) (σ : ∀ i, MixedStrategy A i) :
    PMF t.Leaf :=
  (mixedProfileDistribution σ).bind t.pureDistribution

/-- Expected real payoff of player `i` is the sum of each terminal payoff times the
probability of its history. This applies to pure, mixed and behavior play. -/
noncomputable def expectedPayoff [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A)
    (law : PMF t.Leaf) (i : ι) : ℝ :=
  ∑ l, (law l).toReal * t.leafPayoff l i

/-- The strategic form uses complete pure plans as actions and their expected terminal payoffs
as payoffs. Each action type at an information set is nonempty. -/
noncomputable def toStrategicGame [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)]
    (t : ExtensiveFormGame ι I A) : StrategicGame ι (PureStrategy A) where
  payoff i s := t.expectedPayoff (t.pureDistribution s) i
  strategy_nonempty _i := inferInstance

end ExtensiveFormGame
end MathlibExt.GameTheory
