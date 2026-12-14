/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dynamic rational inattention: the choice-rule problem

Period `t` in Lean represents period `t + 1` in the paper. The state prior is represented
by finite prefix laws and their consistent one-step conditional laws. Choice and costless
signal laws then give the joint histories used in the objective.

## References

* [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
  decision-making* (§§2–2.1, accepted manuscript pp. 7–10)][steiner2017inattention].
-/

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter

namespace DynamicInattention

variable {A Y : Type*} {Θ : ℕ → Type*}

/-- The history `θ^t` up to and including the current state.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2, accepted manuscript p. 7)][steiner2017inattention]. -/
abbrev StateHistory (Θ : ℕ → Type*) (t : ℕ) := (i : Fin (t + 1)) → Θ i.val

/-- A decision node is the previous sequence of actions and costless observations.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1 after Lemma 1, p. 10)][steiner2017inattention]. -/
abbrev DecisionNode (A Y : Type*) (t : ℕ) := Fin t → A × Y

/-- The current decision history `ω^t` consists of the state prefix and the decision node.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1, accepted manuscript p. 10)][steiner2017inattention]. -/
abbrev History (A Y : Type*) (Θ : ℕ → Type*) (t : ℕ) := StateHistory Θ t × DecisionNode A Y t

/-- A choice rule assigns an action law to each current history.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1, definition of p, p. 10)][steiner2017inattention]. -/
abbrev ChoiceRule (A Y : Type*) (Θ : ℕ → Type*) := ∀ t, History A Y Θ t → PMF A

/-- A default action law may depend on past actions and signals, but not the state history.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, default rule, accepted manuscript p. 12)][steiner2017inattention]. -/
abbrev DefaultRule (A Y : Type*) := ∀ t, DecisionNode A Y t → PMF A

/-- The primitives of the reduced dynamic attention problem. Prefix consistency expresses
that `nextState` is a conditional of the exogenous prior; it depends on all earlier states,
not on actions or realized signals. Choices of the conditional on zero-prior prefixes do not
change any induced prefix law. The discount condition is written as an eventual uniform
bound strictly below one, equivalent to the source's `limsup δₜ < 1`.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§§2–2.1, pp. 7–10)][steiner2017inattention]. -/
structure Model (A Y : Type*) (Θ : ℕ → Type*) where
  /-- Finite-dimensional laws of the state prior. -/
  prior : (t : ℕ) → PMF (StateHistory Θ t)
  /-- The next state given the complete current state history. -/
  nextState : (t : ℕ) → StateHistory Θ t → PMF (Θ (t + 1))
  /-- The one-step conditional gives the next state-prefix law. -/
  prior_step : ∀ t (θ : StateHistory Θ t) (k : Θ (t+1)),
    prior (t+1) (Fin.snoc θ k) = prior t θ * nextState t θ k
  /-- A costless signal is drawn after the action. -/
  signal : (t : ℕ) → History A Y Θ t → A → PMF Y
  /-- Flow payoff depends only on states and actions through the current period. -/
  flow : (t : ℕ) → StateHistory Θ t → (Fin t → A) → A → ℝ
  /-- Uniform bound on the absolute flow payoff. -/
  bounded_flow : ∃ K : ℝ, ∀ t θ a b, |flow t θ a b| ≤ K
  /-- One-period discount factors. -/
  discount : ℕ → ℝ
  /-- Every discount factor belongs to `[0,1]`. -/
  discount_mem : ∀ t, discount t ∈ Set.Icc (0 : ℝ) 1
  /-- From some period on, every factor is bounded by a common number less than one. -/
  eventually_discounted : ∃ ρ : ℝ, ρ < 1 ∧ ∀ᶠ t in atTop, discount t ≤ ρ

namespace Model

variable (M : Model A Y Θ)

/-- The law of the next decision history conditional on the current history and action.
The state extension is drawn from the prior conditional and the costless signal from its
specified law, then both are appended to the appropriate prefixes.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2, costless signals and exogenous states, pp. 7–9)][steiner2017inattention]. -/
noncomputable def transition (t : ℕ) (ω : History A Y Θ t) (a : A) :
    PMF (History A Y Θ (t+1)) :=
  (M.signal t ω a).bind fun y => (M.nextState t ω.1).map fun k =>
    (Fin.snoc ω.1 k, Fin.snoc ω.2 (a, y))

/-- The induced law of the decision history before the action: start from the state prior
and the unique empty decision node, then alternate choice and transition.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1, law in Eq. (3), p. 10)][steiner2017inattention]. -/
noncomputable def inducedHistory (p : ChoiceRule A Y Θ) : (t : ℕ) → PMF (History A Y Θ t)
  | 0 => (M.prior 0).map fun θ => (θ, Fin.elim0)
  | t + 1 => (inducedHistory p t).bind fun ω => (p t ω).bind (M.transition t ω)

/-- The joint law of the state prefix, current action, and decision node in period `t`.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1, Eq. (3), p. 10)][steiner2017inattention]. -/
noncomputable def actionJoint (p : ChoiceRule A Y Θ) (t : ℕ) :
    PMF (StateHistory Θ t × A × DecisionNode A Y t) :=
  (M.inducedHistory p t).bind fun ω => (p t ω).map fun a => (ω.1, a, ω.2)

/-- The paper's effective discount in current period `t` is the product of all factors up to it.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2, definition of δ(t), accepted manuscript p. 8)][steiner2017inattention]. -/
noncomputable def discountProduct (t : ℕ) : ℝ := ∏ i ∈ Finset.range (t+1), M.discount i

/-- With strictly positive one-period discounts, every finite effective discount is positive.

Source: derived from [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and
 delay in decision-making* (§2, definition of δ(t), p. 8)][steiner2017inattention]. -/
lemma discountProduct_pos (h : ∀ i, 0 < M.discount i) (t : ℕ) : 0 < M.discountProduct t :=
  Finset.prod_pos fun i _ => h i

variable [Fintype A] [Fintype Y] [∀ t, Fintype (Θ t)]

/-- Expected payoff net of information cost for a period, before effective discounting.
The finite conditional mutual information is averaged over decision nodes by its definition;
`log 2` converts the library's bits to the natural-log units in the paper.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1, Lemma 1 and Eq. (3), p. 10)][steiner2017inattention]. -/
noncomputable def netFlow (p : ChoiceRule A Y Θ) (t : ℕ) : ℝ :=
  let J := M.actionJoint p t
  (∑ j, (J j).toReal * M.flow t j.1 (fun i => (j.2.2 i).1) j.2.1) -
    Real.log 2 * InformationTheory.finiteConditionalMutualInformation J

/-- A solution of the reduced inattention problem maximizes the infinite discounted sum of
expected net period payoffs. Summability is explicit for every candidate, so a divergent
series cannot be compared using Lean's default value for `tsum`. Bounded payoffs, the finite
fixed action set, and eventual discounting imply this condition in the source model.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§2.1, Eq. (3), p. 10; convergence discussion p. 9)][steiner2017inattention]. -/
def SolvesInattention (p : ChoiceRule A Y Θ) : Prop :=
  (∀ r : ChoiceRule A Y Θ, Summable fun t => M.discountProduct t * M.netFlow r t) ∧
  ∀ r : ChoiceRule A Y Θ,
    (∑' t, M.discountProduct t * M.netFlow r t) ≤ ∑' t, M.discountProduct t * M.netFlow p t

/-- The node marginal under the policy and costless signal process.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, reached nodes in Theorem 1, p. 13)][steiner2017inattention]. -/
noncomputable def nodeLaw (p : ChoiceRule A Y Θ) (t : ℕ) : PMF (DecisionNode A Y t) :=
  (M.inducedHistory p t).map Prod.snd

/-- The joint mass of the action and node equals the node mass times the default mass.
For a reached node this is precisely Eq. (5) with a conditional action probability; this
formulation makes no claim about a conditional probability at an unreachable node.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Eq. (5), p. 13)][steiner2017inattention]. -/
def AgreesAtReachedNodes (p : ChoiceRule A Y Θ) (q : DefaultRule A Y) : Prop :=
  ∀ t z, M.nodeLaw p t z ≠ 0 → ∀ a,
    ((M.actionJoint p t).map Prod.snd) (a, z) = M.nodeLaw p t z * q t z a

/-- The action-and-node joint mass is the node mass times the default mass whenever the
node is reached and its period has positive effective discount. This cross-multiplies
Eq. (5), avoiding any conditional probability at a zero-mass node.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Eq. (5), p. 13)][steiner2017inattention]. The additional restriction
is explained in the statement of the corrected theorem. -/
def AgreesAtDiscountedReachedNodes (p : ChoiceRule A Y Θ) (q : DefaultRule A Y) : Prop :=
  ∀ t z, 0 < M.discountProduct t → M.nodeLaw p t z ≠ 0 → ∀ a,
    ((M.actionJoint p t).map Prod.snd) (a, z) = M.nodeLaw p t z * q t z a

end Model

end DynamicInattention
