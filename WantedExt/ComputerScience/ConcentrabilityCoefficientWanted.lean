/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Concentrability coefficient over admissible distributions

The batch data distribution `μ` on state-action pairs covers every policy's
state-action distribution up to a factor `C` when the concentrability
coefficient is a finite `C`. A distribution `ν` on `S × A` is admissible
(`IsAdmissible`; Chen and Jiang, Definition 1) if some policy induces it as
its time-`h` state-action law from the initial distribution `η₁`; the
coefficient (`concentrabilityCoefficient`; Chen and Jiang, Assumption 1) is
the supremum of `ν(s,a)/μ(s,a)` over admissible `ν` and `(s,a)`, an extended
nonnegative real with `0/0 = 0` and a positive numerator over zero `= ∞`,
as for Munos's coefficients.

Time steps are `0`-indexed (`t = h - 1`), with `t = 0` the initial state from
`η₁`. Policies are history-dependent randomized policies
(`HistoryPolicy.law`), which induce the same time-`t` state-action marginals
as some non-stationary stochastic policy, so the supremum is the page's. All
actions are available in every state. Rewards and discount in `M` are unused:
the coefficient depends on the transition law and `η₁`, not only on `μ`. The
Lemma 12 norm transfer, by which the coefficient enters sample-complexity
bounds, is not stated here.

Sources: J. Chen and N. Jiang, *Information-Theoretic Considerations in Batch
Reinforcement Learning*, ICML 2019, PMLR 97:1042–1051, §2.1–§2.2, §3.2,
Definition 1, Assumption 1; R. Munos, *Performance Bounds in Lp-norm for
Approximate Value Iteration*, SIAM J. Control Optim. 46(2), 2007, §5.1,
Definition 5.1.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

open Convexity

universe u

/-- The state-action law at time `t` under `π` from `η₁`: the mass of `(s, a)`
is the `η₁`-mixture over initial states `s₀` of the `law`-mass of histories
ending in `s` times the action-law mass of `a`. Time `0` is the initial step
(`t = h - 1` for the page's `1`-indexed `h`). -/
noncomputable def stateActionWeights
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A]
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (η₁ : StdSimplex ℝ S) (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (t : ℕ)
    (p : S × A) : ℝ :=
  ∑ s₀, η₁.weights s₀ *
    ∑ h : History S A t,
      if History.last t h = p.1 then
        (HistoryPolicy.law M hM π s₀ t h).toReal * (π.actionLaw t h p.2).toReal
      else 0

/-- A state-action distribution is admissible (Chen and Jiang, Definition 1) if
some history-dependent randomized policy induces it as its time-`t`
state-action law from `η₁`. History-dependent policies induce the same
time-`t` marginals as some non-stationary stochastic policy, so this is the
page's class. -/
def IsAdmissible
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A]
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (η₁ : StdSimplex ℝ S) (ν : StdSimplex ℝ (S × A)) : Prop :=
  ∃ (t : ℕ) (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))),
    ∀ p, ν.weights p = stateActionWeights M hM η₁ π t p

/-- **Concentrability coefficient over admissible distributions.** The
coefficient of the batch data distribution `μ` (Chen and Jiang, Assumption 1):
the supremum of `ν(s,a)/μ(s,a)` over admissible `ν` and `(s,a)`, an extended
nonnegative real. The ratio is `ENNReal.ofReal` division, so `0/0 = 0` and a
positive numerator over zero is `∞`, as for Munos's coefficients. It is the
least `C` with every ratio at most `C`, and depends on the transitions and
`η₁`, not only on `μ`; rewards and discount in `M` are unused.

Sources: J. Chen and N. Jiang, *Information-Theoretic Considerations in Batch
Reinforcement Learning*, ICML 2019, Definition 1 and Assumption 1; R. Munos,
*Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM
J. Control Optim. 46(2), 2007, §5.1, Definition 5.1. -/
public def_wanted concentrabilityCoefficient
    {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A]
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (η₁ : StdSimplex ℝ S) (μ : StdSimplex ℝ (S × A)) :
    { C : ℝ≥0∞ //
      C = ⨆ (ν : { ν : StdSimplex ℝ (S × A) // IsAdmissible M hM η₁ ν }) (p : S × A),
        ENNReal.ofReal (ν.1.weights p) / ENNReal.ofReal (μ.weights p) }

end Cslib.Algorithms.Lean.MarkovDecision
