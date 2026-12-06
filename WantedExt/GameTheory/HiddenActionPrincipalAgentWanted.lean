/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.HiddenAction
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MetaMathlibExt.HiddenAction

open Domains.Economics.HiddenAction

/-- An outcome-dependent payment vector satisfying limited liability. -/
def Contract (O : Type*) := {t : O → ℝ // Model.LimitedLiability t}

/-- A response accepts with a principal-favorable best response satisfying individual rationality
at outside utility zero, or rejects exactly when no action satisfies individual rationality.
This definition also applies to technologies without a zero-cost action. -/
def IsResponse {A O : Type*} [Fintype O] (M : Model A O) (t : Contract O)
    (response : Option A) : Prop :=
  match response with
  | some a => M.Selected t.val a ∧ M.Participates 0 t.val a
  | none => ¬ ∃ a, M.Participates 0 t.val a

/-- Principal utility from a contract, evaluated at the action chosen by the response function. -/
noncomputable def principalUtility {A O : Type*} [Fintype O] (M : Model A O)
    (response : Contract O → A) (t : Contract O) : ℝ :=
  M.profit t.val (response t)

/-- An optimal contract maximizes principal utility over all limited-liability contracts.
The response function must satisfy `IsResponse`; no existence of an optimum is asserted. -/
def IsOptimalContract {A O : Type*} [Fintype O] (M : Model A O)
    (response : Contract O → A) (t : Contract O) : Prop :=
  (∀ s, IsResponse M s (some (response s))) ∧
    IsMaxOn (principalUtility M response) Set.univ t

/-- **Hidden-action principal-agent instance and contract.** There are `n + 1` actions and `m`
outcomes. Action indices start at zero, with ordered costs and a zero-cost first action; outcome
rewards are nonnegative. The existing `Model.law` gives nonnegative outcome probabilities summing
to one. Expected reward is `M.payment M.reward a`, expected payment is `M.payment t.val a`, agent
utility is `M.agentUtility t.val a`, and principal utility is `M.profit t.val a`.

Every outcome-dependent, nonnegative contract has a response maximizing agent utility and breaking
ties in favor of the principal. It accepts with utility at least the first action's expected
payment, which is nonnegative, so participation at outside utility zero is automatic. Without the
zero-cost assumption, `IsResponse` instead requires individual rationality and permits rejection
exactly when no action participates; in particular, a single action of cost one under the zero
contract is rejected. Principal utility is evaluated at the response by `principalUtility`, and
`IsOptimalContract` specifies its maximization without asserting existence of an optimal contract.
The normalized law and nonempty action set imply that the outcome set is nonempty.

Sources: S. J. Grossman and O. D. Hart, *An Analysis of the Principal-Agent Problem*, Econometrica
51(1) (1983); P. Dütting, T. Roughgarden and I. Talgam-Cohen, *Simple versus Optimal Contracts*,
EC 2019, §2, arXiv:1808.03713. -/
public def_wanted principalAgentResponse (n m : ℕ) (M : Model (Fin (n + 1)) (Fin m))
    (hcost : Monotone M.cost) (hzero : M.cost 0 = 0) (hreward : ∀ o, 0 ≤ M.reward o) :
    {response : Contract (Fin m) → Fin (n + 1) //
      ∀ t, IsResponse M t (some (response t)) ∧
        0 ≤ M.payment t.val 0 ∧ M.payment t.val 0 ≤ M.agentUtility t.val (response t)}

end MetaMathlibExt.HiddenAction
