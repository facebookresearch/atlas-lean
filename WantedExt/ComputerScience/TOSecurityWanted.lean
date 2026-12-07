/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Cslib.Security.Intransitive

/-- A reflexive interference relation; transitivity is not required. -/
abbrev Policy (D : Type*) := { relation : D → D → Prop // Std.Refl relation }

/-- A deterministic state-observed machine, with an observation for each security domain. -/
structure StateObservedMachine (S A O D : Type*) where
  start : S
  step : S → A → S
  obs : S → D → O
  dom : A → D

/-- Execute actions from left to right, starting at the supplied state. -/
def StateObservedMachine.run {S A O D : Type*} (M : StateObservedMachine S A O D)
    (s : S) (α : List A) : S :=
  α.foldl M.step s

/-- Append an event unless it already occurs at the end of the record. -/
noncomputable def absorptiveAppend {E : Type*} (σ : List E) (x : E) : List E := by
  classical
  exact if σ.getLast? = some x then σ else σ ++ [x]

/-- A domain's own actions and observations, with actions tagged by `Sum.inl` and observations
by `Sum.inr`. The observation after each action is recorded, with stuttering removed. -/
noncomputable def StateObservedMachine.view {S A O D : Type*}
    (M : StateObservedMachine S A O D) (u : D) (α : List A) : List (Sum A O) := by
  classical
  exact (α.foldl (fun (sv : S × List (Sum A O)) a =>
    let s' := M.step sv.1 a
    let v := if M.dom a = u then sv.2 ++ [Sum.inl a] else sv.2
    (s', absorptiveAppend v (Sum.inr (M.obs s' u))))
    (M.start, [Sum.inr (M.obs M.start u)])).2

/-- Transmitted information is an initial observation or a triple consisting of the previous
record, the sender's view, and the transmitting action. -/
inductive TOInformation (A O : Type*) where
  | initial (observation : O)
  | transmit (previous : TOInformation A O) (senderView : List (Sum A O)) (action : A)

/-- Record only permitted transmissions, using the sender's view before the transmitting action. -/
noncomputable def StateObservedMachine.transmitted {S A O D : Type*}
    (M : StateObservedMachine S A O D) (policy : Policy D) (u : D) (α : List A) :
    TOInformation A O := by
  classical
  exact (α.foldl (fun (history : List A × TOInformation A O) a =>
    (history.1 ++ [a], if policy.val (M.dom a) u then
      TOInformation.transmit history.2 (M.view (M.dom a) history.1) a else history.2))
    ([], TOInformation.initial (M.obs M.start u))).2

/-- **TO-security.** Construct the predicate saying that, for every domain and every two finite
traces, equality of transmitted information implies equality of the final observations.
The policy is reflexive and may be intransitive; no finiteness of states, actions, domains,
or observations is required. Views use post-action observations as in Eggert's dissertation,
*Security via Noninterference: Analyzing Information Flows* (2014), §2.5, and van der Meyden's
preliminary report, §2, Example 1. Transmissions use the sender's pre-action view.

Sources: Ron van der Meyden, *What, Indeed, Is Intransitive Noninterference?*, ESORICS 2007,
§3, Definition 4 (https://doi.org/10.1007/978-3-540-74835-9_16); Sebastian Eggert, Ron van der
Meyden, Henning Schnoor and Thomas Wilke, *Complexity and Unwinding for Intransitive
Noninterference*, arXiv:1308.1204v1, §§2.1, 2.2 and 2.6
(https://arxiv.org/abs/1308.1204v1). -/
public def_wanted toSecurityPredicate {S A O D : Type*}
    (M : StateObservedMachine S A O D) (policy : Policy D) :
    { secure : Prop // secure ↔ ∀ (u : D) (α α' : List A),
      M.transmitted policy u α = M.transmitted policy u α' →
        M.obs (M.run M.start α) u = M.obs (M.run M.start α') u }

end Cslib.Security.Intransitive
