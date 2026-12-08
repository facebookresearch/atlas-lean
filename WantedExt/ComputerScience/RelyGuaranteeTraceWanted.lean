/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.RelyGuarantee

/-!
# Trace model of rely-guarantee reasoning
-/

namespace WantedExt.ComputerScience.RelyGuarantee

open Cslib.Languages.RelyGuarantee

public section

universe u

/-- **Trace semantics of a program relation.** The trace semantics of a program relation `step` with
termination test `terminated`: environment steps keep the control and change the state arbitrarily;
computations are nonempty lists whose consecutive configurations are related by `step` or an
environment step; `assum pre R` holds the computations starting in `pre` whose environment steps lie
in `R`; `comm G post` holds those whose `step` transitions lie in `G` and whose final configuration,
if terminated, has its state in `post`; and `satisfies P pre R G post` holds when every computation
from control `P` in `assum pre R` lies in `comm G post`. -/
structure TraceModel (State Control : Type*) (step : (Control × State) → (Control × State) → Prop)
    (terminated : Control → Prop) where
  environmentStep : (Control × State) → (Control × State) → Prop
  computation : Set (List (Control × State))
  assum : Set State → Set (State × State) → Set (List (Control × State))
  comm : Set (State × State) → Set State → Set (List (Control × State))
  satisfies : Control → Set State → Set (State × State) → Set (State × State) → Set State → Prop
  environmentStep_iff : ∀ a b, environmentStep a b ↔ a.1 = b.1
  computation_iff : ∀ trace, trace ∈ computation ↔
    trace ≠ [] ∧ trace.IsChain (fun a b => step a b ∨ environmentStep a b)
  assum_iff : ∀ pre R trace, trace ∈ assum pre R ↔
    trace ∈ computation ∧
      (∀ first, trace.head? = some first → first.2 ∈ pre) ∧
      trace.IsChain (fun a b => environmentStep a b → (a.2, b.2) ∈ R)
  comm_iff : ∀ G post trace, trace ∈ comm G post ↔
    trace ∈ computation ∧
      trace.IsChain (fun a b => step a b → (a.2, b.2) ∈ G) ∧
      (∀ last, trace.getLast? = some last → terminated last.1 → last.2 ∈ post)
  satisfies_iff : ∀ P pre R G post, satisfies P pre R G post ↔
    ∀ s trace, trace.head? = some (P, s) →
      trace ∈ assum pre R → trace ∈ comm G post

/-- **Sequential and parallel rely-guarantee trace models.** The sequential and parallel models,
together with rely-stability of assertions. -/
structure RelyGuaranteeTraceModel (State : Type*) where
  sequential : TraceModel State (Option (Command State)) ProgramStep (fun P => P = none)
  parallel : TraceModel State (List (Option (Command State))) parallelStep
    (fun Ps => ∀ P ∈ Ps, P = none)
  stable : Set State → Set (State × State) → Prop
  stable_iff : ∀ p R, stable p R ↔ ∀ s t, s ∈ p → (s, t) ∈ R → t ∈ p

/-- **Trace model of rely-guarantee reasoning.** Construct the sequential and parallel
trace models for an arbitrary state type. Commands, optional-command configurations and
the least small-step program relation are fixed above; await executes its body to
termination using program transitions only. In each model, environment steps preserve
the command control and may change the state arbitrarily, including after termination.
Computations are finite nonempty configuration lists in which each consecutive pair is a
program step or an environment step. Assumptions require the initial
precondition and the rely relation on every environment transition; commitments require
the guarantee on every program transition and the postcondition at a terminated final
configuration. A control satisfies `(pre, R, G, post)` when every computation that starts at that
control in any initial state and lies in the assumptions also lies in the commitments.
Assertion stability is preservation along the rely relation. Parallel program steps
update one component in a shared state; termination means every component is `none`,
also for an empty component list. Sequential command satisfaction is
`sequential.satisfies (some C)` and parallel command satisfaction is
`parallel.satisfies (components.map some)`.

Source: L. Prensa Nieto, *Hoare Logic for Parallel Programs*, Isabelle/HOL
HOL-Hoare_Parallel library, document of May 23, 2024, §§3.1–3.3 (`etran`, `ctran`,
`cptn`, `assum`, `comm`, `com-validity` and their parallel counterparts), and §3.4.1
(`stable`). See also P. Aczel, *On an inference rule for parallel composition* (1983),
and K. R. Apt, F. S. de Boer and E.-R. Olderog, *Verification of Sequential and
Concurrent Programs*, 3rd ed. (2009). -/
def_wanted relyGuaranteeTraceModel (State : Type*) : RelyGuaranteeTraceModel State

end

end WantedExt.ComputerScience.RelyGuarantee
