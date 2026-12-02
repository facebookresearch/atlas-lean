/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Set.Basic

/-!
# Proof outlines and interference freedom

Each component has an optional annotated command and a postcondition. The local proof rules
use assertions on an arbitrary state type and a supplied terminating-execution relation for
sequential, unannotated `await` bodies. Interference freedom checks each ordered pair of
distinct components: every atomic action of the acting command preserves the other
component's postcondition and, if it still has a command, every assertion in that command.
A terminated component performs no actions. There is no local-correctness assumption in the
interference check and no concurrent execution semantics or soundness theorem here.

## References

* Leonor Prensa Nieto, *Hoare Logic for Parallel Programs*, Isabelle/HOL `HOL-Hoare_Parallel`,
  §§1.1, 1.3–1.4: `ann_com` and `pre` in `OG_Com`, `com_validity` in `OG_Tran`, and
  `assertions`, `atomics`, `ann_hoare`, `interfree_aux`, and `interfree` in `OG_Hoare`.
  The local `await` rule uses semantic validity directly; the Isabelle rule instead uses
  syntactic atomicity and a derivation in its separate sequential proof system.
-/

@[expose] public section

namespace Cslib.IMP.OwickiGries

/-- **Annotated commands.** Over a state type `State`, `basic r f` records the assertion `r`
and a deterministic state update `f`. Sequences compose two annotated commands. A conditional
has assertion `r`, guard `b`, and two branches; a while loop has assertion `r`, guard `b`,
invariant `inv`, and an annotated body. `await r b body` has assertion `r`, guard `b`, and a
sequential, unannotated body from the parameter type `Body`. Assertions and guards are sets of
states. See Prensa Nieto, *Hoare Logic for Parallel Programs*, §1.1, `OG_Com.ann_com`. -/
inductive AnnCmd (State Body : Type*) where
  | basic (r : Set State) (f : State → State)
  | seq (first second : AnnCmd State Body)
  | ite (r b : Set State) (thenBranch elseBranch : AnnCmd State Body)
  | whileLoop (r b inv : Set State) (body : AnnCmd State Body)
  | await (r b : Set State) (body : Body)

variable {State Body : Type*}

namespace AnnCmd

/-- **First annotation.** The precondition of a sequence is the precondition of its first
command; every other command has its own annotation `r` as precondition. See Prensa Nieto,
*Hoare Logic for Parallel Programs*, §1.1, `OG_Com.pre`. -/
def pre : AnnCmd State Body → Set State
  | .basic r _ | .ite r _ _ _ | .whileLoop r _ _ _ | .await r _ _ => r
  | .seq first _ => first.pre

/-- **Assertions in an annotated command.** Collect the annotations `r` and the loop invariants
from the command and its annotated subcommands. This includes both branches of a conditional
and the loop body. Guards and the unannotated `await` body do not contribute assertions.
See Prensa Nieto, *Hoare Logic for Parallel Programs*, §1.4, `OG_Hoare.assertions`. -/
def assertions : AnnCmd State Body → Set (Set State)
  | .basic r _ | .await r _ _ => {r}
  | .seq first second => first.assertions ∪ second.assertions
  | .ite r _ thenBranch elseBranch => insert r (thenBranch.assertions ∪ elseBranch.assertions)
  | .whileLoop r _ inv body => insert r (insert inv body.assertions)

/-- **Atomic actions of an annotated command.** Collect the pairs of enabling sets and atomic
actions. A basic action contributes `(r, Sum.inl f)` and an `await` contributes
`(r ∩ b, Sum.inr body)`, treating its entire body as a single action. Sequences and conditionals
collect the actions of both subcommands, and loops collect those of the body, without adding
or restricting actions by their own guards or annotations. See Prensa Nieto,
*Hoare Logic for Parallel Programs*, §1.4, `OG_Hoare.atomics`. -/
def atomics : AnnCmd State Body → Set (Set State × ((State → State) ⊕ Body))
  | .basic r f => {(r, .inl f)}
  | .seq first second | .ite _ _ first second => first.atomics ∪ second.atomics
  | .whileLoop _ _ _ body => body.atomics
  | .await r b body => {(r ∩ b, .inr body)}

/-- **Non-interference with an assertion.** A command does not interfere with `p` if each of
its atomic actions `(r, a)` preserves `p` on steps from `r`, i.e. the partial-correctness
triple $\{p \cap r\}\,a\,\{p\}$ is valid. A basic update `f` steps from `s` to `f s`; an
`await` body can step to any result of the supplied terminating-execution relation `exec`.
If no such result exists from an enabled state, the triple has no obligation at that state.
See Prensa Nieto, *Hoare Logic for Parallel Programs*, §§1.3–1.4, `com_validity` and
`interfree_aux`. -/
def Noninterfering (c : AnnCmd State Body) (exec : Body → State → State → Prop)
    (p : Set State) : Prop :=
  ∀ a ∈ c.atomics,
    Relation.Preserves (fun s t ↦ s ∈ a.1 ∧ Sum.elim (fun f s t ↦ t = f s) exec a.2 s t)
      (· ∈ p)

/-- **Non-interference by action kind.** To show non-interference, check the image under each
enabled basic action and every terminating result of each enabled `await` body, in both cases
starting at a state satisfying `p`. -/
theorem noninterfering_iff {c : AnnCmd State Body} {exec : Body → State → State → Prop}
    {p : Set State} : c.Noninterfering exec p ↔
    (∀ r f, (r, .inl f) ∈ c.atomics → ∀ ⦃s⦄, s ∈ r → s ∈ p → f s ∈ p) ∧
    (∀ r body, (r, .inr body) ∈ c.atomics → ∀ ⦃s t⦄, s ∈ r → s ∈ p →
      exec body s t → t ∈ p) := by
  constructor
  · intro h
    exact ⟨fun r f ha _ hr hp ↦ h (r, .inl f) ha ⟨hr, rfl⟩ hp,
      fun r body ha _ _ hr hp he ↦ h (r, .inr body) ha ⟨hr, he⟩ hp⟩
  · rintro ⟨hbasic, hawait⟩ ⟨r, f | body⟩ ha s t ⟨hr, he⟩ hp
    · exact (show t = f s from he) ▸ hbasic r f ha hr hp
    · exact hawait r body ha hr hp he

end AnnCmd

/-- **Local correctness of an outline.** For a command and a postcondition `q`, the relation
is generated by six rules. A basic update must send every state in `r` to `q`. In a sequence
`first; second`, the first command must establish `second.pre`, and the second `q`. In a
conditional, `r ∩ b` and `r \ b` must imply their respective branches' preconditions, and
both branches must establish `q`. A loop must start in its invariant `inv`, establish the
body's precondition on `inv ∩ b`, preserve `inv` by the local body judgment, and establish
`q` on `inv \ b`. For `await`, every terminating execution of its sequential, unannotated
body from `r ∩ b` must end in `q`; termination is not required. Finally, the postcondition
can be weakened by enlarging `q`. See Prensa Nieto, *Hoare Logic for Parallel Programs*,
§1.4, `OG_Hoare.ann_hoare`, using semantic validity (§1.3, `OG_Tran.com_validity`) for `await`.
-/
inductive LocallyCorrect (exec : Body → State → State → Prop) :
    AnnCmd State Body → Set State → Prop where
  | basic {r q : Set State} {f : State → State}
      (h : r ⊆ f ⁻¹' q) : LocallyCorrect exec (.basic r f) q
  | seq {first second : AnnCmd State Body} {q : Set State}
      (hfirst : LocallyCorrect exec first second.pre) (hsecond : LocallyCorrect exec second q) :
      LocallyCorrect exec (.seq first second) q
  | ite {r b q : Set State} {thenBranch elseBranch : AnnCmd State Body}
      (hthenPre : r ∩ b ⊆ thenBranch.pre) (helsePre : r \ b ⊆ elseBranch.pre)
      (hthen : LocallyCorrect exec thenBranch q) (helse : LocallyCorrect exec elseBranch q) :
      LocallyCorrect exec (.ite r b thenBranch elseBranch) q
  | whileLoop {r b inv q : Set State} {body : AnnCmd State Body}
      (hinit : r ⊆ inv) (hbodyPre : inv ∩ b ⊆ body.pre) (hbody : LocallyCorrect exec body inv)
      (hexit : inv \ b ⊆ q) : LocallyCorrect exec (.whileLoop r b inv body) q
  | await {r b q : Set State} {body : Body}
      (h : ∀ ⦃s t⦄, s ∈ r ∩ b → exec body s t → t ∈ q) :
      LocallyCorrect exec (.await r b body) q
  | weaken {c : AnnCmd State Body} {q q' : Set State}
      (h : LocallyCorrect exec c q) (hle : q ⊆ q') : LocallyCorrect exec c q'

/-- **Component proof outline.** An optional annotated command paired with a postcondition.
`none` denotes a terminated component, which retains its postcondition. This pair does not
include a proof of local correctness. See Prensa Nieto, *Hoare Logic for Parallel Programs*,
§1.1, `OG_Com.com`'s `Parallel` constructor. -/
abbrev ProofOutline (State Body : Type*) := Option (AnnCmd State Body) × Set State

/-- **Interference freedom of proof outlines.** For each ordered pair of distinct indices `i`
and `j` in a finite family, if component `j` has command `actor`, every atomic action of
`actor` preserves component `i`'s postcondition and, if `i` is live, every assertion of its
current command. Preservation uses only states satisfying the assertion and the action's
own enabling set, and all terminating outcomes. A terminated component still has a protected
postcondition but contributes no actions or command assertions. An empty family or singleton
has no pairs to check. No local derivability is assumed. See Prensa Nieto,
*Hoare Logic for Parallel Programs*, §1.4, `OG_Hoare.interfree_aux` and `OG_Hoare.interfree`. -/
structure InterferenceFree (exec : Body → State → State → Prop) {n : ℕ}
    (outlines : Fin n → ProofOutline State Body) : Prop where
  /-- Every live component's actions preserve each other component's postcondition. -/
  post {i j : Fin n} (hne : i ≠ j) {actor : AnnCmd State Body}
      (hj : (outlines j).1 = some actor) : actor.Noninterfering exec (outlines i).2
  /-- Every live component's actions preserve each other live component's assertions. -/
  assertion {i j : Fin n} (hne : i ≠ j) {actor target : AnnCmd State Body}
      (hj : (outlines j).1 = some actor) (hi : (outlines i).1 = some target)
      {p : Set State} (hp : p ∈ target.assertions) : actor.Noninterfering exec p

end Cslib.IMP.OwickiGries
