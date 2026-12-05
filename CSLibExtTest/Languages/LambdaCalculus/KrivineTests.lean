/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.Krivine

/-!
# Tests for grouped Krivine simulation

Concrete computations check argument order, the retained stack, parent lookup into a captured
environment, and the distinction between decoding a missing variable and stepping on it. The
examples use the public decoder equations to assert exact terms, not just endpoints named by
a theorem.
-/

namespace Cslib.Languages.LambdaCalculus.KrivineTests

open Cslib.Languages.LambdaCalculus.Krivine

private def a : Term := .const "a"
private def b : Term := .const "b"
private def c : Term := .const "c"
private def ca : Closure := .mk a .empty
private def cb : Closure := .mk b .empty
private def cc : Closure := .mk c .empty

-- The two slots are used in reverse order to distinguish them. The third argument remains.
private def swapBody : Term := .app (.var 0 1) (.var 0 0)
private def swap : Term := .lam 2 swapBody
private def input : State := ⟨.app (.app (.app swap a) b) c, .empty, []⟩
private def pending : State := ⟨swap, .empty, [ca, cb, cc]⟩
private def entered : State := ⟨swapBody, .frame .empty [ca, cb], [cc]⟩
private def output : State := ⟨b, .empty, [.mk (.var 0 0) (.frame .empty [ca, cb]), cc]⟩

example : Step pending entered := Step.lam (by decide)

example : pending.decode = Term.app (.app (.app swap a) b) c := by
  simp [State.decode, Term.applyArgs, pending, swap, swapBody, ca, cb, cc, a, b, c]

example : entered.decode = Term.app (.app b a) c := by
  simp [State.decode, Term.applyArgs, Env.lookup, entered, swapBody, ca, cb, cc, a, b, c]

example : HeadStep pending.decode entered.decode := decode_lam _ _ _ _ (by decide)

example : Step ⟨.app swap a, .empty, [cb, cc]⟩ pending := Step.app

example : State.decode ⟨.app swap a, .empty, [cb, cc]⟩ = pending.decode := decode_app _ _ _ _

example (s : State) : ¬ Step ⟨swap, .empty, [ca]⟩ s := by
  intro h
  change Step ⟨.lam 2 swapBody, .empty, [ca]⟩ s at h
  cases h with
  | lam hlen => exact (by decide : ¬ (2 : ℕ) ≤ [ca].length) hlen

private theorem run : Relation.ReflTransGen Step input output :=
  .head Step.app <| .head Step.app <| .head Step.app <| .head (Step.lam (by decide)) <|
    .head Step.app <| .single (Step.var rfl)

example : Relation.ReflTransGen HeadStep (Term.app (.app (.app swap a) b) c)
    (Term.app (.app b a) c) := by
  simpa [State.decode, Term.applyArgs, Env.lookup, input, output, swap, swapBody,
    cc, ca, cb, a, b, c] using trace_simulation run

-- Pass over the caller frame, select its parent's second slot, then read slot zero of the
-- environment carried by that closure. The latter is distinct from the caller and its parent.
private def captured : Env := .frame .empty [cb]
private def caller : Env := .frame (.frame .empty [cc, .mk (.var 0 0) captured]) [ca]

example : Step ⟨.var 1 1, caller, [cc]⟩ ⟨.var 0 0, captured, [cc]⟩ := Step.var rfl

example : State.decode ⟨.var 1 1, caller, [cc]⟩ =
    State.decode ⟨.var 0 0, captured, [cc]⟩ := decode_var _ rfl

example : State.decode ⟨.var 1 1, caller, [cc]⟩ = Term.app b c := by
  simp [State.decode, Term.applyArgs, Env.lookup, caller, captured, ca, cb, cc, a, b, c]

example (s : State) : ¬ Step ⟨.var 2 0, caller, []⟩ s := by
  intro h
  cases h with
  | var hlookup => cases hlookup

example : caller.decode (.var 2 0) = Term.dummy := by
  simp [Env.lookup, caller]

example (e : Env) : (Closure.mk .dummy e).decode = Term.dummy := by
  simp

-- A malformed bound slot is preserved while its lambda remains, becomes the dummy when that
-- block is eliminated, and has no machine lookup transition in the resulting environment.
private def badBody : Term := .var 0 2
private def badStack : List Closure := [ca, cb]

example : Env.empty.decode (.lam 2 badBody) = Term.lam 2 badBody := by
  simp [badBody]

example : HeadStep ((Term.lam 2 badBody).applyArgs [a, b]) .dummy := by
  exact HeadStep.beta (n := 2) (t := badBody) (args := [a, b]) (rest := []) rfl (by
    simp [Term.Closed, Term.Scoped, a, b])

example : State.decode ⟨badBody, .frame .empty badStack, []⟩ = Term.dummy := by
  simp [State.decode, Term.applyArgs, Env.lookup, badBody, badStack]

example : HeadStep (State.decode ⟨.lam 2 badBody, .empty, badStack⟩) .dummy := by
  have htwo : ((2 : ℕ+) : ℕ) = 2 := rfl
  simpa [State.decode, Term.applyArgs, Env.lookup, badBody, badStack, htwo] using
    decode_lam 2 badBody .empty badStack (by decide)

example (s : State) : ¬ Step ⟨badBody, .frame .empty badStack, []⟩ s := by
  intro h
  change Step ⟨.var 0 2, .frame .empty badStack, []⟩ s at h
  cases h with
  | var hlookup => cases hlookup

-- Under the remaining binder: retain its variable, insert the closed second argument
-- unshifted, and lower the depth of a reference to a block outside the eliminated one.
private def idTerm : Term := .lam 1 (.var 0 0)
private def nestedBody : Term :=
  .lam 1 (.app (.app (.var 0 0) (.var 1 1)) (.var 2 0))

example : nestedBody.eliminate [a, idTerm] 0 =
    Term.lam 1 (.app (.app (.var 0 0) idTerm) (.var 1 0)) := rfl

example : HeadStep (State.decode ⟨.lam 2 nestedBody, captured, [ca, .mk idTerm .empty]⟩)
    (Term.lam 1 (.app (.app (.var 0 0) idTerm) b)) := by
  have htwo : ((2 : ℕ+) : ℕ) = 2 := rfl
  simpa [State.decode, Term.applyArgs, Env.lookup, nestedBody, idTerm, captured, ca, cb,
    htwo, a, b] using
    decode_lam 2 nestedBody captured [ca, .mk idTerm .empty] (by decide)

end Cslib.Languages.LambdaCalculus.KrivineTests
