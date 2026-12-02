/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.EffectHandlers.Safety
public import CSLibExtTest.Languages.LambdaCalculus.EffectHandlers.BasicTests
public import Cslib.Foundations.Control.Monad.Free.Effects

/-!
# Tests for the type safety of the effect-handler calculus

Pins restate every public declaration of `CSLibExt.Languages.LambdaCalculus.EffectHandlers.Safety`,
each closed by the declaration itself.

The free-model agreement test runs the boolean state handler of the basic tests, which returns a
function of the initial state, on two programs from both initial states: `set true` followed by
`get`, and `get` followed by setting the negation and `get`. For each run, the handled program
applied to the initial state reaches `return w` by steps of the calculus, and `w` is the result of
the same program in the free state monad run from that state; that run is the fold of the
canonical state interpreter. The first program needs the handler re-installed by the continuation
of the `set` call, so it fails under shallow handling.

Further checks apply the safety theorems to the programs of the basic tests: the handled state
program and the deep-handling program are closed typed pure computations, so they return or step,
and the uncaught call of the basic tests lies in its effect set. A last check shows that progress
needs closedness: in the context `x : bool`, `if x then return () else return ()` is a pure typed
computation that is normal and no answer.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.EffectHandlers

namespace SafetyTests

open BasicTests

universe u

/-! ### Statement pins -/

section Pins

variable {Op : Type u} [DecidableEq Op] {sig : Op → VTy Op × VTy Op}

/-- Pin: an uncaught operation lies in the effect set. -/
theorem mem_of_unhandled_pin {Γ : List (VTy Op)} {E : ECtx Op} {o : Op} {v : Val Op}
    {A : VTy Op} {Δ : Finset Op} (h : HasCTy sig Γ (E.plug (.op o v)) ⟨A, Δ⟩)
    (hE : o ∉ E.handled) : o ∈ Δ :=
  HasCTy.mem_of_unhandled h hE

/-- Pin: pure answers are returned values. -/
theorem ret_of_answer_pin {Γ : List (VTy Op)} {c : Comp Op} {A : VTy Op}
    (h : HasCTy sig Γ c ⟨A, ∅⟩) (ha : c.Answer) : ∃ v, c = .ret v :=
  HasCTy.ret_of_answer h ha

/-- Pin: preservation. -/
theorem preservation_pin {Γ : List (VTy Op)} {c c' : Comp Op} {C : CTy Op}
    (h : HasCTy sig Γ c C) (hs : Step c c') : HasCTy sig Γ c' C :=
  HasCTy.preservation h hs

/-- Pin: progress. -/
theorem progress_pin {c : Comp Op} {C : CTy Op} (h : HasCTy sig [] c C) :
    c.Answer ∨ ∃ c', Step c c' :=
  HasCTy.progress h

/-- Pin: progress for closed pure computations. -/
theorem progress_pure_pin {c : Comp Op} {A : VTy Op} (h : HasCTy sig [] c ⟨A, ∅⟩) :
    (∃ v, c = .ret v) ∨ ∃ c', Step c c' :=
  HasCTy.progress_pure h

/-- Pin: computations reachable from a closed typed one are answers or step. -/
theorem final_or_step_pin {c c' : Comp Op} {C : CTy Op} (h : HasCTy sig [] c C)
    (hr : Relation.ReflTransGen Step c c') : c'.Answer ∨ ∃ c'', Step c' c'' :=
  final_or_step h hr

/-- Pin: computations reachable from a closed typed one are not stuck. -/
theorem not_stuck_pin {c c' : Comp Op} {C : CTy Op} (h : HasCTy sig [] c C)
    (hr : Relation.ReflTransGen Step c c') : ¬ (¬ c'.Answer ∧ Relation.Normal Step c') :=
  not_stuck h hr

/-- Pin: terminating closed pure computations return a typed value. -/
theorem ret_of_normal_pure_pin {c c' : Comp Op} {A : VTy Op} (h : HasCTy sig [] c ⟨A, ∅⟩)
    (hr : Relation.ReflTransGen Step c c') (hn : Relation.Normal Step c') :
    ∃ v, c' = .ret v ∧ HasVTy sig [] v A :=
  ret_of_normal_pure h hr hn

end Pins

/-! ### Free-model agreement of the state handler -/

/-- A boolean as a value of the calculus. -/
def bv : Bool → Val StOp
  | true => .tt
  | false => .ff

/-- The state handler at result type `bool`: the same term as at result type `unit`. -/
theorem stH_typed_bool :
    HasVTy stSig [] stH (.hand .bool {.get, .set} (.fn .bool .bool ∅) ∅) := by
  refine .hdl (.ret (.lam (.ret (.var rfl)))) (.cons ?_ (.cons ?_ .nil)) (by decide)
  · exact .ret (.lam (.bind (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))
  · exact .ret (.lam (.bind (.app (.var rfl) .unit) (.app (.var rfl) (.var rfl))))

/-- `do _ ← set b in get ()`. -/
def setGet (b : Bool) : Comp StOp :=
  .bind (.op .set (bv b)) (.op .get .unit)

/-- `do x ← get () in do _ ← (if x then set false else set true) in get ()`. -/
def getFlipGet : Comp StOp :=
  .bind (.op .get .unit) (.bind (.ite (.var 0) (.op .set .ff) (.op .set .tt)) (.op .get .unit))

/-- Run a handled program from the initial state `s`: `do f ← (with stH handle p) in f s`. -/
def runFrom (p : Comp StOp) (s : Bool) : Comp StOp :=
  .bind (.handle stH p) (.app (.var 0) (bv s))

/-- The `set` clause of `stH`. -/
def setClause : Comp StOp :=
  .ret (.lam (.bind (.app (.var 1) .unit) (.app (.var 0) (.var 3))))

/-- The `get` clause of `stH`. -/
def getClause : Comp StOp :=
  .ret (.lam (.bind (.app (.var 1) (.var 0)) (.app (.var 0) (.var 1))))

/-- `do _ ← set b in get ()` as a free state program. -/
def setGetFree (b : Bool) : FreeM.FreeState Bool Bool :=
  (FreeM.lift (FreeM.StateF.set b)).bind fun _ => FreeM.lift FreeM.StateF.get

/-- `do x ← get; (if x then set false else set true); get` as a free state program. -/
def getFlipGetFree : FreeM.FreeState Bool Bool :=
  (FreeM.lift FreeM.StateF.get).bind fun x =>
    (FreeM.lift (FreeM.StateF.set (!x))).bind fun _ => FreeM.lift FreeM.StateF.get

/-- Booleans are values of type `bool`. -/
theorem bv_typed (Γ : List (VTy StOp)) (b : Bool) : HasVTy stSig Γ (bv b) .bool := by
  cases b
  · exact .ff
  · exact .tt

/-- The run of `setGet b` from either state is a typed pure computation of type `bool`. -/
theorem runFrom_setGet_typed (b s : Bool) :
    HasCTy stSig [] (runFrom (setGet b) s) ⟨.bool, ∅⟩ :=
  .bind (.handle stH_typed_bool (.bind (.op (by decide) (bv_typed [] b)) (.op (by decide) .unit)))
    (.app (.var rfl) (bv_typed _ s))

/-- The run of `getFlipGet` from either state is a typed pure computation of type `bool`. -/
theorem runFrom_getFlipGet_typed (s : Bool) :
    HasCTy stSig [] (runFrom getFlipGet s) ⟨.bool, ∅⟩ :=
  .bind (.handle stH_typed_bool (.bind (.op (by decide) .unit)
      (.bind (.ite (.var rfl) (.op (by decide) .ff) (.op (by decide) .tt))
        (.op (by decide) .unit))))
    (.app (.var rfl) (bv_typed _ s))

/-- **Agreement, `set` then `get`.** From either initial state, the handled program steps to
`return b`, and the free state program returns `b` from that state. -/
theorem setGet_agrees (b s : Bool) :
    Relation.ReflTransGen Step (runFrom (setGet b) s) (.ret (bv (FreeM.FreeState.run'
      (setGetFree b) s))) := by
  cases b <;> cases s <;>
  exact .head (.bindCong (.handleOp (E := .bindF .hole (.op StOp.get .unit)) (o := StOp.set)
      (c := setClause) rfl (by decide)))
    (.head .bindRet (.head .appLam (.head (.bindCong .appLam)
      (.head (.bindCong (.handleCong .bindRet))
      (.head (.bindCong (.handleOp (E := .hole) (o := StOp.get) (c := getClause) rfl
        (by decide)))
      (.head .bindRet (.head .appLam (.head (.bindCong .appLam)
      (.head (.bindCong .handleRet) (.head .bindRet (.single .appLam)))))))))))

/-- **Agreement, `get`, flip, `get`.** From either initial state `s`, the handled program steps to
`return (!s)`, and the free state program returns `!s` from `s`. -/
theorem getFlipGet_agrees (s : Bool) :
    Relation.ReflTransGen Step (runFrom getFlipGet s) (.ret (bv (FreeM.FreeState.run'
      getFlipGetFree s))) := by
  cases s
  · exact .head (.bindCong (.handleOp
        (E := .bindF .hole (.bind (.ite (.var 0) (.op StOp.set .ff) (.op StOp.set .tt))
          (.op StOp.get .unit))) (o := StOp.get) (c := getClause) rfl (by decide)))
      (.head .bindRet (.head .appLam (.head (.bindCong .appLam)
        (.head (.bindCong (.handleCong .bindRet))
        (.head (.bindCong (.handleCong (.bindCong .iteFalse)))
        (setGet_agrees true false))))))
  · exact .head (.bindCong (.handleOp
        (E := .bindF .hole (.bind (.ite (.var 0) (.op StOp.set .ff) (.op StOp.set .tt))
          (.op StOp.get .unit))) (o := StOp.get) (c := getClause) rfl (by decide)))
      (.head .bindRet (.head .appLam (.head (.bindCong .appLam)
        (.head (.bindCong (.handleCong .bindRet))
        (.head (.bindCong (.handleCong (.bindCong .iteTrue)))
        (setGet_agrees false true))))))

/-- The free state runs are the folds of the canonical state interpreter. -/
theorem setGetFree_fold (b s : Bool) :
    (FreeM.FreeState.toStateM (setGetFree b)).run s =
      pure (FreeM.FreeState.run (setGetFree b) s) :=
  FreeM.FreeState.run_toStateM _ s

/-- The free state runs are the folds of the canonical state interpreter. -/
theorem getFlipGetFree_fold (s : Bool) :
    (FreeM.FreeState.toStateM getFlipGetFree).run s =
      pure (FreeM.FreeState.run getFlipGetFree s) :=
  FreeM.FreeState.run_toStateM _ s

/-- The values the agreement runs return: the last state written. -/
theorem free_results (b s : Bool) :
    FreeM.FreeState.run' (setGetFree b) s = b ∧ FreeM.FreeState.run' getFlipGetFree s = !s := by
  cases b <;> cases s <;> exact ⟨rfl, rfl⟩

/-! ### The safety theorems on the programs of the basic tests -/

/-- The handled state program of the basic tests returns or steps. -/
theorem handle_flipState_progress :
    (∃ v, Comp.handle stH flipState = .ret v) ∨ ∃ c', Step (.handle stH flipState) c' :=
  HasCTy.progress_pure handle_flipState_typed

/-- The signature of `Tick`: `tick : unit → unit`. -/
def tickSig : Tick → VTy Tick × VTy Tick
  | .tick => (.unit, .unit)

/-- The resuming handler is typed. -/
theorem resume_typed : HasVTy tickSig [] resume (.hand .unit {.tick} .unit ∅) :=
  .hdl (.ret (.var rfl)) (.cons (.app (.var rfl) .unit) .nil) (by decide)

/-- The deep-handling program of the basic tests is a typed pure computation. -/
theorem handle_twice_typed : HasCTy tickSig [] (.handle resume twice) ⟨.unit, ∅⟩ :=
  .handle resume_typed (.bind (.op (by decide) .unit) (.op (by decide) .unit))

/-- The deep-handling program returns or steps, and every computation it reaches is an answer or
steps. -/
theorem handle_twice_safe :
    ((∃ v, Comp.handle resume twice = .ret v) ∨ ∃ c', Step (.handle resume twice) c') ∧
      ∀ c', Relation.ReflTransGen Step (.handle resume twice) c' → c'.Answer ∨ ∃ c'', Step c' c'' :=
  ⟨HasCTy.progress_pure handle_twice_typed, fun _ hr => final_or_step handle_twice_typed hr⟩

/-- The first step of the deep-handling program preserves its type. -/
theorem handle_twice_step_typed :
    HasCTy tickSig [] (.app (.lam (.handle resume (.bind (.ret (.var 0)) (.op .tick .unit))))
      .unit) ⟨.unit, ∅⟩ :=
  HasCTy.preservation handle_twice_typed
    (Step.handleOp (cr := .ret (.var 0)) (cls := [(Tick.tick, .app (.var 0) .unit)])
      (E := .bindF .hole (.op Tick.tick .unit)) (o := Tick.tick) (v := .unit)
      (c := .app (.var 0) .unit) rfl (by decide))

/-- The signature of `Two`: `a, b : unit → bool`. -/
def twoSig : Two → VTy Two × VTy Two
  | .a => (.unit, .bool)
  | .b => (.unit, .bool)

/-- The inner handler of the basic tests handles `a` and forwards `b`. -/
theorem inner_typed : HasVTy twoSig [] inner (.hand .bool {.a, .b} .bool {.b}) :=
  .hdl (.ret (.var rfl)) (.cons (.ret .ff) .nil) (by decide)

/-- The uncaught call of the basic tests lies in its effect set. -/
theorem literal_uncaught_mem : Two.b ∈ ({Two.b} : Finset Two) :=
  HasCTy.mem_of_unhandled (E := .handleF (.ret (.var 0)) [(Two.a, .ret .ff)] .hole)
    (.handle inner_typed (.op (by decide) .unit)) (by decide)

/-! ### Closedness is needed for progress -/

/-- The empty signature. -/
abbrev emptySig : Empty → VTy Empty × VTy Empty := fun o => o.elim

/-- The conditional on the newest variable, `if x then return () else return ()`. -/
abbrev openIte : Comp Empty := .ite (.var 0) (.ret .unit) (.ret .unit)

/-- **An open pure computation that is stuck.** In the context `x : bool`, the conditional on `x`
has type `unit ! ∅`, takes no step and is no answer. -/
theorem openIte_stuck : HasCTy emptySig [.bool] openIte ⟨.unit, ∅⟩ ∧
    Relation.Normal Step openIte ∧ ¬ openIte.Answer := by
  refine ⟨.ite (.var rfl) (.ret .unit) (.ret .unit), ?_, ?_⟩
  · rintro ⟨_, h⟩
    cases h
  · rintro (⟨v, h⟩ | ⟨_, o, _, _, _⟩)
    · cases h
    · exact o.elim

/-- **Progress for pure computations fails in a nonempty context.** -/
example : ¬ ∀ c : Comp Empty, HasCTy emptySig [.bool] c ⟨.unit, ∅⟩ →
    (∃ v, c = .ret v) ∨ ∃ c', Step c c' := by
  intro h
  rcases h openIte openIte_stuck.1 with ⟨v, hv⟩ | hs
  · cases hv
  · exact openIte_stuck.2.1 hs

end SafetyTests

end Cslib.Languages.LambdaCalculus.EffectHandlers
