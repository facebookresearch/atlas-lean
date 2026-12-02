/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ConcurrentHistories
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Prefix-closed sequential object specifications

The language consists of finite sequences of *completed* operation, argument, and result
triples. A machine presents such a language by its finite runs from an initial state. Totality
is a property of one operation of the machine, including at states that are not reachable.
The event-history bridge uses adjacent matching pairs in event order and does not interpret
prefixes ending in a pending invocation as lists of completed operations of the same length.

## References

* M. P. Herlihy and J. M. Wing, [*Linearizability: a correctness condition for concurrent
  objects*](https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf), ACM Transactions
  on Programming Languages and Systems 12(3) (1990), 463–492, §2.1, especially p. 468 and Fig. 3.
-/

@[expose] public section

namespace Cslib.Distributed.Linearizability

open ConcurrentHistories (CompletedOp Event History)

variable {State Op Arg Ret : Type*}

/-- **Prefix-closed sequential specification of one object.** A language of finite lists of
completed operations, each labelled by its operation name, argument and result, such that every
prefix of a legal list is legal. The empty list is legal whenever any list is legal; the empty
language is allowed. The types of names, arguments and results are arbitrary.

Source: M. P. Herlihy and J. M. Wing, *Linearizability: a correctness condition for concurrent
objects*, §2.1, p. 468; prefixes here are taken at completed-operation boundaries. -/
structure SequentialObjectSpec (Op Arg Ret : Type*) where
  /-- The legal completed-operation sequences of this object. -/
  legal : List (Op × Arg × Ret) → Prop
  /-- Truncating a legal sequence after any number of completed operations is legal. -/
  prefix_closed : ∀ {xs ys}, xs <+: ys → legal ys → legal xs

/-- **Total operation.** An operation is total for a labelled transition system when for every
state (not just reachable states) and every argument there are a result and a successor state
related by a transition with that operation, argument and result. Otherwise the operation is
partial. Neither totality of other operations nor determinism is required.

Source: M. P. Herlihy and J. M. Wing, *Linearizability: a correctness condition for concurrent
objects*, §2.1, p. 468 and Fig. 3. -/
def IsTotalOperation (machine : LTS State (Op × Arg × Ret)) (op : Op) : Prop :=
  ∀ s a, ∃ r t, machine.Tr s (op, a, r) t

/-- **Totality and missing transitions.** An operation of a labelled machine is not total if
and only if some state and argument have no transition for any result or successor state. -/
theorem not_isTotalOperation_iff (machine : LTS State (Op × Arg × Ret)) (op : Op) :
    ¬ IsTotalOperation machine op ↔ ∃ s a, ∀ r t, ¬ machine.Tr s (op, a, r) t := by
  simp only [IsTotalOperation, not_forall, not_exists]

/-- **Extend a labelled run by a total operation.** A finite run from `initial` ending in `s`
can be extended by a total operation on any given argument, with some result and successor. -/
theorem IsTotalOperation.extend {machine : LTS State (Op × Arg × Ret)} {op : Op}
    (htotal : IsTotalOperation machine op) (arg : Arg) {initial s : State}
    {xs : List (Op × Arg × Ret)} (hrun : machine.MTr initial xs s) :
    ∃ r t, machine.MTr initial (xs ++ [(op, arg, r)]) t := by
  obtain ⟨r, t, hstep⟩ := htotal s arg
  exact ⟨r, t, hrun.stepR machine hstep⟩

/-- **Sequential specification presented by a machine.** A finite list of operation, argument
and result triples is legal if it labels a run from the given initial state to any state.
The run may be empty. Runs can be truncated, so the language is prefix-closed even for
partial or nondeterministic transition relations. -/
def SequentialObjectSpec.ofMachine (machine : LTS State (Op × Arg × Ret)) (initial : State) :
    SequentialObjectSpec Op Arg Ret where
  legal xs := ∃ t, machine.MTr initial xs t
  prefix_closed := by
    rintro xs _ ⟨suffix, rfl⟩ ⟨t, hrun⟩
    obtain ⟨s, hpre, _⟩ := hrun.split
    exact ⟨s, hpre⟩

/-- **Empty machine history.** The empty list is legal from any initial state of a labelled
machine, with no transition required. -/
theorem SequentialObjectSpec.ofMachine_legal_nil (machine : LTS State (Op × Arg × Ret))
    (initial : State) : (ofMachine machine initial).legal [] :=
  ⟨initial, .refl⟩

/-- **Nonempty machine history.** A list beginning with `label` is legal from `s` exactly when
some `label` transition from `s` reaches a state from which the remaining list is legal. -/
theorem SequentialObjectSpec.ofMachine_legal_cons_iff (machine : LTS State (Op × Arg × Ret))
    (s : State) (label : Op × Arg × Ret) (xs : List (Op × Arg × Ret)) :
    (ofMachine machine s).legal (label :: xs) ↔
      ∃ t, machine.Tr s label t ∧ (ofMachine machine t).legal xs := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨t, ht, hu⟩ := LTS.MTr.cons_iff.mp h
    exact ⟨t, ht, u, hu⟩
  · rintro ⟨t, ht, u, hu⟩
    exact ⟨u, .stepL ht hu⟩

/-- **Object-wise numeric specification.** A family of natural-number-coded single-object
specifications gives a `SeqSpec` by using the indicated object's legal language. -/
def SequentialObjectSpec.toSeqSpec (specs : ℕ → SequentialObjectSpec ℕ ℕ ℕ) : SeqSpec :=
  fun o => (specs o).legal

/-- **Export an adjacent invocation and response.** At adjacent positions `i` and `i+1` of a
finite event history, an invocation and a response with the same process and object give a
completed operation whose export records the exact positions and applies the supplied argument
and result encodings. No assumptions on the other events are needed. -/
theorem exists_completedOp_of_adjacent {H : History} {i p o op term : ℕ}
    {args results : List ℕ} (hi : i + 1 < H.length)
    (hcall : H[i]'(by omega) = (⟨p, o, .invocation op args⟩ : Event))
    (hreply : H[i + 1] = (⟨p, o, .response term results⟩ : Event))
    (encodeArgs : List ℕ → ℕ) (encodeResult : ℕ → List ℕ → ℕ) :
    ∃ a : CompletedOp H, a.toOpRec encodeArgs encodeResult =
      ⟨o, op, encodeArgs args, encodeResult term results, i, i + 1, by omega⟩ := by
  let a : CompletedOp H := ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, by
    refine ⟨Nat.lt_succ_self _, ?_, ?_⟩
    · simp [List.get_eq_getElem, hcall, hreply, Event.Matches, Event.IsInvocation]
    · intro k h₁ h₂
      have h₁' : i < k.val := h₁
      have h₂' : k.val < i + 1 := h₂
      omega⟩
  refine ⟨a, ?_⟩
  have hc := congrArg Event.kind hcall
  have hr := congrArg Event.kind hreply
  simp only at hc hr
  simp only [CompletedOp.toOpRec, List.get_eq_getElem, hcall, OpRec.mk.injEq,
    and_self, and_true, true_and, a]
  split
  next op' args' h =>
    cases hc.symm.trans h
    split
    next term' results' h' =>
      cases hr.symm.trans h'
      simp
    next op' args' h' => cases hr.symm.trans h'
  next term' results' h => cases hc.symm.trans h

/-- **Legality of a complete single-object sequential event history.** Suppose a list of
completed operations of `H` exports to records whose positions, read invocation then response
for each record, are exactly `0, …, H.length - 1`, and every record has object `o`. Then the
records are well formed and respect real time in the given order. Their triples are legal for
the object-wise `SeqSpec` at `o` exactly when they are legal for the specification of `o`.
The position condition excludes omissions, overlaps and pending invocations. -/
theorem SequentialObjectSpec.completeHistory_legal_iff
    (specs : ℕ → SequentialObjectSpec ℕ ℕ ℕ) {H : History} (o : ℕ)
    (ops : List (CompletedOp H)) (encodeArgs : List ℕ → ℕ)
    (encodeResult : ℕ → List ℕ → ℕ)
    (hcover : (ops.map (fun a => a.toOpRec encodeArgs encodeResult)).flatMap
      (fun r => [r.lo, r.hi]) = List.range H.length)
    (hobj : ∀ r ∈ ops.map (fun a => a.toOpRec encodeArgs encodeResult), r.obj = o) :
    let records := ops.map fun a => a.toOpRec encodeArgs encodeResult
    WellFormed records ∧ RespectsRT records ∧
      (toSeqSpec specs o ((proj records o).map fun r => (r.op, r.arg, r.ret)) ↔
        (specs o).legal (records.map fun r => (r.op, r.arg, r.ret))) := by
  dsimp only
  refine ⟨by rw [WellFormed, eventPositions, hcover]; exact List.nodup_range, ?_, ?_⟩
  · have hsorted : ((ops.map fun a => a.toOpRec encodeArgs encodeResult).flatMap
        fun r => [r.lo, r.hi]).Pairwise (· < ·) := by
      rw [hcover]
      exact List.pairwise_lt_range
    unfold RespectsRT
    refine (List.pairwise_flatMap.mp hsorted).2.imp ?_
    intro a b hab
    exact Nat.not_lt_of_ge (hab a.lo (by simp) b.hi (by simp)).le
  · have hf : proj (ops.map fun a => a.toOpRec encodeArgs encodeResult) o =
        ops.map (fun a => a.toOpRec encodeArgs encodeResult) := by
      apply List.filter_eq_self.mpr
      intro r hr
      simp [hobj r hr]
    rw [hf]
    rfl

end Cslib.Distributed.Linearizability
