/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.CountingRegular
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import Mathlib.Computability.DFA

@[expose] public section

set_option autoImplicit false

namespace Cslib.CountingRegularWanted

/-- A nondeterministic machine with one one-way read-only input tape, whose head never moves
left, and one two-way worktape. The unused output tape of CSLib's model emits nothing;
accepting states have no successors. The worktape alphabet is `Option Γ`, with `none` the
blank symbol. -/
structure TapeAcceptor (Γ Q : Type*) extends Turing.MultiTapeNTM 1 Γ Q where
  accept : Set Q
  oneWay : ∀ q i t a, Tr q i t a → a.inputTape ≠ .neg
  noOutput : ∀ q i t a, Tr q i t a → a.output = none
  acceptHalting : ∀ q ∈ accept, ∀ i t a, ¬ Tr q i t a

/-- Primitive pushdown operations. Replacement changes the top symbol without changing
height, and popping or replacing an empty stack is forbidden. -/
inductive StackOp (Γ : Type*) where
  | keep
  | push (symbol : Γ)
  | pop
  | replace (symbol : Γ)

/-- Apply a primitive operation to a stack, whose first element is its top. -/
def StackOp.apply {Γ : Type*} : StackOp Γ → List Γ → Option (List Γ)
  | .keep, s => some s
  | .push a, s => some (a :: s)
  | .pop, [] => none
  | .pop, _ :: s => some s
  | .replace _, [] => none
  | .replace a, _ :: s => some (a :: s)

/-- A pushdown transition optionally advances the read-only input head by one cell. -/
structure PushdownAction (Γ Q : Type*) where
  state : Q
  consume : Bool
  stack : StackOp Γ

/-- A nondeterministic pushdown automaton with empty initial stack and halting accepting
states. Its transitions read the input symbol and the stack top, with `none` denoting an
input boundary or the empty stack, respectively. -/
structure PushdownAcceptor (Γ Q : Type*) where
  initial : Q
  accept : Set Q
  Tr : Q → Option Γ → Option Γ → PushdownAction Γ Q → Prop
  acceptHalting : ∀ q ∈ accept, ∀ i t a, ¬ Tr q i t a

/-- A pushdown configuration on a fixed input. Positions `0` and `w.length + 1` are the
input boundaries, as in CSLib's Turing-machine configurations. -/
structure PushdownCfg (Γ Q : Type*) (w : List Γ) where
  state : Q
  inputPos : Fin (w.length + 2)
  stack : List Γ

/-- A pushdown step applies one allowed stack operation and either stays on the current
input cell or advances right. -/
def PushdownAcceptor.Step {Γ Q : Type*} {w : List Γ} (M : PushdownAcceptor Γ Q)
    (c d : PushdownCfg Γ Q w) : Prop :=
  ∃ a : PushdownAction Γ Q,
    M.Tr c.state (if c.inputPos = 0 then none else w[c.inputPos.val - 1]?)
      c.stack.head? a ∧
    a.stack.apply c.stack = some d.stack ∧ d.state = a.state ∧
    d.inputPos = Turing.moveInputPos c.inputPos (if a.consume then .pos else .zero)

/-- A finite pushdown computation starts on the first input symbol, with an empty stack.
The initial input position is `1`, which is the right boundary for the empty word. -/
def PushdownAcceptor.Computation {Γ Q : Type*} (M : PushdownAcceptor Γ Q) (w : List Γ) :=
  {p : RelSeries {(c, d) : PushdownCfg Γ Q w × PushdownCfg Γ Q w | M.Step c d} //
    p.head = ⟨M.initial, 1, []⟩}

/-- The machine models of the counting-regularity theorem: a tape acceptor (`TapeAcceptor`)
or a pushdown acceptor (`PushdownAcceptor`). -/
inductive Machine (Γ Q : Type*) where
  | turing (M : TapeAcceptor Γ Q)
  | pushdown (M : PushdownAcceptor Γ Q)

/-- Finite computations in the chosen machine model. -/
def Machine.Computation {Γ Q : Type*} : Machine Γ Q → List Γ → Type _
  | .turing M, w => M.toMultiTapeNTM.ComputationPath w
  | .pushdown M, w => M.Computation w

/-- An accepting computation has consumed the entire input and ends in an accepting state.
Halting accepting states exclude continuations and padded copies of accepting computations. -/
def Machine.Accepting {Γ Q : Type*} {w : List Γ} (M : Machine Γ Q) :
    M.Computation w → Prop :=
  match M with
  | .turing T => fun p =>
      p.last.inputPos.val = w.length + 1 ∧ ∃ q ∈ T.accept, p.last.state = some q
  | .pushdown P => fun p =>
      p.val.last.inputPos.val = w.length + 1 ∧ p.val.last.state ∈ P.accept

/-- The language accepted on input letters embedded into the machine's alphabet. -/
def Machine.language {α Γ Q : Type*} (M : Machine Γ Q) (ι : α ↪ Γ) : Language α :=
  {w | ∃ p : M.Computation (w.map ι), M.Accepting p}

/-- Unambiguity means at most one accepting computation for every input word. -/
def Machine.IsUnambiguous {α Γ Q : Type*} (M : Machine Γ Q) (ι : α ↪ Γ) : Prop :=
  ∀ (w : List α) (p q : M.Computation (w.map ι)),
    M.Accepting p → M.Accepting q → p = q

/-- Count changes between nonzero successive movements, ignoring stationary steps. -/
def reversalCount (displacements : List ℤ) : ℕ :=
  let moves := displacements.filter (fun d => d ≠ 0)
  ((moves.zip moves.tail).filter (fun pair => pair.1 ≠ pair.2)).length

/-- Work-head displacements for a Turing computation, or stack-height displacements for a
pushdown computation. Each displacement is `-1`, `0`, or `1`. -/
def Machine.displacements {Γ Q : Type*} {w : List Γ} (M : Machine Γ Q) :
    M.Computation w → List ℤ :=
  match M with
  | .turing _ => fun p =>
      List.ofFn fun i : Fin p.toRunPath.length =>
        (p.toRunPath i.succ).workTapePos 0 - (p.toRunPath i.castSucc).workTapePos 0
  | .pushdown _ => fun p =>
      List.ofFn fun i : Fin p.val.length =>
        ((p.val i.succ).stack.length : ℤ) - ((p.val i.castSucc).stack.length : ℤ)

/-- One fixed reversal bound applies to every finite computation on every input, including
nonaccepting computations. For pushdowns it bounds alternations between pushes and pops. -/
def Machine.IsReversalBounded {α Γ Q : Type*} (M : Machine Γ Q) (ι : α ↪ Γ) : Prop :=
  ∃ r : ℕ, ∀ (w : List α) (p : M.Computation (w.map ι)),
    reversalCount (M.displacements p) ≤ r

/-- Languages of unambiguous nondeterministic machines with one-way read-only input and a
reversal-bounded two-way worktape are strongly counting-regular. This includes unambiguous
reversal-bounded pushdown automata. For each intersection with a regular language, the
regular witness can use exactly one more alphabet symbol than the input language.

Finite input alphabets, work alphabets and state sets are the source's finite-machine
convention. Accepting computations consume the input and halt; no normal-form or running-time
assumption is imposed. Stationary work-head steps and stack replacements do not count as
reversals.

Source: O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of
languages", Theoretical Computer Science 777 (2019), 356–378,
doi:10.1016/j.tcs.2018.11.021; arXiv:1903.03504v1, Section 2 (definitions),
Theorem 6 and Corollary 7 in Section 3. -/
theorem_wanted unambiguous_reversal_bounded_strongly_counting_regular
    {α Γ Q : Type*} [Fintype α] [Finite Γ] [Finite Q]
    (ι : α ↪ Γ) (M : Machine Γ Q)
    (unambiguous : M.IsUnambiguous ι) (reversalBounded : M.IsReversalBounded ι) :
    ∀ R : Language α, R.IsRegular →
      ∃ S : Language (Fin (Fintype.card α + 1)), S.IsRegular ∧
        ∀ n : ℕ, Cslib.Language.countAtLength (M.language ι ⊓ R) n =
          Cslib.Language.countAtLength S n

end Cslib.CountingRegularWanted
