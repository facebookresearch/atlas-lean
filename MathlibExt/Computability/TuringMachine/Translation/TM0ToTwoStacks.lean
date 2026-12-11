/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

/-!
# Compiling a finite one-tape machine to two stacks

The source is Mathlib's Post machine (`TM0`), the target its bundled finite stack machine
(`FinTM2`) with stack indices `Bool`. The target holds the scanned cell and source state
in finite control. A write needs no stack access; a move pushes the old cell on one side,
then pops the new cell from the other. Each target step changes at most one stack.
-/

@[expose] public section

namespace Turing.TM0ToTwoStacks

open StateTransition Relation

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

/-- **Control phases for the stack simulator.** Three labels load the input. An edit carries
a pending write; a shift and its fetch carry the new source state and movement direction.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 4, p. 17 (PDF p. 118),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question asks for simulation of a standard machine using two protected stacks. These
loading, editing and fetching labels for the TM0-to-FinTM2 compiler are defined here. -/
inductive Label (Γ Q : Type) where
  | transfer | deposit | first
  | edit (q : Q) (a : Γ)
  | shift (q : Q) (right : Bool)
  | fetch (q : Q) (right : Bool)
  deriving Fintype

private abbrev Reg (Γ Q : Type) := Q × Option Γ
private abbrev C (Γ Q : Type) := TM2.Cfg (fun _ : Bool => Γ) (Label Γ Q) (Reg Γ Q)

/-- **Dispatch from the scanned cell.** The pending label records the next tape action, or is
absent precisely when the source table stops on the current register contents.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 4, p. 17 (PDF p. 118),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question asks for a two-stack simulator preserving acceptance and rejection. The register
dispatch on a scanned symbol and the terminal-label convention are defined here. -/
def ready (M : TM0.Machine Γ Q) (v : Q × Option Γ) : Option (Label Γ Q) :=
  (M v.1 (v.2.getD default)).map fun (q, cmd) => match cmd with
    | .write b => .edit q b
    | .move .left => .shift q false
    | .move .right => .shift q true

/-- **Stack-free dispatch instruction.** Branch on the pending label using only the register,
without peeking at or changing either stack.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 4, p. 17 (PDF p. 118),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a simulation with two protected stacks. This register-only instruction
implementing dispatch in FinTM2 is defined here. -/
def dispatch (M : TM0.Machine Γ Q) : TM2.Stmt (fun _ : Bool => Γ) (Label Γ Q) (Q × Option Γ) :=
  .branch (fun v => (ready M v).isSome) (.goto fun v => (ready M v).getD .transfer) .halt

/-- **One primitive stack edit per label at most.** The loader reverses the supplied stack;
subsequent labels either write a register or touch one stack top before the next jump or halt.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 4, p. 17 (PDF p. 118),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a two-stack simulation preserving verdicts. The organization into labels
with at most one primitive stack edit is a property of the compiler defined here. -/
def program (M : TM0.Machine Γ Q) : Label Γ Q →
    TM2.Stmt (fun _ : Bool => Γ) (Label Γ Q) (Q × Option Γ)
  | .transfer => .pop false (fun v x => (v.1, x))
      (.goto fun v => if v.2.isSome then .deposit else .first)
  | .deposit => .push true (fun v => v.2.getD default) (.goto fun _ => .transfer)
  | .first => .pop true (fun v x => (v.1, x)) (dispatch M)
  | .edit q b => .load (fun _ => (q, some b)) (dispatch M)
  | .shift q right => .push (!right) (fun v => v.2.getD default) (.goto fun _ => .fetch q right)
  | .fetch q right => .pop right (fun _ x => (q, x)) (dispatch M)

/-- **Two stacks suffice for tape execution.** For a TM0 machine with a finite alphabet and a finite
set of states, this finite TM2 program compiles its transition table. Its stack alphabet is the
source alphabet on both sides. During simulation stack `false` represents the left of the head and
`true` the right, nearest cell on top. An empty pop supplies the source blank without removing a
bottom marker. The register retains the source control state.

Source: Jeff Erickson, *Models of Computation* (Fall 2016), Lecture 6, Exercise 4,
printed p. 17 (PDF p. 118), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a simulation by two protected stacks; this compiler and its register
encoding are constructed here. We represent the protected bottom by the empty list; a stored blank
is distinct from bottom. -/
abbrev twoStackSimulator [Fintype Γ] [Fintype Q] (M : TM0.Machine Γ Q) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Γ
  Λ := Label Γ Q
  main := .transfer
  σ := Q × Option Γ
  initialState := (default, none)
  m := program M

private def sides (l r : List Γ) : Bool → List Γ
  | false => l
  | true => r

omit [Inhabited Γ] in
private theorem setL (l r x : List Γ) : Function.update (sides l r) false x = sides x r := by
  funext k; cases k <;> rfl

omit [Inhabited Γ] in
private theorem setR (l r x : List Γ) : Function.update (sides l r) true x = sides l x := by
  funext k; cases k <;> rfl

private def frame (label : Option (Label Γ Q)) (v : Reg Γ Q) (l r : List Γ) : C Γ Q :=
  ⟨label, v, sides l r⟩

private def view (q : Q) (a : Option Γ) (l r : List Γ) : TM0.Cfg Γ Q :=
  ⟨q, a.getD default, ListBlank.mk l, ListBlank.mk r⟩

/-- **Reading a stopped simulation.** Recover the source state, scanned cell and both tape halves
from the register and the two stacks. Extra blanks at the far end of a stack do not affect this
head-relative tape.

Source: Jeff Erickson, *Models of Computation* (Fall 2016), Lecture 6, Exercise 4,
printed p. 17 (PDF p. 118), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise does not define a readback; it is defined here. The readback is an observation of
configurations, not an operation available to the program. -/
def readback [Fintype Γ] [Fintype Q] (M : TM0.Machine Γ Q) (d : (twoStackSimulator M).Cfg) :
    TM0.Cfg Γ Q :=
  ⟨d.var.1, d.var.2.getD default, ListBlank.mk (d.stk false), ListBlank.mk (d.stk true)⟩

private def aligned (M : TM0.Machine Γ Q) (q : Q) (a : Option Γ) (l r : List Γ) : C Γ Q :=
  frame (ready M (q, a)) (q, a) l r

private def Matches (M : TM0.Machine Γ Q) (c : TM0.Cfg Γ Q) (d : C Γ Q) : Prop :=
  ∃ q a l r, c = view q a l r ∧ d = aligned M q a l r

private theorem dispatchAux (M : TM0.Machine Γ Q) (v : Reg Γ Q) (s : Bool → List Γ) :
    TM2.stepAux (dispatch M) v s = ⟨ready M v, v, s⟩ := by
  cases h : ready M v <;> simp [dispatch, h]

private theorem stepEdit (M : TM0.Machine Γ Q) (v : Reg Γ Q) (l r : List Γ) (q : Q) (b : Γ) :
    TM2.step (program M) (frame (some (.edit q b)) v l r) = some (aligned M q (some b) l r) := by
  simp [frame, program, dispatchAux, aligned]

private theorem stepLeft (M : TM0.Machine Γ Q) (v : Reg Γ Q) (l r : List Γ) (q : Q) :
    Reaches₁ (TM2.step (program M)) (frame (some (.shift q false)) v l r)
      (aligned M q l.head? l.tail (v.2.getD default :: r)) := by
  apply TransGen.head (b := frame (some (.fetch q false)) v l (v.2.getD default :: r))
  · change TM2.step _ _ = some _; simp [frame, program, setR, sides]
  · apply TransGen.single
    change TM2.step _ _ = some _; simp [frame, program, dispatchAux, aligned, setL, sides]

private theorem stepRight (M : TM0.Machine Γ Q) (v : Reg Γ Q) (l r : List Γ) (q : Q) :
    Reaches₁ (TM2.step (program M)) (frame (some (.shift q true)) v l r)
      (aligned M q r.head? (v.2.getD default :: l) r.tail) := by
  apply TransGen.head (b := frame (some (.fetch q true)) v (v.2.getD default :: l) r)
  · change TM2.step _ _ = some _; simp [frame, program, setL, sides]
  · apply TransGen.single
    change TM2.step _ _ = some _; simp [frame, program, dispatchAux, aligned, setR, sides]

private theorem respects (M : TM0.Machine Γ Q) :
    Respects (TM0.step M) (TM2.step (program M)) (Matches M) := by
  rintro _ _ ⟨q, a, l, r, rfl, rfl⟩
  cases cmd : M q (a.getD default) with
  | none => simp [TM0.step, view, aligned, frame, ready, cmd]
  | some result =>
    simp only [TM0.step, view, cmd, Option.map_some]
    obtain ⟨q', _ | b⟩ := result
    · rename_i d
      cases d with
      | left =>
        refine ⟨_, ⟨q', l.head?, l.tail, a.getD default :: r, ?_, rfl⟩, ?_⟩
        · cases l <;> rfl
        · simpa [aligned, ready, cmd] using stepLeft M (q, a) l r q'
      | right =>
        refine ⟨_, ⟨q', r.head?, a.getD default :: l, r.tail, ?_, rfl⟩, ?_⟩
        · cases r <;> rfl
        · simpa [aligned, ready, cmd] using stepRight M (q, a) l r q'
    · refine ⟨_, ⟨q', some b, l, r, rfl, rfl⟩, ?_⟩
      apply TransGen.single
      simpa [aligned, ready, cmd] using stepEdit M (q, a) l r q' b

-- The initial input stack has the last input letter on top. Transfer one letter at a time
-- to the right stack, then pop once to fill the scanned-cell register (also on empty input).
private theorem loadWord (M : TM0.Machine Γ Q) (l r : List Γ) (a : Option Γ) :
    Reaches (TM2.step (program M)) (frame (some .transfer) (default, a) l r)
      (aligned M default (l.reverse ++ r).head? [] (l.reverse ++ r).tail) := by
  induction l generalizing r a with
  | nil =>
    apply ReflTransGen.head (b := frame (some .first) (default, none) [] r)
    · change TM2.step _ _ = some _; simp [frame, program, setL, sides]
    · apply ReflTransGen.single
      change TM2.step _ _ = some _; simp [frame, program, aligned, dispatchAux, setR, sides]
  | cons x xs ih =>
    apply ReflTransGen.head (b := frame (some .deposit) (default, some x) xs r)
    · change TM2.step _ _ = some _; simp [frame, program, setL, sides]
    apply ReflTransGen.head (b := frame (some .transfer) (default, some x) xs (x :: r))
    · change TM2.step _ _ = some _; simp [frame, program, setR, sides]
    simpa [Reaches] using ih (x :: r) (some x)

variable [Fintype Γ] [Fintype Q]

private theorem initial (M : TM0.Machine Γ Q) (w : List Γ) :
    Reaches (twoStackSimulator M).step (initList (twoStackSimulator M) w.reverse)
      (aligned M default w.head? [] w.tail) := by
  have h := loadWord M w.reverse [] none
  have start : initList (twoStackSimulator M) w.reverse = frame (some .transfer) (default, none)
      w.reverse [] := by
    unfold initList frame
    congr 1
    funext k; cases k <;> rfl
  rw [start]
  change Reaches (TM2.step (program M)) _ _
  simpa only [List.reverse_reverse, List.append_nil] using h

/-- **Two-stack simulation preserves the terminal configuration.** For every input, the compiled
machine and the one-tape machine either both diverge or both halt. In the latter case the
readback gives the exact final source state and tape. Any designation of accepting and rejecting
source states therefore gives the same verdict on both runs.

Source: Jeff Erickson, *Models of Computation* (Fall 2016), Lecture 6, Exercise 4,
printed p. 17 (PDF p. 118), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
Erickson, Lecture 6, Exercise 4 asks for preservation of acceptance and rejection. Equality
after reading back the final state and tape is proved here. The target receives the input in
reverse order, with the last symbol on top for a nonempty word. -/
theorem twoStackSimulator_eval (M : TM0.Machine Γ Q) (w : List Γ) :
    (eval (twoStackSimulator M).step (initList (twoStackSimulator M) w.reverse)).map (readback M) =
      eval (TM0.step M) (TM0.init w) := by
  rw [reaches_eval (initial M w)]
  have h : Matches M (TM0.init w) (aligned M default w.head? [] w.tail) := by
    exact ⟨_, _, _, _, by cases w <;> rfl, rfl⟩
  apply Part.ext
  intro c
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨_, ⟨_, _, _, _, rfl, rfl⟩, hc⟩ := tr_eval_rev (respects M) h hd
    exact hc
  · intro hc
    obtain ⟨d, ⟨_, _, _, _, rfl, rfl⟩, hd⟩ := tr_eval (respects M) h hc
    exact ⟨_, hd, rfl⟩

/-- **Terminal verdicts agree on every input.** Choose any predicate on source states as the
acceptance test. The source halts with that verdict exactly when the stack simulator halts with
its saved source state satisfying the same test; this also applies to a rejection predicate.

Source: Jeff Erickson, *Models of Computation* (Fall 2016), Lecture 6, Exercise 4,
printed p. 17 (PDF p. 118), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
Erickson, Lecture 6, Exercise 4 asks for preservation of acceptance and rejection; preservation
of arbitrary terminal-state predicates is proved here. The test is applied only to a terminal
state, not to intermediate register values. -/
theorem twoStackSimulator_verdict_iff (M : TM0.Machine Γ Q) (w : List Γ) (P : Q → Prop) :
    (∃ d ∈ eval (twoStackSimulator M).step (initList (twoStackSimulator M) w.reverse), P d.var.1) ↔
      ∃ c ∈ eval (TM0.step M) (TM0.init w), P c.q := by
  rw [← twoStackSimulator_eval M w]
  constructor
  · rintro ⟨d, hd, hp⟩
    refine ⟨readback M d, ?_, hp⟩
    rw [Part.mem_map_iff]
    exact ⟨d, hd, rfl⟩
  · rintro ⟨c, hc, hp⟩
    rw [Part.mem_map_iff] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact ⟨d, hd, hp⟩

end Turing.TM0ToTwoStacks
