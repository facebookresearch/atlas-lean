/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CellularAutomaton
public import CSLibExt.Computability.OneTapeMachine
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option

/-!
# Reading a Turing machine step in a three-cell window

Marking the scanned symbol with the machine state puts all the data needed for one step
within reach of the old head and its two neighbours. `OneTapeMachine` uses a two-sided
tape; its initial tape is blank outside the input word. States $1$ and $2$ are absorbing,
so the cellular automaton can follow even a halted run. We also give the pointwise rule
with a left endpoint: only the update at zero changes, to retain a head trying to leave.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Definition 8.8, Lemma 8.9 (printed pp. 298–299) and Theorem 8.10 (p. 299),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The book pads a finite row with
unmarked blanks and clamps left moves at zero (Definition 7.1, p. 256).
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

open Cslib.Computability (CellularAutomaton)

/-- **Marked tape alphabet.** A letter records the tape symbol and, only at the head, a state.
The unmarked blank is $(0,\mathrm{none})$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Definition 8.8, printed pp. 297–298,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
abbrev MarkedSymbol (M : Machine) := Fin (M.extraSymbols + 3) × Option (Fin (M.extraStates + 3))

/-- **Read one encoded cell.** At $i$ read the tape symbol, attaching the current state
exactly when $i$ is the head position. This also marks the head of a halted configuration.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Definition 8.8, printed pp. 297–298,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
def markedCell {M : Machine} (c : Configuration M) (i : ℤ) : MarkedSymbol M :=
  (c.tape i, if i = c.head then some c.state else none)

/-- **Which rows encode configurations?** An integer-indexed row comes from a configuration
if and only if exactly one cell carries a state. Its tape symbols can be arbitrary.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Definition 8.8, printed pp. 297–298, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
Here the row extends over the whole integer tape instead of a finite interval. -/
theorem exists_markedCell_eq_iff {M : Machine} (r : ℤ → MarkedSymbol M) :
    (∃ c : Configuration M, markedCell c = r) ↔ ∃! i, (r i).2.isSome := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c.head, by simp [markedCell], ?_⟩
    intro j hj
    by_contra h
    simp [markedCell, h] at hj
  · rintro ⟨i, hi, unique⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hi
    refine ⟨⟨q, i, fun j => (r j).1⟩, ?_⟩
    funext j
    refine Prod.ext rfl ?_
    change (if j = i then some q else none) = (r j).2
    split
    · subst j; exact hq.symm
    · rename_i hj
      cases he : (r j).2 with
      | none => rfl
      | some s => exact (hj (unique j (by simp [he]))).elim

/-- **Effective transition.** For a running head use its transition table. For state $1$ or
$2$ return the same state and symbol with a stay move. -/
def Machine.effectiveTransition (M : Machine) (q : Fin (M.extraStates + 3))
    (s : Fin (M.extraSymbols + 3)) : Fin (M.extraStates + 3) × Fin (M.extraSymbols + 3) × Move :=
  if q = 1 ∨ q = 2 then (q, s, .stay) else M.transition q s

private theorem step_eq_effectiveTransition (M : Machine) (c : Configuration M) :
    step M c = let t := M.effectiveTransition c.state (c.tape c.head)
      { state := t.1, head := c.head + t.2.2.displacement,
        tape := Function.update c.tape c.head t.2.1 } := by
  by_cases h : c.state = 1 ∨ c.state = 2 <;>
    simp [step, Machine.effectiveTransition, h, Move.displacement]

/-- **State sent to a neighbour.** Send the new state if a marked head takes the specified
move; send nothing on any other move or if the letter is unmarked.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Lemma 8.9, printed pp. 298–299, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
def incomingState (M : Machine) (direction : Move) (cell : MarkedSymbol M) :
    Option (Fin (M.extraStates + 3)) :=
  cell.2.bind fun q =>
    let t := M.effectiveTransition q cell.1
    if t.2.2 = direction then some t.1 else none

/-- **Three-cell update.** A marked centre writes and keeps the new state only for a stay
move or a left move against a left endpoint. An unmarked centre keeps its symbol and takes
the state of a head moving into it. On malformed windows a marked centre takes priority,
then an incoming head from the left. A halted head stays unchanged.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Lemma 8.9, printed pp. 298–299, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The extension to windows with conflicting heads is a convention, not part of the lemma. -/
def localStep (M : Machine) (left center right : MarkedSymbol M) (atLeftEnd : Bool := false) :
    MarkedSymbol M :=
  match center.2 with
  | some q =>
    let t := M.effectiveTransition q center.1
    (t.2.1, if t.2.2 = .stay ∨ (atLeftEnd ∧ t.2.2 = .left) then some t.1 else none)
  | none => (center.1, incomingState M .right left <|> incomingState M .left right)

/-- **A Turing step has radius one.** At every $i\in\mathbb Z$, the encoded successor is
obtained from the three old letters at $i-1,i,i+1$ by the same rule. The input row encodes
an actual configuration, so it has exactly one head. There is no boundary at zero, and the
successor of a halted configuration is that configuration itself.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Lemma 8.9, printed pp. 298–299, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
Here the tape is two-sided rather than indexed by the natural numbers. -/
theorem markedCell_step (M : Machine) (c : Configuration M) (i : ℤ) :
    markedCell (step M c) i = localStep M (markedCell c (i - 1)) (markedCell c i)
      (markedCell c (i + 1)) := by
  rw [step_eq_effectiveTransition]
  generalize ht : M.effectiveTransition c.state (c.tape c.head) = t
  obtain ⟨q, a, d⟩ := t
  by_cases hc : i = c.head
  · subst i
    cases d <;> simp [markedCell, localStep, ht, Move.displacement]
  · have hleft : i = c.head + -1 ↔ i + 1 = c.head := by omega
    have hright : i = c.head + 1 ↔ i - 1 = c.head := by omega
    by_cases hl : i - 1 = c.head <;> by_cases hr : i + 1 = c.head
    all_goals first | omega | cases d <;>
      simp [markedCell, localStep, incomingState, hc, hl, hr, ht, Move.displacement, hleft, hright]

/-- **Step with a left endpoint.** Write and update the state as for `step`, but clamp the new
head position to $\max(0,h')$. On nonnegative head positions this makes a left move from zero
stay at zero, without undoing the write. Accept and reject remain absorbing.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§7.1.2, Definition 7.1, printed pp. 255–256, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
We retain the library's absorbing halt states rather than a halt direction. -/
def leftBoundedStep (M : Machine) (c : Configuration M) : Configuration M :=
  let c' := step M c
  { c' with head := max 0 c'.head }

/-- **Radius one on the half-line.** With the head and observed cell at nonnegative positions,
the successor letter again depends only on its three-cell window. At $i=0$ the missing
left neighbour is an unmarked blank and the centre uses the left-end rule. No restriction on
the unused part of the tape is needed; in particular this applies to blank-padded finite words.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Lemma 8.9, printed pp. 298–299, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
We use the clamped head move of Definition 7.1 (p. 256) with absorbing halt states. -/
theorem markedCell_leftBoundedStep (M : Machine) (c : Configuration M) {i : ℤ}
    (hc : 0 ≤ c.head) (hi : 0 ≤ i) :
    markedCell (leftBoundedStep M c) i = localStep M
      (if i = 0 then (0, none) else markedCell c (i - 1))
      (markedCell c i) (markedCell c (i + 1)) (decide (i = 0)) := by
  by_cases h : i = 0
  · subst i
    unfold leftBoundedStep
    rw [step_eq_effectiveTransition]
    generalize ht : M.effectiveTransition c.state (c.tape c.head) = t
    obtain ⟨q, a, d⟩ := t
    by_cases h0 : 0 = c.head <;> by_cases h1 : 1 = c.head
    all_goals first | omega | cases d <;>
      simp [markedCell, localStep, incomingState, h0, h1, ht, Move.displacement] <;> omega
  · have he : (i = max 0 (step M c).head) ↔ i = (step M c).head := by omega
    simpa [markedCell, leftBoundedStep, he, h] using markedCell_step M c i

/-- **Encoded configuration on the line.** At a one-dimensional lattice point $x$, read the
machine cell at its integer coordinate $x_0$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Definition 8.8, printed pp. 297–298, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
Here the encoded tape is two-sided. -/
def encodeRow {M : Machine} (c : Configuration M) :
    CellularAutomaton.Configuration 1 (MarkedSymbol M) := fun x => markedCell c (x 0)

/-- **Cellular automaton for a single tape.** Use the offsets $-1,0,1$, in that order,
and the three-cell update on the machine's finite marked alphabet.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Theorem 8.10, printed p. 299, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
This is the two-sided version with absorbing halt states. -/
def stepAutomaton (M : Machine) : CellularAutomaton 1 (MarkedSymbol M) where
  n := 3
  offsets j _ := (j.val : ℤ) - 1
  offsets_injective := by
    intro a b h
    have e := congrFun h 0
    change (a.val : ℤ) - 1 = (b.val : ℤ) - 1 at e
    apply Fin.ext
    omega
  localRule v := localStep M (v 0) (v 1) (v 2)

/-- **Translation equivariance.** Translating an arbitrary row by $v$ and then updating it
gives the same row as updating and then translating by $v$. The row need not encode a machine.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4, Definition 8.6, printed p. 296, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>,
for the common local rule; equivariance on the full line is proved here. -/
theorem stepAutomaton_translate (M : Machine)
    (r : CellularAutomaton.Configuration 1 (MarkedSymbol M)) (v : Fin 1 → ℤ) :
    (stepAutomaton M).globalTrans (fun x => r (v + x)) =
      fun x => (stepAutomaton M).globalTrans r (v + x) := by
  funext x
  simp only [CellularAutomaton.globalTrans, add_assoc]

/-- **Agreement of whole trajectories.** From any encoded machine configuration, $t$ parallel
updates give the encoding of the configuration after exactly $t$ machine steps, including
$t=0$ and times after halting.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
§8.4.2, Theorem 8.10, printed p. 299, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>,
for one-step simulation on valid configurations. Exact iteration on the full line with
absorbing halt states is proved here. -/
theorem iterate_stepAutomaton_encodeRow (M : Machine) (c : Configuration M) (t : ℕ) :
    (stepAutomaton M).globalTrans^[t] (encodeRow c) = encodeRow ((step M)^[t] c) := by
  have h : Function.Semiconj encodeRow (step M) (stepAutomaton M).globalTrans := by
    intro a
    funext x
    change markedCell (step M a) (x 0) = localStep M (markedCell a (x 0 + (0 - 1)))
      (markedCell a (x 0 + (1 - 1))) (markedCell a (x 0 + (2 - 1)))
    simpa [sub_eq_add_neg] using markedCell_step M a (x 0)
  exact (h.iterate_right t c).symm

end CSLibExt.Computability.OneTapeMachine
