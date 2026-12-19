/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Basic

/-! # Halting and stationary rejection in a two-phase deterministic stack machine -/

@[expose] public section

namespace MatchedBlockStack

/-- **Local instructions of the matched-block pushdown machine.**
Use two phases (false: collecting zeros; true: removing markers on ones). An absent tape
letter means end of input. The stack top is either the bottom symbol (false) or a marker
(true). Return the new phase, whether to advance the head, and the replacement for the top,
listed top first. Every forbidden move stays in place and restores the old top. At the end,
a bottom symbol is popped, while a marker causes a stationary loop.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.2, pp. 117–118, displays the two-phase deterministic transition table.
The book writes the top on the right; the replacement lists here put it on the left. -/
def instruction (phase : Bool) (letter : Option Bool) (top : Bool) : Bool × Bool × List Bool :=
  match phase, letter, top with
  | false, some false, g => (false, true, [true,g])
  | _, some true, true => (true, true, [])
  | q, none, false => (q, false, [])
  | q, _, g => (q, false, [g])

/-- **One full step on the phase, remaining word and actual stack.**
Consult the two-phase table on the next bit (or end of input) and the actual top symbol.
Replace the top by the indicated list and discard the current letter only on a right move.
An empty stack is already halted and is kept fixed to allow iteration beyond the halt. The
input and stack lists are both read from their heads.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §§3.5–3.6.2, pp. 114–115 and 117–118, defines the moves and the worked table.
Here the unread suffix encodes the head position and an already halted configuration is fixed. -/
def step : (Bool × List Bool × List Bool) → (Bool × List Bool × List Bool)
  | (q,w,[]) => (q,w,[])
  | (q,w,g::s) =>
    let cmd := instruction q w.head? g
    (cmd.1, if cmd.2.1 then w.tail else w, cmd.2.2 ++ s)

private def stk : ℕ → List Bool
  | 0 => [false]
  | h+1 => true :: stk h

private abbrev live (q : Bool) (h : ℕ) (w : List Bool) := (q,w,stk h)

private theorem evolve (q : Bool) (h : ℕ) (w : List Bool) : step (live q h w) =
    match w, h with
    | [], 0 => (q,[],[])
    | [], d+1 => live q (d+1) []
    | false::s, d => if q then live true d (false::s) else live false (d+1) s
    | true::s, 0 => live q 0 (true::s)
    | true::s, d+1 => live true d s := by
  cases w with
  | nil => cases h <;> cases q <;> rfl
  | cons b s => cases b <;> cases q <;> cases h <;> rfl

private def fits : Bool → ℕ → List Bool → Prop
  | _, h, [] => h = 0
  | q, h, false::s => q = false ∧ fits false (h+1) s
  | _, 0, true::_ => False
  | _, h+1, true::s => fits true h s

private theorem stk_ne (h : ℕ) : stk h ≠ [] := by cases h <;> simp [stk]

private theorem clock (q : Bool) (h : ℕ) (w : List Bool) (k : ℕ) :
    (step^[k] (live q h w)).2.2 = [] ↔ fits q h w ∧ w.length + 1 ≤ k := by
  induction k generalizing q h w with
  | zero => simp [live, stk_ne]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases w with
    | nil =>
      cases h with
      | zero =>
        have he : step (q,[],[]) = (q,[],[]) := rfl
        rw [evolve, Function.iterate_fixed he]
        simp [fits]
      | succ d =>
        have he : step (live q (d+1) []) = live q (d+1) [] := evolve ..
        rw [he, Function.iterate_fixed he]
        simp [fits, stk_ne]
    | cons b w =>
      cases b with
      | false =>
        cases q with
        | false => rw [evolve]; simpa [fits] using ih false (h+1) w
        | true =>
          have he : step (live true h (false::w)) = live true h (false::w) := evolve ..
          rw [he, Function.iterate_fixed he]
          simp [stk_ne, fits]
      | true =>
        cases h with
        | zero =>
          have he : step (live q 0 (true::w)) = live q 0 (true::w) := evolve ..
          rw [he, Function.iterate_fixed he]
          simp [stk, fits]
        | succ d => rw [evolve]; simpa [fits] using ih true d w

private theorem drain (h : ℕ) (w : List Bool) : fits true h w ↔ w = List.replicate h true := by
  induction w generalizing h with
  | nil => cases h <;> simp [fits, List.replicate_succ]
  | cons b w ih => cases b <;> cases h <;> simp [fits, List.replicate_succ, ih]

private theorem collect (h : ℕ) (w : List Bool) : fits false h w ↔
    ∃ n, w = List.replicate n false ++ List.replicate (n+h) true := by
  induction w generalizing h with
  | nil => simp [fits]
  | cons b w ih =>
    cases b with
    | false =>
      change (false = false ∧ fits false (h+1) w) ↔ _
      simp only [true_and, eq_self, ih]
      constructor
      · rintro ⟨n,he⟩
        exact ⟨n+1,by simp [List.replicate_succ, Nat.succ_add, ← Nat.add_assoc, he]⟩
      · rintro ⟨n,he⟩
        cases n with
        | zero => cases h <;> simp [List.replicate_succ] at he
        | succ n => exact ⟨n,by simpa [List.replicate_succ, Nat.succ_add, ← Nat.add_assoc] using he⟩
    | true =>
      cases h with
      | zero =>
        constructor
        · exact False.elim
        · rintro ⟨n,he⟩; cases n <;> simp [List.replicate_succ] at he
      | succ h =>
        change fits true h w ↔ _
        rw [drain]
        constructor
        · rintro rfl
          exact ⟨0,by simp [List.replicate_succ]⟩
        · rintro ⟨n,he⟩
          cases n with
          | zero => simpa [List.replicate_succ] using he
          | succ n => simp [List.replicate_succ] at he

/-- **Exact acceptance clock for the matched-block pushdown table.**
Initialize in the collecting phase on a binary word $w$ with just the bottom symbol. After
$k$ steps the stack is empty if and only if $w=0^n1^n$ for some natural $n$ and $|w|+1\le k$.
So for $w=0^n1^n$ the stack is still nonempty after $|w|$ steps and first becomes empty at
step $|w|+1$. The empty word therefore halts in one step. An unmatched word never empties its stack.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.2, pp. 117–118, gives the complete table for the two equal blocks. The
exact clock, including the terminal blank step, is verified here using its head movements. -/
theorem halt_iff (w : List Bool) (k : ℕ) : (step^[k] (false,w,[false])).2.2 = [] ↔
    (∃ n : ℕ, w = List.replicate n false ++ List.replicate n true) ∧ w.length + 1 ≤ k := by
  simpa only [live, stk, collect, Nat.add_zero] using clock false 0 w k

private theorem settled (q : Bool) (h : ℕ) (w : List Bool) :
    let c := step^[w.length + 1] (live q h w)
    step c = c ∧ (c.2.2 = [] → c.2.1 = []) := by
  induction w generalizing q h with
  | nil => cases h <;> cases q <;> simp [live, stk, step, instruction]
  | cons b w ih =>
    dsimp only [List.length_cons]
    rw [Function.iterate_succ_apply]
    cases b with
    | false =>
      cases q with
      | false => rw [evolve]; exact ih false (h+1)
      | true =>
        have he : step (live true h (false::w)) = live true h (false::w) := evolve ..
        rw [he, Function.iterate_fixed he]
        exact ⟨he,fun hnil => (stk_ne h hnil).elim⟩
    | true =>
      cases h with
      | zero =>
        have he : step (live q 0 (true::w)) = live q 0 (true::w) := evolve ..
        rw [he, Function.iterate_fixed he]
        exact ⟨he,fun hnil => (stk_ne 0 hnil).elim⟩
      | succ d => rw [evolve]; exact ih true d

/-- **Every unmatched input reaches a live stationary configuration.**
Starting with just the bottom stack symbol, after $|w|+1$ steps the two-phase machine is
fixed under every further step. If its stack is empty then all input has been consumed. If
$w$ is not a block of zeros followed by equally many ones, the stack is still nonempty: the
stationary transition models nontermination, not a halting rejection.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.2, p. 118, marks the invalid transitions as stationary loops, including
end-of-input with unmatched markers. The uniform settling time is verified here. -/
theorem settled_run (w : List Bool) :
    let c := step^[w.length + 1] (false,w,[false])
    (∀ j : ℕ, step^[j] c = c) ∧ (c.2.2 = [] → c.2.1 = []) ∧
      ((¬ ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true) → c.2.2 ≠ []) := by
  obtain ⟨fixed,consumed⟩ := settled false 0 w
  exact ⟨Function.iterate_fixed fixed, consumed,
    fun hn hh => hn (((halt_iff w (w.length+1)).mp hh).1)⟩

end MatchedBlockStack
