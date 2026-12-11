/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Mathlib.Data.List.Palindrome

/-!
# An exact clock for a two-tape palindrome test

Both data tapes are native read/write work tapes, indexed by `Fin 2`. The model's separate
input and output ports are unused: the initial word is already on the first data tape. After
copying, the machine rewinds the second head, not the first. Comparison visits every pair,
retaining a mismatch in the control, so the clock does not depend on where the words differ.
-/

@[expose] public section

namespace Turing.MultiTapeTM

private abbrev Q := Fin 6
private abbrev Cells := ℤ → Option Bool
private abbrev C := Cfg 2 Bool Q []
private def pair {α : Type} (a b : α) : Fin 2 → α := fun i => if i = 0 then a else b
private def ins (q : Option Q) (x y : SignType) (v : Option (Option Bool) := none) :
    Action 2 Bool Q := ⟨0, pair (none, x) (v, y), none, q⟩

/-- **Finite control for comparing a binary word with its reversal.**
On two independently movable, two-sided data tapes with bit symbols and a distinct blank,
the table reads only the scanned cells and its current label. Label $0$ copies the first tape;
$1$ rewinds the second. Labels $2,3$ compare in opposite directions, remembering whether a
mismatch has occurred. Labels $4,5$ record acceptance and rejection; one further transition
stores the verdict bit under the second head and halts. No input or output port is used.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. The six
control labels, fixed-duration comparison and scratch verdict specified here belong to this
different transition table. -/
@[no_expose] def palindromeAction (q : Fin 6) (s : Fin 2 → Option Bool) : Action 2 Bool (Fin 6) :=
  match q.val, s 0 with
  | 0, some b => ins (some 0) 1 1 (some (some b))
  | 0, none => ins (some 1) (-1) (-1)
  | 1, _ => if (s 1).isSome then ins (some 1) 0 (-1) else ins (some 2) 0 1
  | 2, some b => ins (some (if s 1 = some b then 2 else 3)) (-1) 1
  | 3, some _ => ins (some 3) (-1) 1
  | 2, none => ins (some 4) 0 0
  | 3, none => ins (some 5) 0 0
  | 4, _ => ins none 0 0 (some (some true))
  | _, _ => ins none 0 0 (some (some false))

/-- **Deterministic two-tape palindrome machine.**
The two data tapes have independently moving heads, alphabet $\{0,1\}$ and a separate blank.
The machine starts in copy state $0$ and uses the six-state palindrome table. Its separate
read-only input port is ignored and stationary, and its output port never emits a symbol.
The verdict is supplied by the control and then written on the second data tape.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. The
two-work-tape implementation with unused auxiliary ports is defined here, not the book's
table. -/
def twoTapePalindrome : MultiTapeTM 2 Bool (Fin 6) := ofTr 0 fun q _ => palindromeAction q

/-- **Blank-scratch initialization for a binary palindrome test.**
For a finite bit word $w$, start in control state $0$ with both data heads at coordinate $0$.
Tape $0$ holds $w$ in increasing cell order starting there; its other cells and all of tape $1$
are blank. The auxiliary input and output ports contain empty words. With $w$ empty both heads
therefore scan blanks initially.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. The empty
auxiliary ports and the origin choice for the blank tape are fixed here; the book allows an
arbitrary starting position on its second tape. -/
def palindromeStart (w : List Bool) : Cfg 2 Bool (Fin 6) [] :=
  wordsCfg [] (some 0) (fun i => if i = 0 then w else []) []

private def frame (q : Option Q) (x y : ℤ) (a b : Cells) : C :=
  ⟨q, 1, pair a b, pair x y, []⟩
private abbrev At (w : List Bool) (t : ℕ) (q : Option Q) (x y : ℤ) (a b : Cells) :=
  twoTapePalindrome.runFrom (palindromeStart w) t = frame q x y a b

private theorem tick {w t q x y a b q' dx dy v} (h : At w t (some q) x y a b)
    (tr : palindromeAction q (pair (a x) (b y)) = ins q' dx dy v) :
    At w (t + 1) q' (x + dx.cast) (y + dy.cast) a (v.elim b (Function.update b y)) := by
  unfold At
  rw [runFrom_succ, h, twoTapePalindrome, Cslib.Turing.MultiTapeTM.step_ofTr]
  change ((palindromeAction q (frame (some q) x y a b).workTapeSymbols).apply _) = _
  have rd : (frame (some q) x y a b).workTapeSymbols = pair (a x) (b y) := by
    funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  rw [rd, tr]
  apply Cfg.ext
  · rfl
  · change moveInputPos (n := 0) 1 0 = 1
    exact moveInputPos_zero _
  · funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rfl
    · cases v <;> rfl
  · funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  · rfl

private theorem copied (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    At w i (some 0) i i (tapeOfList w) (tapeOfList (w.take i)) := by
  induction i with
  | zero =>
    unfold At; rw [Cslib.Turing.MultiTapeTM.runFrom_zero]
    apply Cfg.ext
    · rfl
    · rfl
    · funext j; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
    · funext j; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
    · rfl
  | succ i ih =>
    have lt : i < w.length := by omega
    have go := tick (ih (by omega)) (q' := some 0) (dx := 1) (dy := 1) (v := some (some w[i]))
      (by simp [palindromeAction, pair, tapeOfList_ofNat, List.getElem?_eq_getElem lt])
    have put := tapeOfList_append_single (w.take i) w[i]
    rw [List.length_take, Nat.min_eq_left (by omega)] at put
    rw [← List.take_concat_get lt, List.concat_eq_append, put]
    simpa [SignType.cast] using go

private theorem atRewind (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    At w (w.length + 1 + i) (some 1) ((w.length : ℤ) - 1) ((w.length : ℤ) - 1 - i)
      (tapeOfList w) (tapeOfList w) := by
  induction i with
  | zero =>
    have edge := copied w w.length le_rfl
    simp only [List.take_length] at edge
    have go := tick (q' := some 1) (dx := -1) (dy := -1) (v := none) edge (by
      simp [palindromeAction, pair, tapeOfList_ofNat])
    simpa [SignType.cast, sub_eq_add_neg] using go
  | succ i ih =>
    let j := w.length - 1 - i
    have hj : j < w.length := by dsimp [j]; omega
    have cast : (w.length : ℤ) - 1 - i = j := by dsimp [j]; omega
    have cell : tapeOfList w ((w.length : ℤ) - 1 - i) = some w[j] := by
      rw [cast, tapeOfList_ofNat, List.getElem?_eq_getElem hj]
    have go := tick (q' := some 1) (dx := 0) (dy := -1) (v := none) (ih (by omega)) (by
      simp [palindromeAction, pair, cell])
    have pos : (w.length : ℤ) - 1 - i + (-1 : SignType).cast = w.length - 1 - (i + 1 : ℕ) := by
      change _ + -1 = _; omega
    rw [pos] at go
    simpa [Nat.add_assoc] using go

private def flag (w : List Bool) (i : ℕ) : Q := if w.take i = w.reverse.take i then 2 else 3

private theorem compareRun (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    At w (2 * w.length + 2 + i) (some (flag w i)) ((w.length : ℤ) - 1 - i) i
      (tapeOfList w) (tapeOfList w) := by
  induction i with
  | zero =>
    have h := atRewind w w.length le_rfl
    rw [show (w.length : ℤ) - 1 - w.length = -1 by omega] at h
    have go := tick (q' := some 2) (dx := 0) (dy := 1) (v := none) h (by
      simp [palindromeAction, pair, show tapeOfList w (-1) = none from rfl])
    rw [show w.length + 1 + w.length + 1 = 2 * w.length + 2 by omega] at go
    simpa [flag, SignType.cast] using go
  | succ i ih =>
    have lt : i < w.length := by omega
    have rev : i < w.reverse.length := by simpa
    have cast : (w.length : ℤ) - 1 - i = ((w.length - 1 - i : ℕ) : ℤ) := by omega
    have cell : tapeOfList w ((w.length : ℤ) - 1 - i) = some w.reverse[i] := by
      rw [cast, tapeOfList_ofNat, List.getElem_reverse, List.getElem?_eq_getElem]
    have same : w.take (i + 1) = w.reverse.take (i + 1) ↔
        w.take i = w.reverse.take i ∧ w[i] = w.reverse[i] := by
      rw [← List.take_concat_get lt, ← List.take_concat_get rev]
      simp only [List.concat_eq_append]
      constructor
      · intro eq
        obtain ⟨p, b⟩ := List.append_inj eq (by simp)
        exact ⟨p, List.cons.inj b |>.1⟩
      · rintro ⟨p, b⟩; rw [p, b]
    have table (p : Prop) [Decidable p] (b c : Bool) :
        palindromeAction (if p then 2 else 3) (pair (some b) (some c)) =
          ins (some (if p ∧ c = b then 2 else 3)) (-1) 1 := by
      by_cases hp : p <;> cases b <;> cases c <;> simp only [hp] <;> rfl
    have go := tick (q' := some (flag w (i + 1))) (dx := -1) (dy := 1) (v := none)
      (ih (by omega)) (by
        simp only [flag, cell, tapeOfList_ofNat, List.getElem?_eq_getElem lt, same]
        exact table _ _ _)
    have pos : (w.length : ℤ) - 1 - i + (-1 : SignType).cast = w.length - 1 - (i+1 : ℕ) := by
      change _ + -1 = _; omega
    rw [pos] at go
    simpa [SignType.cast, Nat.add_assoc] using go

private def decision (w : List Bool) : Q := if w.reverse = w then 4 else 5
private theorem decided (w : List Bool) :
    At w (3 * w.length + 3) (some (decision w)) (-1) w.length (tapeOfList w) (tapeOfList w) := by
  have ready := compareRun w w.length le_rfl
  rw [show (w.length : ℤ) - 1 - w.length = -1 by omega] at ready
  have go := tick (q' := some (decision w)) (dx := 0) (dy := 0) (v := none) ready (by
    by_cases pal : w.reverse = w <;> simp [flag, decision, palindromeAction, pair, pal, Ne.symm,
      List.take_of_length_le (show w.reverse.length ≤ w.length by simp)] <;> rfl)
  rw [show 2*w.length+2+w.length+1 = 3*w.length+3 by omega] at go
  simpa [SignType.cast] using go

/-- **Exact linear clock and verdict for two-tape palindrome recognition.**
Let $w$ be any word on two letters, of length $n$, on the first data tape, with the second tape
blank and both heads at their origins. After $3n+3$ transitions the finite control is in state
$4$ if $w$ equals its reversal and $5$ otherwise. At exactly $3n+4$ transitions the machine
first halts, having written the Boolean verdict at position $n$ on the second tape. Every clock
tick is a local simultaneous tape transition. Both the empty word and odd lengths are included.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. The exact
$3n+3$ decision clock and $3n+4$ first halt, including empty input, are proved here for this
table, not stated in the book. -/
theorem twoTapePalindrome_exact (w : List Bool) :
    let c := palindromeStart w
    let n := w.length
    (twoTapePalindrome.runFrom c (3 * n + 3)).state = some (if w.reverse = w then 4 else 5) ∧
      twoTapePalindrome.HaltsAt c (3 * n + 4) ∧
      (twoTapePalindrome.runFrom c (3 * n + 4)).workTapes 1 n = some (decide w.Palindrome) := by
  dsimp only
  have h := decided w
  have go := tick (q' := none) (dx := 0) (dy := 0) (v := some (some (decide w.Palindrome))) h (by
    by_cases pal : w.reverse = w <;> simp [decision, pal, List.Palindrome.iff_reverse_eq,
      palindromeAction])
  refine ⟨congrArg Cfg.state h, ⟨congrArg Cfg.state go, ?_⟩, ?_⟩
  · intro s hs halt
    have eq := twoTapePalindrome.runFrom_eq_of_halt (palindromeStart w)
      (show s ≤ 3*w.length+3 by omega) halt
    have bad := congrArg Cfg.state eq
    rw [halt] at bad
    rw [h] at bad
    contradiction
  · rw [go]; simp [frame, pair]

end Turing.MultiTapeTM
