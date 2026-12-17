/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# Multiplication by repeated unary addition on one tape

The outer loop crosses off a tally in the first operand. The inner loop visits each tally
of the second operand, adding one product mark at the right end. It then restores that
operand for reuse. Finally the machine consumes the product marks from left to right,
writing the corresponding bits from cell zero and erasing all work symbols.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Unary multiplier with in-place output.** Symbols $3$, $4$ and $5$ mark spent space, a tally
visited in the current addition, and a product tally, respectively. States $0$ and $3$ select a
summand, states $4$ through $7$ add it, and states $8$ through $12$ compact the result and erase the
work symbols.

Source: Jeff Erickson, *Models of Computation* (Fall 2016), Lecture 6, Exercise 2(b),
printed p. 16 (PDF p. 117), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
which asks for a Turing machine computing $1^n01^m\mapsto1^{mn}$; this machine is defined here.
Symbol $0$ is blank; symbols $1$ and $2$ encode the input bits zero and one, respectively. -/
def unaryMultiplier : Machine where
  extraSymbols := 3
  extraStates := 10
  transition q a := match q.val, a.val with
    | 0, 2 => (3, 3, .right)
    | 0, 1 => (8, 3, .right)
    | 3, 1 => (4, 1, .right)
    | 3, _ => (3, a, .right)
    | 4, 2 => (5, 4, .right)
    | 4, _ => (7, a, .left)
    | 5, 0 => (6, 5, .left)
    | 5, _ => (5, a, .right)
    | 6, 4 => (4, 4, .right)
    | 6, _ => (6, a, .left)
    | 7, 4 => (7, 2, .left)
    | 7, 3 => (0, 3, .right)
    | 7, _ => (7, a, .left)
    | 8, 2 => (8, 3, .right)
    | 8, _ => (9, a, .stay)
    | 9, 5 => (10, 3, .left)
    | 9, 0 => (12, 0, .left)
    | 9, _ => (9, a, .right)
    | 10, 3 => (10, 3, .left)
    | 10, _ => (11, a, .right)
    | 11, 3 => (9, 2, .right)
    | 12, 3 => (12, 0, .left)
    | 12, 0 => (1, 0, .right)
    | 12, _ => (12, a, .left)
    | _, _ => (q, a, .stay)

private abbrev M := unaryMultiplier
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev Q := Fin (M.extraStates + 3)
private abbrev rep (n : ℕ) (a : Sym) := List.replicate n a
private def tape (s : List Sym) (z : ℤ) : Sym := if 0 ≤ z then s[z.toNat]?.getD 0 else 0

private theorem readAt (l r : List Sym) (a : Sym) : tape (l ++ a :: r) l.length = a := by
  simp [tape]

private theorem putAt (l r : List Sym) (a b : Sym) :
    Function.update (tape (l ++ a :: r)) (l.length : ℤ) b = tape (l ++ b :: r) := by
  have update (s : List Sym) (i : ℕ) (hi : i < s.length) :
      Function.update (tape s) (i : ℤ) b = tape (s.set i b) := by
    funext z
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      by_cases he : z = i
      · subst z; simp [tape, hi]
      · simp [tape, Function.update_of_ne (show (z : ℤ) ≠ i by omega), Ne.symm he]
    · simp [tape, hz, Function.update_of_ne (show z ≠ i by omega)]
  simpa [List.set_append_right] using update (l ++ a :: r) l.length (by simp)

private theorem pad (s : List Sym) (n : ℕ) : tape (s ++ rep n 0) = tape s := by
  funext z
  by_cases h : z.toNat < s.length
  · simp [tape, List.getElem?_append_left h]
  · have hn := Nat.le_of_not_gt h
    by_cases inside : z.toNat - s.length < n <;>
      simp [tape, List.getElem?_append_right hn, List.getElem?_eq_none hn, rep, inside]

private theorem padOne (s : List Sym) : tape (s ++ [0]) = tape s := pad s 1

private theorem inputTape (w : List Bool) : tape (w.map (inputSymbol M)) = (initial M w).tape := by
  funext z
  simp only [tape, List.getElem?_map, initial]
  cases w[z.toNat]? <;> rfl

-- A gap splits the word into a reversed left list and a forward right list. The head
-- scans either the first cell on the right (R) or the last cell on the left (L).
private def At (w : List Bool) (q : Q) (h : ℤ) (s : ℤ → Sym) : Prop :=
  ∃ t, run M w t = ⟨q, h, s⟩
private abbrev R (w : List Bool) (q : Q) (l r : List Sym) :=
  At w q l.length (tape (l.reverse ++ r))
private abbrev L (w : List Bool) (q : Q) (l r : List Sym) :=
  At w q ((l.length : ℤ) - 1) (tape (l.reverse ++ r))

private theorem act {w q z s q' a d} (h : At w q z s) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (s z) = (q', a, d)) :
    At w q' (z + d.displacement) (Function.update s z a) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t + 1, ?_⟩
  rw [run, Function.iterate_succ_apply', ← run, ht, step]
  simp [live.1, live.2, tr]

private abbrev Rule (q : Q) (a : Sym) (q' : Q) (b : Sym) (d : Move) :=
  q ≠ 1 ∧ q ≠ 2 ∧ M.transition q a = (q', b, d)

private theorem atGap {w q q' l r a b d} (h : R w q l (a :: r)) (e : Rule q a q' b d) :
    At w q' ((l.length : ℤ) + d.displacement) (tape (l.reverse ++ b :: r)) := by
  have hr := readAt l.reverse r a
  have hw := putAt l.reverse r a b
  simp only [List.length_reverse] at hr hw
  rw [← hw]
  exact act h ⟨e.1, e.2.1⟩ (by rw [hr]; exact e.2.2)

private theorem rr {w q q' l r a b} (h : R w q l (a :: r)) (e : Rule q a q' b .right) :
    R w q' (b :: l) r := by simpa [R, Move.displacement] using atGap h e
private theorem rl {w q q' l r a b} (h : R w q l (a :: r)) (e : Rule q a q' b .left) :
    L w q' l (b :: r) := by
  have shift : (l.length : ℤ) + Move.left.displacement = l.length - 1 := by
    change (l.length : ℤ) + -1 = l.length - 1
    omega
  simpa only [L, shift] using atGap h e
private theorem rs {w q q' l r a b} (h : R w q l (a :: r)) (e : Rule q a q' b .stay) :
    R w q' l (b :: r) := by simpa [R, Move.displacement] using atGap h e
private theorem face {w q l r a} (h : L w q (a :: l) r) : R w q l (a :: r) := by
  simpa [R, L] using h
private theorem lr {w q q' l r a b} (h : L w q (a :: l) r) (e : Rule q a q' b .right) :
    R w q' (b :: l) r := rr (face h) e
private theorem ll {w q q' l r a b} (h : L w q (a :: l) r) (e : Rule q a q' b .left) :
    L w q' l (b :: r) := rl (face h) e

private theorem blankR {w q l} : R w q l [0] ↔ R w q l [] := by
  simp only [R, padOne, List.append_nil]
private theorem exterior {w q q' r} (h : L w q [] r) (e : Rule q 0 q' 0 .right) : R w q' [] r := by
  have old : At w q (-1) (tape r) := by simpa [L] using h
  have hz : tape r (-1) = 0 := by simp [tape]
  have u := act old ⟨e.1, e.2.1⟩ (q' := q') (a := tape r (-1)) (d := .right)
    (by rw [hz]; exact e.2.2)
  simpa [R, Move.displacement] using u

private theorem sweepR {w q l r a b} (n : ℕ) (e : Rule q a q b .right)
    (h : R w q l (rep n a ++ r)) : R w q (rep n b ++ l) r := by
  induction n generalizing l with
  | zero => simpa using h
  | succ n ih =>
    simpa only [List.replicate_succ' (a := b) (n := n), List.append_assoc, List.singleton_append]
      using ih (rr h e)
private theorem sweepL {w q l r a b} (n : ℕ) (e : Rule q a q b .left)
    (h : L w q (rep n a ++ l) r) : L w q l (rep n b ++ r) := by
  induction n generalizing r with
  | zero => simpa using h
  | succ n ih =>
    simpa only [List.replicate_succ' (a := b) (n := n), List.append_assoc, List.singleton_append]
      using ih (ll h e)

-- Blank or product mark, never another input tally: this ends the inner addition.
private theorem turn {w l} (p : ℕ) (h : R w 4 l (rep p 5)) : L w 7 l (rep p 5) := by
  cases p with
  | succ p => exact rl h (by decide : Rule 4 5 7 5 .left)
  | zero =>
    have back := rl (blankR.mpr h) (by decide : Rule 4 0 7 0 .left)
    simpa [L, padOne] using back

private theorem addRow {w l} (n j p : ℕ) (h : R w 4 (rep j 4 ++ l) (rep n 2 ++ rep p 5)) :
    L w 7 l (rep (j + n) 2 ++ rep (p + n) 5) := by
  induction n generalizing j p with
  | zero =>
    simpa using sweepL j (by decide : Rule 7 4 7 2 .left) (turn p (by simpa using h))
  | succ n ih =>
    have mark := rr h (by decide : Rule 4 2 5 4 .right)
    have skip := sweepR n (by decide : Rule 5 2 5 2 .right) mark
    have edge := sweepR p (by decide : Rule 5 5 5 5 .right) (r := []) (by simpa using skip)
    have add := rl (blankR.mpr edge) (by decide : Rule 5 0 6 5 .left)
    have rewind := sweepL p (by decide : Rule 6 5 6 5 .left) add
    have next := lr (sweepL n (by decide : Rule 6 2 6 2 .left) rewind)
      (by decide : Rule 6 4 4 4 .right)
    have row := ih (j + 1) (p + 1) (by
      simpa [rep, List.replicate_succ (a := (4 : Sym)) (n := j),
        List.replicate_succ' (a := (5 : Sym)) (n := p)] using next)
    simpa only [show j + 1 + n = j + (n + 1) by omega, show p + 1 + n = p + (n + 1) by omega]
      using row

-- Compaction leaves the amount of spent space constant as the product moves to the origin.
private theorem pack {w} (p s k : ℕ) (h : R w 9 (rep s 3 ++ rep k 2) (rep p 5)) :
    R w 1 [] (rep (k + p) 2) := by
  induction p generalizing k with
  | zero =>
    have erase := rl (blankR.mpr h) (by decide : Rule 9 0 12 0 .left)
    have back := sweepL s (by decide : Rule 12 3 12 0 .left) erase
    have back' := sweepL k (l := []) (by decide : Rule 12 2 12 2 .left) (by simpa using back)
    have done := exterior back' (by decide : Rule 12 0 1 0 .right)
    simpa [R, ← List.append_assoc, padOne, pad] using done
  | succ p ih =>
    have take := rl h (by decide : Rule 9 5 10 3 .left)
    have go := sweepL s (by decide : Rule 10 3 10 3 .left) take
    have bounce : R w 11 (rep k 2) (rep s 3 ++ 3 :: rep p 5) := by
      cases k with
      | zero => exact exterior go (by decide : Rule 10 0 11 0 .right)
      | succ k => exact lr go (by decide : Rule 10 2 11 2 .right)
    have allocated : R w 11 (rep k 2) (3 :: (rep s 3 ++ rep p 5)) := by
      have rotate : rep s 3 ++ [3] = 3 :: rep s 3 :=
        List.replicate_succ'.symm.trans List.replicate_succ
      have shift := congrArg (· ++ rep p 5) rotate
      simp only [List.append_assoc, List.cons_append] at shift
      rw [← shift]
      exact bounce
    have emit := rr allocated (by decide : Rule 11 3 9 2 .right)
    have next := sweepR s (by decide : Rule 9 3 9 3 .right) emit
    simpa only [show k + 1 + p = k + (p + 1) by omega] using ih (k + 1) next

private theorem startPack {w l} (p : ℕ) (h : R w 8 l (rep p 5)) : R w 9 l (rep p 5) := by
  cases p with
  | zero => exact blankR.mp (rs (blankR.mpr h) (by decide : Rule 8 0 9 0 .stay))
  | succ p => exact rs h (by decide : Rule 8 5 9 5 .stay)

private theorem rows {w} (n m k p : ℕ)
    (h : R w 0 (rep k 3) (rep n 2 ++ 1 :: (rep m 2 ++ rep p 5))) :
    R w 1 [] (rep (p + n * m) 2) := by
  induction n generalizing k p with
  | zero =>
    have endMark := rr h (by decide : Rule 0 1 8 3 .right)
    have space := sweepR m (by decide : Rule 8 2 8 3 .right) endMark
    have ready := startPack p space
    have all := pack p (m + (k + 1)) 0
      (by simpa [List.replicate_add, List.replicate_succ] using ready)
    simpa using all
  | succ n ih =>
    have used := rr h (by decide : Rule 0 2 3 3 .right)
    have sep := sweepR n (by decide : Rule 3 2 3 2 .right) used
    have beginRow := rr sep (by decide : Rule 3 1 4 1 .right)
    have added := addRow m 0 p beginRow
    have rewind := ll (by simpa using added) (by decide : Rule 7 1 7 1 .left)
    have select := lr (sweepL n (by decide : Rule 7 2 7 2 .left) rewind)
      (by decide : Rule 7 3 0 3 .right)
    simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (k + 1) (p + m) select

/-- **Unary multiplication on a blank-padded tape.** For natural numbers $n$ and $m$, start the
machine on $n$ ones, a single zero, and $m$ ones. It halts in the accepting state with the head at
the origin. For each integer position $i$, the cell contains a one if $0 \le i < nm$ and is blank
otherwise. If either block is empty, the entire final tape is blank.

Source: Jeff Erickson, *Models of Computation* (Fall 2016), Lecture 6, Exercise 2(b),
printed p. 16 (PDF p. 117), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
which asks for a Turing machine computing $1^n01^m\mapsto1^{mn}$; the statement above (accepting
state, head at the origin, integer-indexed tape) and its proof are ours, proved here. The result is
compared to the entire initial tape of the unary answer, without any decoding. -/
theorem unaryMultiplier_correct (n m : ℕ) :
    ∃ t, run unaryMultiplier (List.replicate n true ++ false :: List.replicate m true) t =
      {initial unaryMultiplier (List.replicate (n * m) true) with state := 1} := by
  let w := List.replicate n true ++ false :: List.replicate m true
  have start : R w 0 [] (rep n 2 ++ 1 :: rep m 2) := by
    refine ⟨0, ?_⟩
    have ht := inputTape w
    simpa [w, run, inputSymbol, initial] using
      congrArg (fun s => Configuration.mk (M := M) 0 0 s) ht.symm
  obtain ⟨t, ht⟩ := rows n m 0 0 (by simpa using start)
  refine ⟨t, ?_⟩
  have out : tape (rep (n * m) 2) = (initial M (List.replicate (n * m) true)).tape := by
    simpa [inputSymbol] using inputTape (List.replicate (n * m) true)
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at ht
  exact ht.trans (congrArg (fun s => Configuration.mk (M := M) 1 0 s) out)

end CSLibExt.Computability.OneTapeMachine
