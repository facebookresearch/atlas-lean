/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# Triplicating a binary word on one tape

Two copying passes use different alphabets for their destinations. The first appends tagged
bits to the input. The second reads that tagged block, removes each tag and appends a plain
bit. A temporary cursor identifies the bit to return to after each trip to the right end.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Two-pass word triplicator.** States `0` and `3` pick source bits for the first and second
passes. The pairs `4,5` and `7,8` carry a bit rightward; `6` and `9` return to the cursor.
State `10` seeks the left edge. Symbols `3,4` mark the cursor and `5,6` tag the middle copy.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 2(a), p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a semi-infinite one-tape machine computing $w \mapsto www$. The two-pass
transition table on an integer-indexed tape is defined here. -/
def wordTriplicator : Machine where
  extraStates := 8
  extraSymbols := 4
  transition q s := match q.val, s.val with
    | 0, 0 => (1, 0, .stay)
    | 0, 1 => (4, 3, .right)
    | 0, 2 => (5, 4, .right)
    | 0, 5 | 0, 6 => (3, s, .stay)
    | 3, 5 => (7, 3, .right)
    | 3, 6 => (8, 4, .right)
    | 3, 1 | 3, 2 => (10, s, .left)
    | 4, 0 => (6, 5, .left)
    | 5, 0 => (6, 6, .left)
    | 7, 0 => (9, 1, .left)
    | 8, 0 => (9, 2, .left)
    | 4, _ | 5, _ | 7, _ | 8, _ => (q, s, .right)
    | 6, 3 => (0, 1, .right)
    | 6, 4 => (0, 2, .right)
    | 9, 3 => (3, 1, .right)
    | 9, 4 => (3, 2, .right)
    | 6, _ | 9, _ => (q, s, .left)
    | 10, 0 => (1, 0, .right)
    | 10, _ => (10, s, .left)
    | _, _ => (q, s, .stay)

private abbrev M := wordTriplicator
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev State := Fin (M.extraStates + 3)
private abbrev Tape := ℤ → Sym
private abbrev bit := inputSymbol M
private def tagged (b : Bool) : Sym := if b then 6 else 5
private def cursor (b : Bool) : Sym := if b then 4 else 3
private def src (second : Bool) := if second then tagged else bit
private def dst (second : Bool) := if second then bit else tagged
private def pick (second : Bool) : State := if second then 3 else 0
private def back (second : Bool) : State := if second then 9 else 6
private def carry (second b : Bool) : State :=
  if second then (if b then 8 else 7) else (if b then 5 else 4)

private def tape (s : List Sym) (z : ℤ) : Sym :=
  if 0 ≤ z then s[z.toNat]?.getD 0 else 0

private theorem scanCell (p r : List Sym) (a : Sym) : tape (p ++ a :: r) p.length = a := by
  simp [tape]

private theorem blankCell (p : List Sym) : tape p p.length = 0 := by simp [tape]

private theorem storeCell (p r : List Sym) (a b : Sym) :
    Function.update (tape (p ++ a :: r)) (p.length : ℤ) b = tape (p ++ b :: r) := by
  have store (s : List Sym) (i : ℕ) (hi : i < s.length) :
      Function.update (tape s) (i : ℤ) b = tape (s.set i b) := by
    funext z
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      by_cases he : z = i
      · subst z; simp [tape, hi]
      · simp [tape, Function.update_of_ne (show (z : ℤ) ≠ i by omega), Ne.symm he]
    · simp [tape, hz, Function.update_of_ne (show z ≠ i by omega)]
  simpa [List.set_append_right] using store (p ++ a :: r) p.length (by simp)

private theorem storeEnd (p : List Sym) (b : Sym) :
    Function.update (tape p) (p.length : ℤ) b = tape (p ++ [b]) := by
  have pad : tape (p ++ [0]) = tape p := by
    funext z
    by_cases h : z.toNat < p.length
    · simp [tape, List.getElem?_append_left h]
    · have hn := Nat.le_of_not_gt h
      have zeros : ([0] : List Sym)[z.toNat - p.length]?.getD 0 = 0 := by
        cases z.toNat - p.length <;> rfl
      simp [tape, List.getElem?_append_right hn, List.getElem?_eq_none hn, zeros]
  simpa only [pad] using storeCell p [] 0 b

private theorem tape_bits (w : List Bool) : tape (w.map bit) = (initial M w).tape := by
  funext z
  simp only [tape, List.getElem?_map, initial]
  cases w[z.toNat]? <;> rfl

private def At (w : List Bool) (q : State) (z : ℤ) (τ : Tape) : Prop :=
  ∃ t, run M w t = ⟨q, z, τ⟩

private theorem act {w q z τ q' a d} (h : At w q z τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (τ z) = (q', a, d)) :
    At w q' (z + d.displacement) (Function.update τ z a) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t + 1, ?_⟩
  rw [run, Function.iterate_succ_apply', ← run, ht, step]
  simp [live.1, live.2, tr]

private theorem walk {w q q' z τ d} (h : At w q z τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (τ z) = (q', τ z, d)) : At w q' (z + d.displacement) τ := by
  simpa using act h live tr

private theorem shiftLeft (z : ℤ) : z + Move.left.displacement = z - 1 := by
  change z + -1 = z - 1
  omega

-- Traverse an interval without writing, in either direction. The left scan includes its
-- rightmost cell and can finish at -1 when the interval starts at the origin.
private theorem cross {w q} {p s r : List Sym} (rev : Bool) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : ∀ a ∈ s, M.transition q a = (q, a, if rev then .left else .right))
    (h : At w q (if rev then (p ++ s).length - (1 : ℤ) else p.length) (tape (p ++ s ++ r))) :
    At w q (if rev then (p.length : ℤ) - 1 else (p ++ s).length) (tape (p ++ s ++ r)) := by
  induction s generalizing p with
  | nil => simpa using h
  | cons a s ih =>
    have tail := @ih (p ++ [a]) (fun x hx => tr x (by simp [hx]))
    have atA : tape (p ++ (a :: s) ++ r) p.length = a := by simp [List.append_assoc, scanCell]
    cases rev with
    | false =>
      have old : At w q p.length (tape (p ++ (a :: s) ++ r)) := h
      have hop := walk (d := .right) old live (by rw [atA]; exact tr a (by simp))
      simpa [List.append_assoc] using tail
        (by simpa [Move.displacement, List.append_assoc] using hop)
    | true =>
      have close := tail (by simpa [List.append_assoc] using h)
      have next : At w q p.length (tape (p ++ (a :: s) ++ r)) := by
        simpa [List.append_assoc] using close
      simpa only [shiftLeft, ite_true] using
        walk (d := .left) next live (by rw [atA]; exact tr a (by simp))

private abbrev Clean (s : List Sym) := ∀ a ∈ s, a = 1 ∨ a = 2 ∨ a = 5 ∨ a = 6

private theorem copyBit {w p s} (f b : Bool) (clean : Clean s)
    (h : At w (pick f) p.length (tape (p ++ src f b :: s))) :
    At w (pick f) (p ++ [bit b]).length (tape (p ++ bit b :: (s ++ [dst f b]))) := by
  have start : M.transition (pick f) (src f b) = (carry f b, cursor b, .right) := by
    cases f <;> cases b <;> rfl
  have out := act h (by cases f <;> decide) (by simpa [scanCell] using start)
  let l := p ++ [cursor b]
  have fromCursor : At w (carry f b) l.length (tape (l ++ s ++ [])) := by
    simpa [l, Move.displacement, storeCell, List.append_assoc] using out
  have arrive := cross false (p := l) (s := s) (r := []) (by cases f <;> cases b <;> decide)
    (fun a ha => by rcases clean a ha with rfl | rfl | rfl | rfl <;> cases f <;> cases b <;> rfl)
    fromCursor
  have appendBit : M.transition (carry f b) 0 = (back f, dst f b, .left) := by
    cases f <;> cases b <;> rfl
  have atEnd : At w (carry f b) (l ++ s).length (tape (l ++ s)) := by simpa using arrive
  have put := act (q' := back f) (a := dst f b) (d := .left) atEnd
    (by cases f <;> cases b <;> decide) (by simpa only [blankCell] using appendBit)
  have ret := cross true (p := l) (s := s) (r := [dst f b]) (by cases f <;> decide)
    (fun a ha => by rcases clean a ha with rfl | rfl | rfl | rfl <;> cases f <;> rfl)
    (by simpa only [shiftLeft, storeEnd, ite_true] using put : At w (back f) _ _)
  have atCursor : At w (back f) p.length (tape (p ++ cursor b :: (s ++ [dst f b]))) := by
    simpa [l, List.append_assoc] using ret
  have restore : M.transition (back f) (cursor b) = (pick f, bit b, .right) := by
    cases f <;> cases b <;> rfl
  simpa [Move.displacement, storeCell] using
    act atCursor (by cases f <;> decide) (by simpa [scanCell] using restore)

private theorem cleanSrc (f : Bool) (b : Bool) :
    src f b = 1 ∨ src f b = 2 ∨ src f b = 5 ∨ src f b = 6 := by cases f <;> cases b <;> decide

private theorem pass {w} (f : Bool) (x : List Bool) {p r : List Sym} (hr : Clean r)
    (h : At w (pick f) p.length (tape (p ++ (x.map (src f) ++ r)))) :
    At w (pick f) (p ++ x.map bit).length (tape (p ++ x.map bit ++ (r ++ x.map (dst f)))) := by
  induction x generalizing p r with
  | nil => simpa using h
  | cons b x ih =>
    have clean : Clean (x.map (src f) ++ r) := by
      intro a ha
      rcases List.mem_append.mp ha with hs | hs
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
        exact cleanSrc f c
      · exact hr a hs
    have next := copyBit f b clean h
    have hr' : Clean (r ++ [dst f b]) := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hr a ha
      · obtain rfl := List.mem_singleton.mp ha
        cases f <;> cases b <;> decide
    simpa [List.append_assoc, add_assoc] using ih (p := p ++ [bit b]) hr'
      (by simpa [List.append_assoc] using next)

/-- **A single tape suffices for three ordered copies.** For every binary input, a finite run
reaches the accepting state with the head at the origin. Its entire tape then agrees with the
initial tape for `w ++ w ++ w`, so every cell outside the three copies is blank.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 2(a), p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks to triplicate a binary word, not for a particular table or cleanup proof. The
exact final tape, accepting state and return to the origin for this machine are proved here. -/
theorem wordTriplicator_correct (w : List Bool) :
    ∃ t, run wordTriplicator w t = {initial wordTriplicator (w ++ w ++ w) with state := 1} := by
  have start : At w 0 0 (tape (w.map bit)) := ⟨0, by simp [run, initial, tape_bits]⟩
  cases w with
  | nil =>
    obtain ⟨t, ht⟩ := walk (d := .stay) (q' := 1) start (by decide) (by rfl)
    exact ⟨t, by rw [ht, tape_bits]; rfl⟩
  | cons b s =>
    let w := b :: s
    let u := w.map bit
    have first := pass (w := w) false w (p := []) (r := []) (by simp [Clean])
      (by simpa [w, src, pick] using start)
    have boundary : At w 0 u.length (tape (u ++ tagged b :: s.map tagged)) := by
      simpa [u, w, pick, dst] using first
    have switch : M.transition 0 (tagged b) = (3, tagged b, .stay) := by cases b <;> rfl
    have changePass := walk boundary (by decide) (by rw [scanCell]; exact switch)
    have second := pass (w := w) true w (p := u) (r := []) (by simp [Clean])
      (by simpa [w, pick, src, Move.displacement] using changePass)
    have boundary' : At w 3 (u ++ u).length (tape ((u ++ u) ++ bit b :: s.map bit)) := by
      simpa [u, w, dst, pick] using second
    have turn : M.transition 3 (bit b) = (10, bit b, .left) := by cases b <;> rfl
    have home := walk boundary' (by decide) (by rw [scanCell]; exact turn)
    have leftEdge := cross (w := w) (q := 10) true (p := []) (s := u ++ u) (r := u) (by decide)
      (by
        intro a ha
        have ha' : a ∈ w.map bit := by simpa only [u, List.mem_append, or_self] using ha
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha'
        cases c <;> rfl)
      (by simpa only [List.nil_append, shiftLeft, ite_true, u, w, List.map_cons] using home)
    have endTape : At w 10 (-1) (tape ((w ++ w ++ w).map bit)) := by simpa [u] using leftEdge
    have accept := walk (q' := 1) (d := .right) endTape (by decide) (by rfl)
    obtain ⟨t, ht⟩ := accept
    refine ⟨t, ?_⟩
    rw [ht, tape_bits]
    rfl

end CSLibExt.Computability.OneTapeMachine
