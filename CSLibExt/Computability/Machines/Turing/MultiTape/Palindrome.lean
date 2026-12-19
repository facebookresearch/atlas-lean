/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Mathlib.Data.List.Palindrome

/-!
# Deciding binary palindromes on two tapes in linear time

The machine uses the model's read-only input tape and one work tape, so it has two tapes in the
sense of the textbook. It starts from the model's initial configuration, copies the input to the
work tape, rewinds the input head, and compares the input read forwards with the copy read
backwards. Comparison visits every pair, retaining a mismatch in the control, so the clock does not
depend on where the words differ. The verdict is the single symbol emitted on the output tape when
the machine halts.
-/

@[expose] public section

namespace Turing.MultiTapeTM

private abbrev Q := Fin 4
private def act (m : SignType) (v : Option (Option Bool)) (d : SignType) (o : Option Bool)
    (q : Option Q) : Action 1 Bool Q := ⟨m, fun _ => (v, d), o, q⟩

/-- **Finite control for comparing a binary word with its reversal.**
The table acts on the model's read-only input tape and one two-sided work tape, with bit symbols
and a distinct blank; it reads only the two scanned cells and its current label. Label $0$ copies
the input to the work tape, moving both heads right, until the input head reads the blank after
the word; then both heads step left and the control passes to label $1$. Label $1$ moves the input
head left, leaving the work head in place, until the input head reads the blank before the word;
then the input head steps right and the control passes to label $2$. Labels $2,3$ move the input
head right and the work head left; label $2$ stays when the two scanned bits agree and passes to
$3$ otherwise, and label $3$ stays. When the input head reads the blank after the word, label $2$
emits $\mathrm{true}$ and label $3$ emits $\mathrm{false}$ on the output tape, and the machine
halts.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. The four
control labels, fixed-duration comparison and output-bit verdict specified here belong to this
different transition table. -/
@[no_expose] def palindromeAction (q : Fin 4) (a : Option Bool) (s : Fin 1 → Option Bool) :
    Action 1 Bool (Fin 4) :=
  match q.val, a with
  | 0, some b => act 1 (some (some b)) 1 none (some 0)
  | 0, none => act (-1) none (-1) none (some 1)
  | 1, some _ => act (-1) none 0 none (some 1)
  | 1, none => act 1 none 0 none (some 2)
  | 2, some b => act 1 none (-1) none (some (if s 0 = some b then 2 else 3))
  | 2, none => act 0 none 0 (some true) none
  | _, some _ => act 1 none (-1) none (some 3)
  | _, none => act 0 none 0 (some false) none

/-- **Deterministic two-tape palindrome machine.**
The machine has the model's read-only input tape, one work tape with alphabet $\{0,1\}$ and a
separate blank, and the model's output tape. It starts in label $0$ and uses the four-label
palindrome table.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. This
implementation, with the verdict on the output tape, is defined here, not the book's table. -/
def twoTapePalindrome : MultiTapeTM 1 Bool (Fin 4) := ofTr 0 palindromeAction

private def frame (w : List Bool) (q : Option Q) (p : Fin (w.length + 2)) (y : ℤ)
    (a : ℤ → Option Bool) (out : List Bool) : Cfg 1 Bool Q w :=
  ⟨q, p, fun _ => a, fun _ => y, out⟩
private abbrev At (w : List Bool) (t : ℕ) (q : Option Q) (p : Fin (w.length + 2)) (y : ℤ)
    (a : ℤ → Option Bool) (out : List Bool) :=
  twoTapePalindrome.runFrom (twoTapePalindrome.initCfg w) t = frame w q p y a out

private theorem tick {w : List Bool} {t : ℕ} {q : Q} {p : Fin (w.length + 2)} {y : ℤ}
    {a : ℤ → Option Bool} {out : List Bool} {m : SignType} {v : Option (Option Bool)}
    {d : SignType} {o : Option Bool} {q' : Option Q} (h : At w t (some q) p y a out)
    (tr : palindromeAction q (frame w (some q) p y a out).inputSymbol (fun _ => a y) =
      act m v d o q') :
    At w (t + 1) q' (moveInputPos p m) (y + d.cast) (v.elim a (Function.update a y))
      (out ++ o.toList) := by
  unfold At
  rw [runFrom_succ, h, twoTapePalindrome, Cslib.Turing.MultiTapeTM.step_ofTr]
  change ((palindromeAction q (frame w (some q) p y a out).inputSymbol
    (frame w (some q) p y a out).workTapeSymbols).apply _) = _
  have rd : (frame w (some q) p y a out).workTapeSymbols = fun _ => a y := rfl
  rw [rd, tr]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    cases v <;> rfl
  · rfl
  · rfl

private theorem mv {n : ℕ} (p : Fin (n + 2)) (m : SignType) (r : ℕ) (hr : r < n + 2)
    (h : (p.val : ℤ) + m.cast = r) : moveInputPos p m = ⟨r, hr⟩ := by
  apply Fin.ext
  change (moveInputPos p m).val = r
  have e := val_moveInputPos_eq p m
  rw [h] at e
  omega

private theorem copied (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    At w i (some 0) ⟨i + 1, by omega⟩ i (tapeOfList (w.take i)) [] := by
  induction i with
  | zero =>
    unfold At
    rw [Cslib.Turing.MultiTapeTM.runFrom_zero]
    apply Cfg.ext
    · rfl
    · rfl
    · funext j z
      simp [frame]
    · rfl
    · rfl
  | succ i ih =>
    have lt : i < w.length := by omega
    have sym : (frame w (some 0) ⟨i + 1, by omega⟩ i (tapeOfList (w.take i)) []).inputSymbol =
        some w[i] := inputSymbolInner i (by change i + 1 = 1 + i; omega) lt
    have go := tick (ih (by omega)) (m := 1) (v := some (some w[i])) (d := 1) (o := none)
      (q' := some 0) (by rw [sym]; rfl)
    rw [mv _ _ (i + 2) (by omega) (by simp; omega)] at go
    have put := tapeOfList_append_single (w.take i) w[i]
    rw [List.length_take, Nat.min_eq_left (by omega)] at put
    rw [← List.take_concat_get lt, List.concat_eq_append, put]
    simpa using go

private theorem rewound (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    At w (w.length + 1 + i) (some 1) ⟨w.length - i, by omega⟩ ((w.length : ℤ) - 1)
      (tapeOfList w) [] := by
  induction i with
  | zero =>
    have edge := copied w w.length le_rfl
    simp only [List.take_length] at edge
    have sym : (frame w (some 0) ⟨w.length + 1, by omega⟩ w.length (tapeOfList w) []).inputSymbol =
        none := inputSymbol_eq_none_of_boundary (Or.inr rfl)
    have go := tick edge (m := -1) (v := none) (d := -1) (o := none) (q' := some 1)
      (by rw [sym]; rfl)
    rw [mv _ _ w.length (by omega) (by simp)] at go
    simpa [sub_eq_add_neg] using go
  | succ i ih =>
    have lt : w.length - i - 1 < w.length := by omega
    have sym : (frame w (some 1) ⟨w.length - i, by omega⟩ ((w.length : ℤ) - 1) (tapeOfList w)
        []).inputSymbol = some w[w.length - i - 1] :=
      inputSymbolInner (w.length - i - 1) (by change w.length - i = 1 + _; omega) lt
    have go := tick (ih (by omega)) (m := -1) (v := none) (d := 0) (o := none) (q' := some 1)
      (by rw [sym]; rfl)
    rw [mv _ _ (w.length - (i + 1)) (by omega) (by simp; omega)] at go
    simpa [Nat.add_assoc] using go

private def flag (w : List Bool) (i : ℕ) : Q := if w.take i = w.reverse.take i then 2 else 3

private theorem compared (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    At w (2 * w.length + 2 + i) (some (flag w i)) ⟨i + 1, by omega⟩ ((w.length : ℤ) - 1 - i)
      (tapeOfList w) [] := by
  induction i with
  | zero =>
    have h := rewound w w.length le_rfl
    rw [show (⟨w.length - w.length, by omega⟩ : Fin (w.length + 2)) = ⟨0, by omega⟩ from
      Fin.ext (Nat.sub_self _)] at h
    have sym : (frame w (some 1) ⟨0, by omega⟩ ((w.length : ℤ) - 1) (tapeOfList w)
        []).inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl rfl)
    have go := tick h (m := 1) (v := none) (d := 0) (o := none) (q' := some 2)
      (by rw [sym]; rfl)
    rw [mv _ _ 1 (by omega) (by simp)] at go
    rw [show w.length + 1 + w.length + 1 = 2 * w.length + 2 by omega] at go
    simpa [flag] using go
  | succ i ih =>
    have lt : i < w.length := by omega
    have rev : i < w.reverse.length := by simpa
    have cast : (w.length : ℤ) - 1 - i = ((w.length - 1 - i : ℕ) : ℤ) := by omega
    have cell : tapeOfList w ((w.length : ℤ) - 1 - i) = some w.reverse[i] := by
      rw [cast, tapeOfList_ofNat, List.getElem_reverse, List.getElem?_eq_getElem]
    have sym : (frame w (some (flag w i)) ⟨i + 1, by omega⟩ ((w.length : ℤ) - 1 - i)
        (tapeOfList w) []).inputSymbol = some w[i] :=
      inputSymbolInner i (by change i + 1 = 1 + i; omega) lt
    have same : w.take (i + 1) = w.reverse.take (i + 1) ↔
        w.take i = w.reverse.take i ∧ w[i] = w.reverse[i] := by
      rw [← List.take_concat_get lt, ← List.take_concat_get rev]
      simp only [List.concat_eq_append]
      constructor
      · intro eq
        obtain ⟨p, b⟩ := List.append_inj eq (by simp)
        exact ⟨p, List.cons.inj b |>.1⟩
      · rintro ⟨p, b⟩
        rw [p, b]
    have table (p : Prop) [Decidable p] (b c : Bool) :
        palindromeAction (if p then 2 else 3) (some b) (fun _ => some c) =
          act 1 none (-1) none (some (if p ∧ b = c then 2 else 3)) := by
      by_cases hp : p <;> cases b <;> cases c <;> simp only [hp] <;> rfl
    have go := tick (ih (by omega)) (m := 1) (v := none) (d := -1) (o := none)
      (q' := some (flag w (i + 1))) (by
        rw [sym, cell]
        simp only [flag, same]
        exact table _ _ _)
    rw [mv _ _ (i + 2) (by omega) (by simp; omega)] at go
    have pos : (w.length : ℤ) - 1 - i + (-1 : SignType).cast = w.length - 1 - (i + 1 : ℕ) := by
      simp; omega
    rw [pos] at go
    simpa [Nat.add_assoc] using go

/-- **Exact linear clock and verdict for two-tape palindrome recognition.**
Let $w$ be any word on two letters, of length $n$. Started from the model's initial configuration
on input $w$, the two-tape palindrome machine first halts after exactly $3n+3$ transitions, and
its output tape then holds the single symbol $\mathrm{true}$ if $w$ is a palindrome and
$\mathrm{false}$ otherwise. Both the empty word and odd lengths are included.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider and an $O(n)$ running-time bound. The exact
$3n+3$ first halt, including empty input, is proved here for this table, not stated in the
book. -/
theorem twoTapePalindrome_haltsAt (w : List Bool) :
    twoTapePalindrome.HaltsAt (twoTapePalindrome.initCfg w) (3 * w.length + 3) ∧
      (twoTapePalindrome.runFrom (twoTapePalindrome.initCfg w) (3 * w.length + 3)).output =
        [decide w.Palindrome] := by
  have h := compared w w.length le_rfl
  rw [show 2 * w.length + 2 + w.length = 3 * w.length + 2 by omega] at h
  have sym : (frame w (some (flag w w.length)) ⟨w.length + 1, by omega⟩
      ((w.length : ℤ) - 1 - w.length) (tapeOfList w) []).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (Or.inr rfl)
  have go := tick h (m := 0) (v := none) (d := 0) (o := some (decide w.Palindrome)) (q' := none)
    (by
      rw [sym]
      by_cases pal : w.reverse = w
      · have hp : w.Palindrome := List.Palindrome.iff_reverse_eq.mpr pal
        simp [flag, pal, hp, List.take_of_length_le]
        rfl
      · have hp : ¬ w.Palindrome := fun hp => pal (List.Palindrome.iff_reverse_eq.mp hp)
        have ne : w ≠ w.reverse := fun e => pal e.symm
        simp [flag, ne, hp, List.take_of_length_le]
        rfl)
  refine ⟨⟨congrArg Cfg.state go, ?_⟩, ?_⟩
  · intro s hs halt
    have eq := twoTapePalindrome.runFrom_eq_of_halt (twoTapePalindrome.initCfg w)
      (show s ≤ 3 * w.length + 2 by omega) halt
    have bad := congrArg Cfg.state eq
    rw [halt, h] at bad
    contradiction
  · rw [go]
    rfl

/-- **The two-tape machine decides the binary palindromes.**
Started from the model's initial configuration on any binary word $w$, the two-tape palindrome
machine halts with the one-bit output $[\mathrm{true}]$ if $w$ is a palindrome and
$[\mathrm{false}]$ otherwise.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider; this statement is proved here for this table. -/
theorem twoTapePalindrome_decides :
    Cslib.Turing.MultiTapeTM.Decides twoTapePalindrome {w | w.Palindrome} := by
  intro w
  refine Cslib.Turing.MultiTapeTM.computes_iff_exists_haltsAt.mpr
    ⟨_, (twoTapePalindrome_haltsAt w).1, ?_⟩
  rw [(twoTapePalindrome_haltsAt w).2]
  by_cases hp : w.Palindrome <;> simp [MultiTapeTM.indicator, hp]

/-- **Linear time bound for the two-tape palindrome machine.**
On every input of length $n$, every computation path of the two-tape palindrome machine with at
least $3n+3$ steps ends in a halted configuration.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give an $O(n)$ running-time bound; the explicit bound $3n+3$ is proved here for this
table. -/
theorem twoTapePalindrome_timeBoundedBy :
    Cslib.Turing.MultiTapeTM.TimeBoundedBy twoTapePalindrome (fun n => 3 * n + 3) :=
  fun w => Cslib.Turing.MultiTapeTM.runsInTime_iff_halted.mpr (twoTapePalindrome_haltsAt w).1.1

/-- **Binary palindromes are decidable in linear time.**
The language of binary words that equal their reversal belongs to the deterministic multi-tape
time class $\mathrm{DTIME}(n)$.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §4.2.2, pp. 142–143, and §6.1, p. 198,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give a two-tape palindrome decider with an $O(n)$ running-time bound. -/
theorem palindromes_mem_DTIME :
    {w : List Bool | w.Palindrome} ∈ Cslib.Turing.MultiTapeTM.DTIME (fun n => n) :=
  Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr ⟨3, 3, 1, Fin 4, inferInstance, twoTapePalindrome,
    twoTapePalindrome_decides, twoTapePalindrome_timeBoundedBy, _,
    twoTapePalindrome_timeBoundedBy.spaceBoundedBy⟩

end Turing.MultiTapeTM
