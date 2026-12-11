/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Size
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg

/-!
# Incrementing and decrementing a binary counter on a work tape

Two one-work-tape machines over `Bool` that add one to, and subtract one (truncated) from, a natural
number `v` stored on the work tape in binary, least significant bit first, as the word `Nat.bits v`
(no trailing `false`; the number `0` is the blank tape). Both start and end with the work head on
cell `0`; the input head never moves and nothing is output.

* `incTM` propagates a carry: over `true` it writes `false` and moves right; on `false` or the
  blank after the word it writes `true` and rewinds.
* `decTM` propagates a borrow: on the blank tape (`v = 0`) it halts at once; over `false` it writes
  `true` and moves right; on `true` it writes `false`, moves right and checks whether the word has
  ended there, in which case it erases the `false` it just wrote (it would be a trailing `false`);
  then it rewinds.

Rewinding walks left over the word and, on the blank at cell `-1`, steps right and halts.

## Main results

* `Cslib.Complexity.LogReg.TM.exists_runPath_incTM`: the run of `incTM`, from `Nat.bits v` to
  `Nat.bits (v + 1)`, with the work head in the window of radius `Nat.size (v + 1) + 1`.
* `Cslib.Complexity.LogReg.TM.exists_runPath_decTM`: the run of `decTM`, from `Nat.bits v` to
  `Nat.bits (v - 1)`, with the work head in the window of radius `Nat.size v + 1`.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg.TM

open Turing Turing.MultiTapeTM

/-- Closes the head-position goals of single steps: linear integer arithmetic after evaluating the
casts of the head moves `-1, 0, 1 : SignType`. -/
local macro "pos_arith" : tactic =>
  `(tactic| (simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero] <;> omega))

/-! ### Runs of one-tape machines with bounded head positions -/

section Reaches

variable {S : Type*} {tm : MultiTapeTM 1 Bool S} {input : List Bool}

/-- **Bounded runs.** `Reaches tm c c' A`: started at `c`, the machine `tm` reaches `c'` after some
number `n` of steps, and the work head is in `A` at each of the steps `0, …, n`. -/
def Reaches (tm : MultiTapeTM 1 Bool S) (c c' : Cfg 1 Bool S input) (A : Set ℤ) : Prop :=
  ∃ n, tm.runFrom c n = c' ∧ ∀ m ≤ n, (tm.runFrom c m).workTapePos 0 ∈ A

namespace Reaches

variable {c c' : Cfg 1 Bool S input} {A B : Set ℤ}

/-- **The empty run.** A configuration whose work head is in `A` reaches itself within `A`. -/
theorem refl (h : c.workTapePos 0 ∈ A) : Reaches tm c c A :=
  ⟨0, rfl, fun m hm => by rw [Nat.le_zero.mp hm]; exact h⟩

/-- **Enlarging the window.** A run within `A` is a run within every `B ⊇ A`. -/
theorem mono (h : Reaches tm c c' A) (hAB : A ⊆ B) : Reaches tm c c' B :=
  let ⟨n, hn, hA⟩ := h
  ⟨n, hn, fun m hm => hAB (hA m hm)⟩

/-- **One more step in front.** If the work head of `c` is in `A` and the successor of `c` reaches
`c'` within `A`, then `c` reaches `c'` within `A`. -/
theorem step_left (hc : c.workTapePos 0 ∈ A) (h : Reaches tm (tm.step c) c' A) :
    Reaches tm c c' A := by
  obtain ⟨n, hn, hA⟩ := h
  refine ⟨n + 1, ?_, fun m hm => ?_⟩
  · rw [runFrom, Function.iterate_succ_apply]
    exact hn
  · rcases m with _ | m
    · exact hc
    · rw [runFrom, Function.iterate_succ_apply]
      exact hA m (by omega)

/-- **Bounded runs are run paths.** A run from `c` to `c'` within `A` is a run path with head `c`
and last configuration `c'` all of whose configurations have their work head in `A`. -/
theorem exists_runPath (h : Reaches tm c c' A) :
    ∃ p : tm.RunPath input, p.head = c ∧ p.last = c' ∧ ∀ x ∈ p, x.workTapePos 0 ∈ A := by
  obtain ⟨n, hn, hA⟩ := h
  refine ⟨MultiTapeNTM.RunPath.ofDeterministic tm c n, rfl, hn, ?_⟩
  rintro x ⟨i, rfl⟩
  exact hA i (Nat.lt_succ_iff.mp i.isLt)

end Reaches

/-- **One step of a one-tape machine that keeps its input head and outputs nothing.** If in state
`q`, reading `s = t p` on the work tape, `tm` writes `wr`, moves its work head by `d` and enters
`q'`, and the resulting configuration reaches `c'` within `A`, then so does the configuration
before the step, provided its work head `p` is in `A`. -/
theorem reaches_step {ip : Fin (input.length + 2)} {out : List Bool} {q : S}
    {t t' : ℤ → Option Bool} {p p' : ℤ} {s : Option Bool} {wr : Option (Option Bool)}
    {d : SignType} {q' : Option S} {c' : Cfg 1 Bool S input} {A : Set ℤ} (hs : t p = s)
    (htr : ∀ i, tm.tr q i (fun _ => s) = ⟨0, fun _ => (wr, d), none, q'⟩)
    (ht : wr.elim t (Function.update t p) = t') (hp : p + d = p') (hA : p ∈ A)
    (hr : Reaches tm ⟨q', ip, fun _ => t', fun _ => p', out⟩ c' A) :
    Reaches tm ⟨some q, ip, fun _ => t, fun _ => p, out⟩ c' A := by
  have hstep : tm.step (⟨some q, ip, fun _ => t, fun _ => p, out⟩ : Cfg 1 Bool S input) =
      ⟨q', ip, fun _ => t', fun _ => p', out⟩ := by
    subst hs ht hp
    rw [step_of_state rfl]
    change Action.apply (tm.tr q _ (fun _ => t p)) _ = _
    rw [htr]
    cases wr <;> exact Cfg.ext rfl (moveInputPos_zero _) rfl rfl (by simp)
  refine Reaches.step_left hA ?_
  rw [hstep]
  exact hr

/-- **Rewinding.** Let `r` be a state in which `tm` moves its work head left over every symbol,
staying in `r`, and on a blank moves it right and halts. Started in `r` with the tape holding a
word `w` and the head at cell `l - 1` for some `l ≤ |w|`, the machine halts with the head on
cell `0`, the tape unchanged and the head within `[-1, l]` throughout. -/
theorem reaches_rewind {r : S}
    (hsome : ∀ i (b : Bool), tm.tr r i (fun _ => some b) = ⟨0, fun _ => (none, -1), none, some r⟩)
    (hnone : ∀ i, tm.tr r i (fun _ => none) = ⟨0, fun _ => (none, 1), none, none⟩)
    (ip : Fin (input.length + 2)) (out : List Bool) (w : List Bool) :
    ∀ l ≤ w.length, Reaches tm ⟨some r, ip, fun _ => tapeOfList w, fun _ => (l : ℤ) - 1, out⟩
      ⟨none, ip, fun _ => tapeOfList w, fun _ => 0, out⟩ (Set.Icc (-1) (l : ℤ)) := by
  intro l hl
  induction l with
  | zero =>
    have h0 : tapeOfList w (((0 : ℕ) : ℤ) - 1) = none :=
      (tapeOfList_eq_none_iff w _).mpr (Or.inl (by omega))
    exact reaches_step h0 hnone rfl (by pos_arith) (by simp) (Reaches.refl (by simp))
  | succ l ih =>
    have hb : tapeOfList w (((l + 1 : ℕ) : ℤ) - 1) = some (w[l]'(by omega)) := by
      rw [show ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) by omega, tapeOfList_ofNat]
      exact List.getElem?_eq_getElem _
    exact reaches_step hb (fun i => hsome i _) rfl
      (by pos_arith) (by simp only [Set.mem_Icc]; omega)
      ((ih (by omega)).mono (Set.Icc_subset_Icc le_rfl (by omega)))

end Reaches

/-! ### Tapes holding words -/

/-- **Reading the cell after a prefix.** The cell `|pre|` of the tape holding `pre ++ a :: rest`
holds `a`. -/
theorem tapeOfList_append_cons_length (pre : List Bool) (a : Bool) (rest : List Bool) :
    tapeOfList (pre ++ a :: rest) (pre.length : ℤ) = some a := by
  rw [tapeOfList_ofNat, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- **Overwriting the cell after a prefix.** Writing `b` to cell `|pre|` of the tape holding
`pre ++ a :: rest` gives the tape holding `pre ++ b :: rest`. -/
theorem update_tapeOfList_append_cons (pre : List Bool) (a b : Bool) (rest : List Bool) :
    Function.update (tapeOfList (pre ++ a :: rest)) (pre.length : ℤ) (some b) =
      tapeOfList (pre ++ b :: rest) := by
  funext z
  cases z with
  | negSucc n => simp
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) from rfl]
    rcases lt_trichotomy n pre.length with h | rfl | h
    · rw [Function.update_of_ne (by omega), tapeOfList_ofNat, tapeOfList_ofNat,
        List.getElem?_append_left h, List.getElem?_append_left h]
    · rw [Function.update_self, tapeOfList_ofNat, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · rw [Function.update_of_ne (by omega), tapeOfList_ofNat, tapeOfList_ofNat,
        List.getElem?_append_right h.le, List.getElem?_append_right h.le]
      obtain ⟨j, hj⟩ : ∃ j, n - pre.length = j + 1 := ⟨n - pre.length - 1, by omega⟩
      rw [hj]
      rfl

/-- **Erasing the last cell.** Blanking cell `|pre|` of the tape holding `pre ++ [a]` gives the
tape holding `pre`. -/
theorem update_tapeOfList_append_singleton (pre : List Bool) (a : Bool) :
    Function.update (tapeOfList (pre ++ [a])) (pre.length : ℤ) none = tapeOfList pre := by
  rw [tapeOfList_append_single, Function.update_idem, Function.update_eq_self_iff,
    (tapeOfList_eq_none_iff pre _).mpr (Or.inr le_rfl)]

/-! ### Binary digits -/

/-- **Binary digits of an odd number.** `bits (2 m + 1) = true :: bits m`. -/
theorem bits_two_mul_add_one (m : ℕ) : (2 * m + 1).bits = true :: m.bits := by
  simp

/-- **Binary digits of a positive even number.** `bits (2 m) = false :: bits m` for `m ≠ 0`. -/
theorem bits_two_mul (m : ℕ) (hm : m ≠ 0) : (2 * m).bits = false :: m.bits := by
  simpa [Nat.bit_val] using Nat.bits_append_bit m false (fun h => absurd h hm)

/-! ### The incrementer -/

/-- **Control states of the incrementer**: `carry` propagates the carry, `rewind` walks back to the
start of the word. -/
inductive IncState : Type
  | carry
  | rewind
  deriving DecidableEq

instance : Fintype IncState := ⟨{.carry, .rewind}, fun q => by cases q <;> simp⟩

/-- **The incrementer.** In state `carry`, over `true` it writes `false` and moves right; over
`false` or a blank it writes `true`, moves left and enters `rewind`. In state `rewind` it moves left
over symbols and, on a blank, moves right and halts. The input head never moves and nothing is
output. -/
def incTM : MultiTapeTM 1 Bool IncState :=
  ofTr .carry fun q _ work =>
    match q, work 0 with
    | .carry, some true => ⟨0, fun _ => (some (some false), 1), none, some .carry⟩
    | .carry, some false => ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩
    | .carry, none => ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩
    | .rewind, some _ => ⟨0, fun _ => (none, -1), none, some .rewind⟩
    | .rewind, none => ⟨0, fun _ => (none, 1), none, none⟩

namespace Inc

variable {input : List Bool} (ip : Fin (input.length + 2)) (out : List Bool)

/-- **Carrying over `true`.** -/
theorem tr_carry_true (i : Option Bool) :
    incTM.tr .carry i (fun _ => some true) =
      ⟨0, fun _ => (some (some false), 1), none, some .carry⟩ := by
  simp [incTM]

/-- **Absorbing the carry on `false`.** -/
theorem tr_carry_false (i : Option Bool) :
    incTM.tr .carry i (fun _ => some false) =
      ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩ := by
  simp [incTM]

/-- **Absorbing the carry on a blank.** -/
theorem tr_carry_none (i : Option Bool) :
    incTM.tr .carry i (fun _ => none) =
      ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩ := by
  simp [incTM]

/-- **Rewinding over a symbol.** -/
theorem tr_rewind_some (i : Option Bool) (b : Bool) :
    incTM.tr .rewind i (fun _ => some b) = ⟨0, fun _ => (none, -1), none, some .rewind⟩ := by
  simp [incTM]

/-- **Halting on the blank before the word.** -/
theorem tr_rewind_none (i : Option Bool) :
    incTM.tr .rewind i (fun _ => none) = ⟨0, fun _ => (none, 1), none, none⟩ := by
  simp [incTM]

/-- **The carry phase.** Started in `carry` with the tape holding `pre ++ bits v` and the head on
cell `|pre|`, the incrementer halts with the tape holding `pre ++ bits (v + 1)` and the head on
cell `0`, the head staying within `[-1, |pre| + |bits v|]`. -/
theorem reaches_carry (v : ℕ) : ∀ pre : List Bool,
    Reaches incTM
      ⟨some .carry, ip, fun _ => tapeOfList (pre ++ v.bits), fun _ => (pre.length : ℤ), out⟩
      ⟨none, ip, fun _ => tapeOfList (pre ++ (v + 1).bits), fun _ => 0, out⟩
      (Set.Icc (-1) ((pre.length + v.bits.length : ℕ) : ℤ)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro pre
  have hrw := reaches_rewind (tm := incTM) tr_rewind_some tr_rewind_none ip out
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [show (0 : ℕ).bits = [] by simp, List.append_nil, zero_add, Nat.one_bits]
    exact reaches_step ((tapeOfList_eq_none_iff pre _).mpr (Or.inr le_rfl)) tr_carry_none
      (tapeOfList_append_single pre true).symm (by pos_arith)
      (by simp only [Set.mem_Icc]; omega)
      ((hrw (pre ++ [true]) pre.length (by simp)).mono (Set.Icc_subset_Icc le_rfl (by simp)))
  obtain ⟨m, rfl | rfl⟩ : ∃ m, v = 2 * m ∨ v = 2 * m + 1 := ⟨v / 2, by omega⟩
  · have hm : m ≠ 0 := by omega
    rw [bits_two_mul m hm, bits_two_mul_add_one m]
    exact reaches_step (tapeOfList_append_cons_length pre false m.bits) tr_carry_false
      (update_tapeOfList_append_cons pre false true m.bits) (by pos_arith)
      (by simp only [Set.mem_Icc]; omega)
      ((hrw (pre ++ true :: m.bits) pre.length (by simp)).mono
        (Set.Icc_subset_Icc le_rfl (by omega)))
  · have h := ih m (by omega) (pre ++ [false])
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at h
    rw [bits_two_mul_add_one m, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      bits_two_mul (m + 1) (by omega)]
    exact reaches_step (tapeOfList_append_cons_length pre true m.bits) tr_carry_true
      (update_tapeOfList_append_cons pre true false m.bits) (by pos_arith)
      (by simp only [Set.mem_Icc]; omega)
      (h.mono (Set.Icc_subset_Icc le_rfl (by simp only [List.length_cons]; omega)))

end Inc

/-- **The run of the incrementer.** Started in its initial state with the work tape holding
`bits v` and the work head on cell `0`, `incTM` halts with the work tape holding `bits (v + 1)` and
the work head back on cell `0`; the input head `ip` and the output `out` are untouched, and the work
head stays within the window of radius `size (v + 1) + 1`. -/
theorem exists_runPath_incTM {input : List Bool} (ip : Fin (input.length + 2)) (out : List Bool)
    (v : ℕ) :
    ∃ p : incTM.RunPath input,
      p.head = ⟨some incTM.q₀, ip, fun _ => tapeOfList v.bits, fun _ => 0, out⟩ ∧
      p.last = ⟨none, ip, fun _ => tapeOfList (v + 1).bits, fun _ => 0, out⟩ ∧
      ∀ c ∈ p, c.workTapePos 0 ∈ window ((v + 1).size + 1) := by
  have h := Inc.reaches_carry ip out v []
  simp only [List.nil_append, List.length_nil, zero_add, Nat.cast_zero] at h
  obtain ⟨p, h1, h2, h3⟩ := h.exists_runPath
  refine ⟨p, h1, h2, fun c hc => ?_⟩
  have hc' := h3 c hc
  have hs : v.bits.length ≤ (v + 1).size := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size (by omega)
  simp only [Set.mem_Icc] at hc'
  simp only [window, Finset.mem_Icc]
  omega

/-! ### The decrementer -/

/-- **Control states of the decrementer**: `borrow` propagates the borrow, `check` tests whether
the word ended after the last digit written, `erase` blanks that digit, and `rewind` walks back to
the start of the word. -/
inductive DecState : Type
  | borrow
  | check
  | erase
  | rewind
  deriving DecidableEq

instance : Fintype DecState :=
  ⟨{.borrow, .check, .erase, .rewind}, fun q => by cases q <;> simp⟩

/-- **The decrementer.** In state `borrow`, over `false` it writes `true` and moves right; over
`true` it writes `false`, moves right and enters `check`; on a blank it halts. In state `check` it
moves left, entering `rewind` over a symbol and `erase` on a blank. In state `erase` it blanks the
cell, moves left and enters `rewind`. In state `rewind` it moves left over symbols and, on a blank,
moves right and halts. The input head never moves and nothing is output. -/
def decTM : MultiTapeTM 1 Bool DecState :=
  ofTr .borrow fun q _ work =>
    match q, work 0 with
    | .borrow, some false => ⟨0, fun _ => (some (some true), 1), none, some .borrow⟩
    | .borrow, some true => ⟨0, fun _ => (some (some false), 1), none, some .check⟩
    | .borrow, none => ⟨0, fun _ => (none, 0), none, none⟩
    | .check, some _ => ⟨0, fun _ => (none, -1), none, some .rewind⟩
    | .check, none => ⟨0, fun _ => (none, -1), none, some .erase⟩
    | .erase, _ => ⟨0, fun _ => (some none, -1), none, some .rewind⟩
    | .rewind, some _ => ⟨0, fun _ => (none, -1), none, some .rewind⟩
    | .rewind, none => ⟨0, fun _ => (none, 1), none, none⟩

namespace Dec

variable {input : List Bool} (ip : Fin (input.length + 2)) (out : List Bool)

/-- **Borrowing over `false`.** -/
theorem tr_borrow_false (i : Option Bool) :
    decTM.tr .borrow i (fun _ => some false) =
      ⟨0, fun _ => (some (some true), 1), none, some .borrow⟩ := by
  simp [decTM]

/-- **Absorbing the borrow on `true`.** -/
theorem tr_borrow_true (i : Option Bool) :
    decTM.tr .borrow i (fun _ => some true) =
      ⟨0, fun _ => (some (some false), 1), none, some .check⟩ := by
  simp [decTM]

/-- **Halting on the blank tape.** -/
theorem tr_borrow_none (i : Option Bool) :
    decTM.tr .borrow i (fun _ => none) = ⟨0, fun _ => (none, 0), none, none⟩ := by
  simp [decTM]

/-- **The word goes on.** -/
theorem tr_check_some (i : Option Bool) (b : Bool) :
    decTM.tr .check i (fun _ => some b) = ⟨0, fun _ => (none, -1), none, some .rewind⟩ := by
  simp [decTM]

/-- **The word has ended.** -/
theorem tr_check_none (i : Option Bool) :
    decTM.tr .check i (fun _ => none) = ⟨0, fun _ => (none, -1), none, some .erase⟩ := by
  simp [decTM]

/-- **Erasing a trailing `false`.** -/
theorem tr_erase (i s : Option Bool) :
    decTM.tr .erase i (fun _ => s) = ⟨0, fun _ => (some none, -1), none, some .rewind⟩ := by
  simp [decTM]

/-- **Rewinding over a symbol.** -/
theorem tr_rewind_some (i : Option Bool) (b : Bool) :
    decTM.tr .rewind i (fun _ => some b) = ⟨0, fun _ => (none, -1), none, some .rewind⟩ := by
  simp [decTM]

/-- **Halting on the blank before the word.** -/
theorem tr_rewind_none (i : Option Bool) :
    decTM.tr .rewind i (fun _ => none) = ⟨0, fun _ => (none, 1), none, none⟩ := by
  simp [decTM]

/-- **The borrow phase.** For `v > 0`, started in `borrow` with the tape holding `pre ++ bits v`
and the head on cell `|pre|`, the decrementer halts with the tape holding `pre ++ bits (v - 1)`
and the head on cell `0`, the head staying within `[-1, |pre| + |bits v|]`. -/
theorem reaches_borrow (v : ℕ) : 0 < v → ∀ pre : List Bool,
    Reaches decTM
      ⟨some .borrow, ip, fun _ => tapeOfList (pre ++ v.bits), fun _ => (pre.length : ℤ), out⟩
      ⟨none, ip, fun _ => tapeOfList (pre ++ (v - 1).bits), fun _ => 0, out⟩
      (Set.Icc (-1) ((pre.length + v.bits.length : ℕ) : ℤ)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv pre
  have hrw := reaches_rewind (tm := decTM) tr_rewind_some tr_rewind_none ip out
  obtain ⟨m, rfl | rfl⟩ : ∃ m, v = 2 * m ∨ v = 2 * m + 1 := ⟨v / 2, by omega⟩
  · -- `v = 2 m` with `m > 0`: write `true`, continue to the right
    have hm : 0 < m := by omega
    have h := ih m (by omega) hm (pre ++ [true])
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at h
    rw [bits_two_mul m hm.ne', show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
      bits_two_mul_add_one (m - 1)]
    exact reaches_step (tapeOfList_append_cons_length pre false m.bits) tr_borrow_false
      (update_tapeOfList_append_cons pre false true m.bits) (by pos_arith)
      (by simp only [Set.mem_Icc]; omega)
      (h.mono (Set.Icc_subset_Icc le_rfl (by simp only [List.length_cons]; omega)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `v = 1`: write `false`, find the end of the word, erase the `false`, rewind
    rw [bits_two_mul_add_one 0, show 2 * 0 + 1 - 1 = 0 from rfl, show (0 : ℕ).bits = [] by simp,
      List.append_nil]
    have hend : tapeOfList (pre ++ [false]) ((pre.length : ℤ) + 1) = none :=
      (tapeOfList_eq_none_iff _ _).mpr (Or.inr (by simp))
    refine reaches_step (t' := tapeOfList (pre ++ [false])) (p' := (pre.length : ℤ) + 1)
      (tapeOfList_append_cons_length pre true []) tr_borrow_true
      (update_tapeOfList_append_cons pre true false []) (by pos_arith)
      (by simp only [Set.mem_Icc, List.length_cons, List.length_nil]; omega) ?_
    refine reaches_step (t' := tapeOfList (pre ++ [false])) (p' := (pre.length : ℤ)) hend
      tr_check_none rfl (by pos_arith)
      (by simp only [Set.mem_Icc, List.length_cons, List.length_nil]; omega) ?_
    exact reaches_step (tapeOfList_append_cons_length pre false []) (fun i => tr_erase i _)
      (update_tapeOfList_append_singleton pre false) (by pos_arith)
      (by simp only [Set.mem_Icc, List.length_cons, List.length_nil]; omega)
      ((hrw pre pre.length le_rfl).mono (Set.Icc_subset_Icc le_rfl (by simp)))
  · -- `v = 2 m + 1` with `m > 0`: write `false`, the word goes on, rewind
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, m.bits = b :: rest := by
      obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
      · exact ⟨false, k.bits, bits_two_mul k (by omega)⟩
      · exact ⟨true, k.bits, bits_two_mul_add_one k⟩
    rw [bits_two_mul_add_one m, show 2 * m + 1 - 1 = 2 * m by omega, bits_two_mul m hm.ne']
    have hnext : tapeOfList (pre ++ false :: m.bits) ((pre.length : ℤ) + 1) = some b := by
      rw [hbr, show pre ++ false :: b :: rest = (pre ++ [false]) ++ b :: rest by simp,
        show (pre.length : ℤ) + 1 = ((pre ++ [false]).length : ℤ) by simp]
      exact tapeOfList_append_cons_length _ b rest
    refine reaches_step (t' := tapeOfList (pre ++ false :: m.bits)) (p' := (pre.length : ℤ) + 1)
      (tapeOfList_append_cons_length pre true m.bits) tr_borrow_true
      (update_tapeOfList_append_cons pre true false m.bits) (by pos_arith)
      (by simp only [Set.mem_Icc]; omega) ?_
    exact reaches_step hnext (fun i => tr_check_some i b) rfl
      (by pos_arith)
      (by simp only [Set.mem_Icc, List.length_cons]; omega)
      ((hrw (pre ++ false :: m.bits) (pre.length + 1) (by simp)).mono
        (Set.Icc_subset_Icc le_rfl (by simp only [List.length_cons]; omega)))

end Dec

/-- **The run of the decrementer.** Started in its initial state with the work tape holding
`bits v` and the work head on cell `0`, `decTM` halts with the work tape holding `bits (v - 1)`
(truncated subtraction) and the work head back on cell `0`; the input head `ip` and the output
`out` are untouched, and the work head stays within the window of radius `size v + 1`. -/
theorem exists_runPath_decTM {input : List Bool} (ip : Fin (input.length + 2)) (out : List Bool)
    (v : ℕ) :
    ∃ p : decTM.RunPath input,
      p.head = ⟨some decTM.q₀, ip, fun _ => tapeOfList v.bits, fun _ => 0, out⟩ ∧
      p.last = ⟨none, ip, fun _ => tapeOfList (v - 1).bits, fun _ => 0, out⟩ ∧
      ∀ c ∈ p, c.workTapePos 0 ∈ window (v.size + 1) := by
  suffices h : Reaches decTM ⟨some .borrow, ip, fun _ => tapeOfList v.bits, fun _ => 0, out⟩
      ⟨none, ip, fun _ => tapeOfList (v - 1).bits, fun _ => 0, out⟩ (Set.Icc (-1) (v.size : ℤ)) by
    obtain ⟨p, h1, h2, h3⟩ := h.exists_runPath
    refine ⟨p, h1, h2, fun c hc => ?_⟩
    have hc' := h3 c hc
    simp only [Set.mem_Icc] at hc'
    simp only [window, Finset.mem_Icc]
    omega
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [show (0 : ℕ) - 1 = 0 from rfl]
    exact reaches_step (by simp : tapeOfList (Nat.bits 0) 0 = none) Dec.tr_borrow_none rfl
      (by pos_arith) (by simp) (Reaches.refl (by simp))
  · have h := Dec.reaches_borrow ip out v hv []
    simp only [List.nil_append, List.length_nil, zero_add, Nat.cast_zero] at h
    exact h.mono (Set.Icc_subset_Icc le_rfl (by rw [Nat.size_eq_bits_len]))

end Cslib.Complexity.LogReg.TM
