/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.StepCircuit

/-!
# The step circuit computes one step of the evaluator

`Prm.enc` encodes a configuration of the clocked evaluator of a code
(`Cslib.Turing.MultiTapeTM.Code.Config`) as a block of bits; `Prm.Valid` says that the state is
below `N`, the input head is on the input or one cell beyond it, and every work tape is blank at
offsets of absolute value more than `R` from its head. The main result,
`Prm.out_encF`, says that on the block of a valid configuration the output gates of the step
circuit compute the block of the next configuration (`Code.Config.step`).

This file proves the values of the bottom wires: the input symbol (`val_inS`), the table entries
that fire (`val_sit`) and the action signals (`val_sig`), which are those of the first table entry
whose key matches (`exists_first_iff`).
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine

open Cslib.Turing.MultiTapeTM

/-- **The first matching entry of an association list.** For a property $Q$ that fails at the
default $d$: some entry $t$ of $L$ has key $K$, satisfies $Q$ and has no earlier entry with the same
key iff $Q$ holds of the value that $L$ associates with $K$ (or of $d$ if there is none). -/
private theorem exists_first_iff {κ β : Type*} [DecidableEq κ] (L : List (κ × β)) (K : κ) (Q : β →
    Prop)
    (d : β) (hd : ¬ Q d) :
    (∃ t : Fin L.length, Q L[t].2 ∧ L[t].1 = K ∧
      ∀ t' : Fin L.length, t' < t → L[t'].1 ≠ L[t].1) ↔ Q ((L.lookup K).getD d) := by
  induction L with
  | nil =>
    simp only [List.length_nil, List.lookup_nil, Option.getD_none, hd, iff_false]
    rintro ⟨t, -⟩
    exact t.elim0
  | cons p L ih =>
    obtain ⟨K', b⟩ := p
    by_cases hK : K = K'
    · subst hK
      simp only [List.lookup_cons_self, Option.getD_some]
      constructor
      · rintro ⟨t, hQ, hk, hfirst⟩
        cases t using Fin.cases with
        | zero => simpa using hQ
        | succ s =>
          refine absurd ?_ (hfirst 0 (Fin.succ_pos s))
          simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
            List.getElem_cons_succ] at hk ⊢
          exact hk.symm
      · intro hQ
        exact ⟨0, by simpa using hQ, rfl, fun t' h => absurd h (Fin.not_lt_zero t')⟩
    · have hl : List.lookup K ((K', b) :: L) = List.lookup K L := by
        simp only [List.lookup]
        split
        · rename_i h
          exact absurd (beq_iff_eq.1 h) hK
        · rfl
      rw [hl, ← ih]
      constructor
      · rintro ⟨t, hQ, hk, hfirst⟩
        cases t using Fin.cases with
        | zero => exact absurd (by simpa using hk.symm) hK
        | succ s =>
          refine ⟨s, by simpa using hQ, by simpa using hk, fun t' ht' => ?_⟩
          simpa using hfirst t'.succ (Fin.succ_lt_succ_iff.2 ht')
      · rintro ⟨s, hQ, hk, hfirst⟩
        refine ⟨s.succ, by simpa using hQ, by simpa using hk, fun t' ht' => ?_⟩
        cases t' using Fin.cases with
        | zero =>
          intro h
          simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
            List.getElem_cons_succ] at h
          exact hK (hk.symm.trans (by simpa using h.symm))
        | succ s' =>
          simpa using hfirst s' (Fin.succ_lt_succ_iff.1 ht')

namespace Prm

variable (P : Prm)

/-- **Bits of a cell.** For a cell content $s$ (a bit or blank): bit false is "$s$ is nonblank",
bit true is "$s$ is the bit true". -/
def bitOf (s : Option Bool) : Bool → Bool
  | false => s.isSome
  | true => decide (s = some true)

/-- **The block of a configuration.** For a configuration $e$ of the evaluator: state bit $q$ is
"$e$ is in state $q$"; input-head bit $p$ is "the input head is at $p$"; cell bit $(i, u, b)$ is bit
$b$ of the cell of tape $i$ at offset $u - R$ from its head; the output bits are "some output was
written" and "the output starts with true". -/
def enc (e : Code.Config P.tapes) : P.BlockBit → Bool
  | .st q => decide (e.state = some (q : ℕ))
  | .ip p => decide (e.inputPos = (p : ℕ))
  | .cell i u b => bitOf ((e.tapes i).cell ((u : ℤ) - P.radius)) b
  | .ow => decide (e.output ≠ [])
  | .ov => decide (e.output.head? = some true)

open Classical in
/-- **The block of a configuration, by positions.** Position $j$ holds the bit of $e$ at the bit
that sits at $j$, and false if no bit sits at $j$. -/
noncomputable def encF (e : Code.Config P.tapes) : Fin P.width → Bool := fun j =>
  if h : ∃ b : P.BlockBit, b.idx = j then P.enc e h.choose else false

theorem encF_idx (e : Code.Config P.tapes) (b : P.BlockBit) : P.encF e b.idx = P.enc e b := by
  have h : ∃ b' : P.BlockBit, b'.idx = b.idx := ⟨b, rfl⟩
  simp only [encF, h, ↓reduceDIte]
  rw [Bit.idx_injective h.choose_spec]

/-- **The action taken from a configuration.** The halting action if $e$ has halted, and otherwise
the action of the code at the state of $e$, the input symbol under its input head and the symbols
under its work heads. -/
private def effAct (e : Code.Config P.tapes) : CodeAction P.tapes :=
  match e.state with
  | none => CodeAction.halt
  | some q => P.code.act q (Code.Config.inputSym P.input e.inputPos) fun i => (e.tapes i).read

private theorem step_eq_apply (e : Code.Config P.tapes) :
    Code.Config.step P.code P.input e = Code.Config.apply P.input (P.effAct e) e := by
  rcases e with ⟨st, p, tp, o⟩
  cases st with
  | none =>
    simp only [Code.Config.step, effAct, Code.Config.apply, CodeAction.halt]
    simp [Code.Config.moveInput, Code.Tape.write, Code.Tape.move]
  | some q => rfl

/-- **Valid configurations.** The state is below $N$ (or the configuration has halted), the input
head is at a position below $|x| + 2$, and every work tape is blank at every offset $j$ from its
head with $|j| > R$. -/
structure Valid (e : Code.Config P.tapes) : Prop where
  state_lt : ∀ q, e.state = some q → q < P.states
  inputPos_lt : e.inputPos < P.input.length + 2
  blank : ∀ (i : Fin P.tapes) (j : ℤ), P.radius < j.natAbs → (e.tapes i).cell j = none

/-- **A table entry fires.** Entry $t$ is effective, its key state is below $N$, and its key is the
state of $e$, the input symbol under the input head and the symbols under the work heads. -/
private def SitCond (e : Code.Config P.tapes) (t : Fin P.entries) : Prop :=
  ((P.code.table[t]).1.1 < P.states ∧ P.Effective t) ∧ e.state = some (P.code.table[t]).1.1 ∧
    Code.Config.inputSym P.input e.inputPos = (P.code.table[t]).1.2.1 ∧
    ∀ i, (e.tapes i).read = (P.code.table[t]).1.2.2 i

private theorem exists_sitCond_iff {e : Code.Config P.tapes} (he : P.Valid e) (Q : CodeAction
    P.tapes → Prop)
    (hQ : ¬ Q CodeAction.halt) :
    (∃ t : Fin P.entries, Q (P.code.table[t]).2 ∧ P.SitCond e t) ↔ Q (P.effAct e) := by
  unfold effAct SitCond
  cases hs : e.state with
  | none =>
    simp only [reduceCtorEq, false_and, and_false, exists_false, false_iff]
    exact hQ
  | some q =>
    have hq := he.state_lt q hs
    simp only [Option.some.injEq]
    unfold Code.act
    rw [← exists_first_iff _ _ Q _ hQ]
    constructor
    · rintro ⟨t, hQt, ⟨-, heff⟩, rfl, hin, hrd⟩
      refine ⟨t, hQt, ?_, heff⟩
      rw [hin, show (fun i => (e.tapes i).read) = (P.code.table[t]).1.2.2 from funext hrd]
    · rintro ⟨t, hQt, hk, heff⟩
      refine ⟨t, hQt, ⟨?_, heff⟩, ?_, ?_, fun i => ?_⟩
      · rw [hk]
        exact hq
      · rw [hk]
      · rw [hk]
      · rw [hk]

section Values

variable {P} {e : Code.Config P.tapes}

/-- The wire values of the step circuit on the block of `e`. -/
local notation "V" => P.circ.val (P.encF e)

/-- The values of all wires of the step circuit on the block of `e`. -/
local notation "fv" => Sum.elim (P.encF e) (P.circ.val (P.encF e))

private theorem val_eq (a : P.Nm') : V a = (P.gate a).eval fv := P.circ.val_spec _ a

private theorem fv_bitL (b : P.BlockBit) (pol : Bool) : fv (P.bitL b pol).1 = P.enc e b := by
  simp [bitL, encF_idx]

private theorem fv_nmL (a : P.Nm') (pol : Bool) : fv (P.nmL a pol).1 = V a := rfl

@[simp] private theorem bitL_snd (b : P.BlockBit) (pol : Bool) : (P.bitL b pol).2 = pol := rfl

@[simp] private theorem nmL_snd (a : P.Nm') (pol : Bool) : (P.nmL a pol).2 = pol := rfl

private theorem val_inS (he : P.Valid e) (a : Option Bool) :
    V (.inS a) = decide (Code.Config.inputSym P.input e.inputPos = a) := by
  rw [val_eq, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [gate]
  rw [Gate.eval_or_iff]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    rw [fv_bitL, bitL_snd] at h
    simp only [enc, decide_eq_true_eq] at h
    rw [h]
    exact hp
  · intro h
    refine ⟨_, ⟨⟨e.inputPos, he.inputPos_lt⟩, h, rfl⟩, ?_⟩
    rw [fv_bitL, bitL_snd]
    simp [enc]

private theorem readLits_iff (i : Fin P.tapes) (w : Option Bool) :
    (∀ l ∈ P.readLits i w, fv l.1 = l.2) ↔ (e.tapes i).read = w := by
  have hc : ∀ b, P.enc e (.cell i P.head b) = bitOf ((e.tapes i).read) b := by
    intro b
    simp [enc, head, Code.Tape.read_eq_cell_zero]
  cases w with
  | none =>
    simp only [readLits, List.mem_cons, List.not_mem_nil, or_false, forall_eq, fv_bitL, hc,
      bitL_snd]
    cases (e.tapes i).read <;> simp [bitOf]
  | some b =>
    simp only [readLits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      fv_bitL, hc, bitL_snd]
    rcases (e.tapes i).read with _ | _ | _ <;> cases b <;> simp [bitOf]

private theorem val_sit (he : P.Valid e) (t : Fin P.entries) : V (.sit t) = true ↔ P.SitCond e t :=
    by
  rw [val_eq]
  simp only [gate]
  split
  · rename_i h
    rw [Gate.eval_and_iff]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_finRange, true_and]
    simp only [SitCond, h, and_self, true_and]
    constructor
    · intro H
      have h1 := H _ (Or.inl (Or.inl rfl))
      have h2 := H _ (Or.inl (Or.inr rfl))
      rw [fv_bitL, bitL_snd] at h1
      rw [fv_nmL, nmL_snd, val_inS he] at h2
      simp only [enc, decide_eq_true_eq] at h1 h2
      refine ⟨h1, h2, fun i => (readLits_iff i _).1 fun l hl => H l (Or.inr ⟨i, hl⟩)⟩
    · rintro ⟨h1, h2, h3⟩ l hl
      rcases hl with (rfl | rfl) | ⟨i, hl⟩
      · rw [fv_bitL, bitL_snd]
        simp [enc, h1]
      · rw [fv_nmL, nmL_snd, val_inS he]
        simp [h2]
      · exact (readLits_iff i _).2 (h3 i) l hl
  · rename_i h
    simp only [Gate.eval, Bool.false_eq_true, ↓reduceIte, List.any_nil]
    exact ⟨fun H => absurd H (by decide), fun H => absurd H.1 h⟩

private theorem val_sig (he : P.Valid e) (s : Sig P.tapes) : V (.sig s) = sigB s (P.effAct e) := by
  rw [val_eq]
  simp only [gate]
  rw [Bool.eq_iff_iff, Gate.eval_or_iff]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  rw [← P.exists_sitCond_iff he (fun a => sigB s a = true) (by simp [sigB_halt])]
  constructor
  · rintro ⟨_, ⟨t, hs, rfl⟩, h⟩
    rw [fv_nmL, nmL_snd, val_sit he] at h
    exact ⟨t, hs, h⟩
  · rintro ⟨t, hs, h⟩
    refine ⟨_, ⟨t, hs, rfl⟩, ?_⟩
    rw [fv_nmL, nmL_snd, val_sit he]
    exact h


private theorem tw_cell_of_ne (i : Fin P.tapes) {j : ℤ} (hj : j ≠ 0) :
    (Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell j = (e.tapes i).cell j := by
  rw [Code.Tape.cell_write]
  split <;> simp [hj]

private theorem tw_cell_blank (he : P.Valid e) (i : Fin P.tapes) {j : ℤ} (hj : P.radius < j.natAbs)
    :
    (Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell j = none := by
  rw [tw_cell_of_ne i (by omega)]
  exact he.blank i j hj

private theorem val_keep (he : P.Valid e) (i : Fin P.tapes) (b : Bool) :
    V (.keep i b) = (!sigB (.wrAny i) (P.effAct e) && bitOf ((e.tapes i).cell 0) b) := by
  rw [val_eq]
  simp [gate, Gate.eval, fv_nmL, fv_bitL, val_sig he, enc, head]

private theorem val_hc (he : P.Valid e) (i : Fin P.tapes) (b : Bool) :
    V (.hc i b) = bitOf ((Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell 0) b := by
  rw [val_eq, Code.Tape.cell_write]
  generalize hw : ((P.effAct e).work i).1 = w
  cases b <;>
    simp only [gate, Gate.eval, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
      Bool.or_false, fv_nmL, nmL_snd, beq_true, val_sig he, val_keep he, sigB, hw] <;>
    rcases w with _ | _ | _ | _ <;> simp [bitOf]

private theorem fv_oldL (he : P.Valid e) (i : Fin P.tapes) (v : Fin P.window) (b : Bool) :
    fv (P.oldL i v b).1 =
      bitOf ((Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell ((v : ℤ) - P.radius)) b :=
          by
  unfold oldL
  split
  · rename_i h
    rw [fv_nmL, val_hc he]
    congr 2
    omega
  · rename_i h
    rw [fv_bitL, tw_cell_of_ne i (by omega)]
    rfl

private theorem oldL_snd (i : Fin P.tapes) (v : Fin P.window) (b : Bool) : (P.oldL i v b).2 = true
    := by
  unfold oldL
  split <;> rfl

private theorem fv_oldL' (he : P.Valid e) (i : Fin P.tapes) (v : Fin P.window) (b : Bool) (z : ℤ)
    (hz : (v : ℤ) - P.radius = z) :
    fv (P.oldL i v b).1 =
      bitOf ((Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell z) b := by
  rw [fv_oldL he, hz]

private theorem val_cL (he : P.Valid e) (i : Fin P.tapes) (u : Fin P.window) (b : Bool) :
    V (.cL i u b) = (decide (((P.effAct e).work i).2 = 0) &&
      bitOf ((Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell ((u : ℤ) - P.radius - 1))
        b) := by
  rw [val_eq]
  simp only [gate]
  split
  · rename_i hu
    rw [tw_cell_blank he i (by omega)]
    cases b <;> simp [Gate.eval, bitOf]
  · rename_i hu
    simp only [Gate.eval, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, fv_nmL,
      nmL_snd, beq_true, val_sig he, oldL_snd, sigB]
    rw [fv_oldL' he i _ b ((u : ℤ) - P.radius - 1) ?_]
    dsimp only
    omega

private theorem val_cR (he : P.Valid e) (i : Fin P.tapes) (u : Fin P.window) (b : Bool) :
    V (.cR i u b) = (decide (((P.effAct e).work i).2 ≠ 0 ∧ ((P.effAct e).work i).2 ≠ 1) &&
      bitOf ((Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell ((u : ℤ) - P.radius + 1))
        b) := by
  rw [val_eq]
  simp only [gate]
  split
  · rename_i hu
    have hu' : (u : ℕ) + 1 = 2 * P.radius + 1 := hu
    rw [tw_cell_blank he i (by omega)]
    cases b <;> simp [Gate.eval, bitOf]
  · rename_i hu
    simp only [Gate.eval, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, fv_nmL,
      nmL_snd, beq_true, val_sig he, oldL_snd, sigB]
    rw [fv_oldL' he i _ b ((u : ℤ) - P.radius + 1) ?_]
    dsimp only
    omega

private theorem val_cS (he : P.Valid e) (i : Fin P.tapes) (u : Fin P.window) (b : Bool) :
    V (.cS i u b) = (decide (((P.effAct e).work i).2 = 1) &&
      bitOf ((Code.Tape.write ((P.effAct e).work i).1 (e.tapes i)).cell ((u : ℤ) - P.radius)) b) :=
          by
  rw [val_eq]
  simp only [gate, Gate.eval, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, fv_nmL,
    nmL_snd, beq_false, val_sig he, oldL_snd, fv_oldL he, sigB, beq_true]
  by_cases h0 : ((P.effAct e).work i).2 = 0 <;> by_cases h1 : ((P.effAct e).work i).2 = 1 <;>
    simp_all

private theorem out_cell (he : P.Valid e) (i : Fin P.tapes) (u : Fin P.window) (b : Bool) :
    (P.outGate (.cell i u b)).eval fv = P.enc (Code.Config.step P.code P.input e) (.cell i u b) :=
        by
  rw [step_eq_apply]
  simp only [outGate, Gate.eval, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
    Bool.or_false, fv_nmL, nmL_snd, beq_true, val_cL he, val_cR he, val_cS he, enc,
    Code.Config.apply, Code.Tape.cell_move, decodeMove]
  by_cases h0 : ((P.effAct e).work i).2 = 0 <;> by_cases h1 : ((P.effAct e).work i).2 = 1 <;>
    simp only [h0, h1, ↓reduceIte] <;>
    simp_all only [decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.false_or, Bool.or_self, ne_eq, not_true_eq_false, not_false_eq_true,
      zero_ne_one, one_ne_zero, and_true, and_false, and_self, SignType.coe_neg,
      SignType.coe_one, SignType.coe_zero, Int.reduceNeg, add_zero, sub_eq_add_neg, ↓reduceIte]

private theorem val_aL (i : Fin P.positions) : V (.aL i) = (V (.sig .inL) && decide (e.inputPos = (i
    : ℕ))) := by
  rw [val_eq]
  simp [gate, Gate.eval, fv_nmL, fv_bitL, enc]

private theorem val_aR (i : Fin P.positions) : V (.aR i) = (V (.sig .inR) && decide (e.inputPos = (i
    : ℕ))) := by
  rw [val_eq]
  simp [gate, Gate.eval, fv_nmL, fv_bitL, enc]

private theorem val_aS (i : Fin P.positions) :
    V (.aS i) = (!V (.sig .inL) && !V (.sig .inR) && decide (e.inputPos = (i : ℕ))) := by
  rw [val_eq]
  simp [gate, Gate.eval, fv_nmL, fv_bitL, enc, Bool.and_assoc]

private theorem out_ip (he : P.Valid e) (p : Fin P.positions) :
    (P.outGate (.ip p)).eval fv = P.enc (Code.Config.step P.code P.input e) (.ip p) := by
  rw [step_eq_apply]
  simp only [outGate, enc]
  rw [Bool.eq_iff_iff, Gate.eval_or_iff, decide_eq_true_iff]
  simp only [Code.Config.apply, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
  have hmv : ∀ q m, m ≠ 0 → m ≠ 1 →
      Code.Config.moveInput P.input.length q m = Code.Config.moveInput P.input.length q 2 := by
    intro q m h0 h1
    simp [Code.Config.moveInput, h0, h1]
  constructor
  · rintro ⟨l, ⟨q, hl⟩, hv⟩
    rcases hl with (hl | hl) | hl <;> split at hl <;> simp only [List.mem_cons,
      List.not_mem_nil, or_false] at hl <;> subst hl <;> rename_i hq
    · rw [fv_nmL, nmL_snd, val_aL, val_sig he] at hv
      simp only [sigB, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [hv.1, hv.2]
      exact hq
    · rw [fv_nmL, nmL_snd, val_aR, val_sig he] at hv
      simp only [sigB, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [hv.2, hmv _ _ hv.1.1 hv.1.2]
      exact hq
    · rw [fv_nmL, nmL_snd, val_aS, val_sig he, val_sig he] at hv
      simp only [sigB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hv
      have h1 : (P.effAct e).inputMove = 1 := by
        by_contra h1
        exact hv.1.2 ⟨hv.1.1, h1⟩
      rw [hv.2, h1]
      simp [Code.Config.moveInput, hq]
  · intro h
    let q : Fin P.positions := ⟨e.inputPos, he.inputPos_lt⟩
    by_cases h0 : (P.effAct e).inputMove = 0
    · refine ⟨P.nmL (.aL q) true, ⟨q, Or.inl (Or.inl ?_)⟩, ?_⟩
      · have hc : Code.Config.moveInput P.input.length (q : ℕ) 0 = (p : ℕ) := by
          rw [← h0]
          exact h
        simp [hc]
      · rw [fv_nmL, nmL_snd, val_aL, val_sig he]
        simp [sigB, h0, q]
    · by_cases h1 : (P.effAct e).inputMove = 1
      · refine ⟨P.nmL (.aS q) true, ⟨q, Or.inr ?_⟩, ?_⟩
        · have : (q : ℕ) = (p : ℕ) := by
            rw [← h, h1]
            simp [Code.Config.moveInput, q]
          simp [this]
        · rw [fv_nmL, nmL_snd, val_aS, val_sig he, val_sig he]
          simp [sigB, h1, q]
      · refine ⟨P.nmL (.aR q) true, ⟨q, Or.inl (Or.inr ?_)⟩, ?_⟩
        · have hc : Code.Config.moveInput P.input.length (q : ℕ) 2 = (p : ℕ) := by
            rw [← hmv _ _ h0 h1]
            exact h
          simp [hc]
        · rw [fv_nmL, nmL_snd, val_aR, val_sig he]
          simp [sigB, h0, h1, q]

private theorem out_st (he : P.Valid e) (q : Fin P.states) :
    (P.outGate (.st q)).eval fv = P.enc (Code.Config.step P.code P.input e) (.st q) := by
  rw [step_eq_apply]
  simp only [outGate, enc]
  rw [Bool.eq_iff_iff, Gate.eval_or_iff, decide_eq_true_iff]
  simp only [Code.Config.apply, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  rw [← P.exists_sitCond_iff he (fun a => a.next = some (q : ℕ)) (by simp [CodeAction.halt])]
  constructor
  · rintro ⟨_, ⟨t, hs, rfl⟩, h⟩
    rw [fv_nmL, nmL_snd, val_sit he] at h
    exact ⟨t, hs, h⟩
  · rintro ⟨t, hs, h⟩
    refine ⟨_, ⟨t, hs, rfl⟩, ?_⟩
    rw [fv_nmL, nmL_snd, val_sit he]
    exact h

private theorem out_ow (he : P.Valid e) :
    (P.outGate .ow).eval fv = P.enc (Code.Config.step P.code P.input e) .ow := by
  rw [step_eq_apply]
  simp only [outGate, Gate.eval, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
    Bool.or_false, fv_nmL, nmL_snd, fv_bitL, bitL_snd, beq_true, val_sig he, enc, sigB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [Code.Config.apply]
  rcases (P.effAct e).out with _ | _ | _ <;> simp

private theorem out_ov (he : P.Valid e) :
    (P.outGate .ov).eval fv = P.enc (Code.Config.step P.code P.input e) .ov := by
  rw [step_eq_apply]
  have hK : V .oK = (P.enc e .ow && P.enc e .ov) := by
    rw [val_eq]
    simp [gate, Gate.eval, fv_bitL]
  have hN : V .oN = (!P.enc e .ow && sigB (.out true) (P.effAct e)) := by
    rw [val_eq]
    simp [gate, Gate.eval, fv_bitL, fv_nmL, val_sig he]
  simp only [outGate, Gate.eval, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
    Bool.or_false, fv_nmL, nmL_snd, beq_true, hK, hN, enc, sigB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  simp only [Code.Config.apply]
  rcases e.output with _ | ⟨o, os⟩ <;> rcases (P.effAct e).out with _ | _ | _ <;> simp

/-- **The step circuit computes one step.** On the block of a valid configuration $e$, the output
gates of the step circuit compute the block of the next configuration of the evaluator. -/
theorem out_encF (he : P.Valid e) :
    P.circ.out P.outG (P.encF e) = P.encF (Code.Config.step P.code P.input e) := by
  funext j
  simp only [Circuit.out, outG]
  split
  · rename_i h
    obtain ⟨b, rfl⟩ := h
    have hb : (⟨b, rfl⟩ : ∃ b' : P.BlockBit, b'.idx = b.idx).choose = b :=
      Bit.idx_injective (Exists.choose_spec (⟨b, rfl⟩ : ∃ b' : P.BlockBit, b'.idx = b.idx))
    rw [encF_idx]
    change (P.outGate (Exists.choose _)).eval fv = _
    rw [hb]
    cases b with
    | st q => exact out_st he q
    | ip p => exact out_ip he p
    | cell i u b => exact out_cell he i u b
    | ow => exact out_ow he
    | ov => exact out_ov he
  · rename_i h
    simp only [Gate.eval, Bool.false_eq_true, ↓reduceIte, List.any_nil, encF, h,
      ↓reduceDIte]

end Values

end Prm

end Cslib.Complexity.TQBF.Machine
