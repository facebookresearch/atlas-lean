/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Check
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.CookLevin

/-!
# Reading the rows of a fragment matrix

A machine that reads a bit string made of frames of frames of binary numerals into rows of
entry classes, one entry per step.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- Pop one frame off a raw stream: its payload, the rest, and whether the frame was complete.
Nothing is popped from an incomplete frame. -/
def popFrame (r : RawBits) : RawBits × RawBits × Bool :=
  if (undelimit r.bits).isSome then
    (⟨field true false r.bits⟩, ⟨field false true r.bits⟩, true)
  else (⟨[]⟩, ⟨[]⟩, false)

theorem rep_popFrame : Rep popFrame := by
  have hok : Rep (fun r : RawBits => (undelimit r.bits).isSome) :=
    ⟨fun x => [(undelimit x).isSome], polyUndelimitIsSome.comp isPolyTime_singleton,
      fun r => by simp [bitEncode_raw, bitEncode_bool]⟩
  have hp : Rep (fun r : RawBits => (⟨field true false r.bits⟩ : RawBits)) :=
    ⟨field true false, polyField true false, fun r => rfl⟩
  have hr : Rep (fun r : RawBits => (⟨field false true r.bits⟩ : RawBits)) :=
    ⟨field false true, polyField false true, fun r => rfl⟩
  have key := Rep.cond hok (Rep.pair hp (Rep.pair hr (Rep.const true)))
    (Rep.const ((⟨[]⟩ : RawBits), (⟨[]⟩ : RawBits), false))
  exact key

theorem popFrame_delimit (p r : List Bool) :
    popFrame ⟨delimit p ++ r⟩ = (⟨p⟩, ⟨r⟩, true) := by
  have h := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr (rfl : delimit p ++ r = _)
  simp [popFrame, h, field_delimit]

theorem popFrame_bound (r : RawBits) :
    (popFrame r).1.bits.length + (popFrame r).2.1.bits.length ≤ r.bits.length := by
  unfold popFrame
  cases h : undelimit r.bits with
  | none => simp
  | some pr =>
    obtain ⟨p, rest⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
    simp only [Option.isSome_some, ite_true]
    rw [he]
    simp [field_delimit, length_delimit]
    omega

theorem popFrame_ok (r : RawBits) (p rest : RawBits) (h : popFrame r = (p, rest, true)) :
    r.bits = delimit p.bits ++ rest.bits := by
  unfold popFrame at h
  cases hu : undelimit r.bits with
  | none => simp [hu] at h
  | some pr =>
    obtain ⟨q, t⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    simp only [hu, Option.isSome_some, ite_true, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    rw [← h1, ← h2]
    rw [he]
    simp [field_delimit]

/-! ### Classifying an entry -/

/-- The classification automaton of an entry numeral, reading its bits (least significant first):
state 0 is the empty numeral, 1 is `[true]`, 2 is `[false]`, 3 is `[false, true]` and 4 is any
other numeral. -/
def clStep : Fin 5 → Bool → Fin 5
  | 0, true => 1
  | 0, false => 2
  | 2, true => 3
  | _, _ => 4

/-- The class of a state: (hole, allele, too large). -/
def clOut : Fin 5 → Bool × Bool × Bool
  | 0 => (false, false, false)
  | 1 => (false, true, false)
  | 2 => (true, false, false)
  | 3 => (true, false, false)
  | 4 => (false, false, true)

def classify (r : RawBits) : Bool × Bool × Bool := clOut (r.bits.foldl clStep 0)

theorem scan_noemit {Q : Type} (δ : Q → Bool → Q) (fin : Q → List Bool) (q : Q) (l : List Bool) :
    scan (fun q b => (δ q b, [])) fin q l = fin (l.foldl δ q) := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => simp [scan, ih]

theorem rep_classify : Rep classify := by
  refine ⟨scan (fun q b => (clStep q b, [])) (fun q => bitEncode (clOut q)) 0, polyScan _ _ _,
    fun r => ?_⟩
  rw [scan_noemit]
  rfl

/-- The value of a nonempty numeral, as `decodePosNum` reads it. -/
def pv : List Bool → ℕ
  | [] => 1
  | false :: l => 2 * pv l
  | true :: l => if l = [] then 1 else 2 * pv l + 1

theorem decodePosNum_eq (l : List Bool) : ((Computability.decodePosNum l : PosNum) : ℕ) = pv l := by
  induction l with
  | nil => simp [Computability.decodePosNum, pv]
  | cons b l ih =>
    cases b <;> by_cases hl : l = [] <;>
      simp [Computability.decodePosNum, pv, hl, ih, PosNum.cast_bit0, PosNum.cast_bit1] <;>
      omega

theorem pv_pos (l : List Bool) : 1 ≤ pv l := by
  induction l with
  | nil => simp [pv]
  | cons b l ih => cases b <;> by_cases hl : l = [] <;> simp [pv, hl]; omega

theorem pv_three (b c d : Bool) (l : List Bool) : 4 ≤ pv (b :: c :: d :: l) := by
  have h1 := pv_pos (d :: l)
  have h3 : 2 ≤ pv (c :: d :: l) := by
    cases c <;> simp [pv] <;> omega
  cases b <;> simp [pv] <;> omega

theorem decodeNat_eq (p : List Bool) :
    Computability.decodeNat p = if p = [] then 0 else pv p := by
  by_cases hp : p = []
  · simp [Computability.decodeNat, Computability.decodeNum, hp]
  · simp only [Computability.decodeNat, Computability.decodeNum, hp, ite_false]
    have := decodePosNum_eq p
    rw [← this]
    simp

theorem foldl_clStep_long (b c d : Bool) (l : List Bool) :
    (b :: c :: d :: l).foldl clStep 0 = 4 := by
  have h4 : ∀ l : List Bool, l.foldl clStep 4 = 4 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simpa [clStep] using ih
  cases b <;> cases c <;> cases d <;> simp [clStep, h4]

theorem classify_spec (p : List Bool) :
    (classify ⟨p⟩).2.2 = decide (2 < Computability.decodeNat p) ∧
      (Computability.decodeNat p ≤ 2 →
        ((classify ⟨p⟩).1, (classify ⟨p⟩).2.1) =
          (hole (Computability.decodeNat p), allele (Computability.decodeNat p))) := by
  rcases p with _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩
  · simp [classify, clOut, hole, allele, decodeNat_eq]
  · cases b <;> simp [classify, clOut, clStep, hole, allele, decodeNat_eq, pv]
  · cases b <;> cases c <;> simp [classify, clOut, clStep, hole, allele, decodeNat_eq, pv]
  · have h := pv_three b c d l
    have : Computability.decodeNat (b :: c :: d :: l) = pv (b :: c :: d :: l) := by
      rw [decodeNat_eq]; simp
    simp only [classify, foldl_clStep_long, this]
    simp [clOut]
    omega

/-! ### The row-reading machine -/

/-- Data carried unchanged through the row-reading machine: padding that pays for its steps, the
entries of the first row and the padding for the next machine. -/
abbrev Carry := RawBits × List E × RawBits

/-- The state of the row-reading machine: the rows still to read, the entries of the current row
still to read, the rows read so far (the current row first), whether a row is open, a mismatch
flag and padding. -/
structure St0 where
  reg : RawBits
  cur : RawBits
  rows : List (List E)
  inRow : Bool
  bad : Bool
  pad : Carry

abbrev T0 := RawBits × RawBits × List (List E) × Bool × Bool × Carry

def St0.toT (s : St0) : T0 := (s.reg, s.cur, s.rows, s.inRow, s.bad, s.pad)

def St0.ofT (t : T0) : St0 := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

theorem St0.ofT_toT (s : St0) : St0.ofT s.toT = s := rfl
theorem St0.toT_ofT (t : T0) : (St0.ofT t).toT = t := rfl

instance : BitstringEncoding St0 :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := T0) l).map St0.ofT
     decode_encode := fun s => by simp [St0.ofT_toT] }⟩

theorem bitEncode_St0 (s : St0) : bitEncode s = bitEncode s.toT := rfl

theorem rep0_toT : Rep St0.toT := ⟨_root_.id, isPolyTime_id, fun s => by simp [bitEncode_St0]⟩
theorem rep0_ofT : Rep St0.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [bitEncode_St0, St0.toT_ofT]⟩

theorem rep0_proj {β : Type} [BitstringEncoding β] {h : T0 → β} (hh : Rep h) :
    Rep (fun s : St0 => h s.toT) := Rep.comp rep0_toT hh

theorem rep0_reg : Rep (fun s : St0 => s.reg) :=
  rep0_proj (h := fun t => t.1) Rep.fst

theorem rep0_cur : Rep (fun s : St0 => s.cur) :=
  rep0_proj (h := fun t => t.2.1) (Rep.comp Rep.snd Rep.fst)

theorem rep0_rows : Rep (fun s : St0 => s.rows) :=
  rep0_proj (h := fun t => t.2.2.1) (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.fst)

theorem rep0_inRow : Rep (fun s : St0 => s.inRow) :=
  rep0_proj (h := fun t => t.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd)
      Rep.fst)

theorem rep0_bad : Rep (fun s : St0 => s.bad) :=
  rep0_proj (h := fun t => t.2.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd)
      Rep.snd) Rep.snd) Rep.fst)

theorem rep0_pad : Rep (fun s : St0 => s.pad) :=
  rep0_proj (h := fun t => t.2.2.2.2.2) (Rep.comp (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd)
      Rep.snd) Rep.snd) Rep.snd)

/-- The class of an entry numeral. -/
def entOf (r : RawBits) : E := ((classify r).1, (classify r).2.1)

def curE (s : St0) : Bool := decide (s.cur.bits = [])
def regE (s : St0) : Bool := decide (s.reg.bits = [])
/-- An entry of the current row is left. -/
def t1 (s : St0) : Bool := !curE s
/-- The current row is finished. -/
def t2 (s : St0) : Bool := curE s && s.inRow
/-- No row is open and another row is left. -/
def t3 (s : St0) : Bool := curE s && !s.inRow && !regE s

def nReg0 (s : St0) : RawBits := if t3 s then (popFrame s.reg).2.1 else s.reg
def nCur0 (s : St0) : RawBits :=
  if t1 s then (popFrame s.cur).2.1 else if t3 s then (popFrame s.reg).1 else s.cur
def nRows0 (s : St0) : List (List E) :=
  if t1 s then (s.rows.headD [] ++ [entOf (popFrame s.cur).1]) :: s.rows.tail
  else if t3 s then [] :: s.rows else s.rows
def nInRow0 (s : St0) : Bool := if t2 s then false else if t3 s then true else s.inRow
def nBad0 (s : St0) : Bool :=
  s.bad || (t1 s && (!(popFrame s.cur).2.2 || (classify (popFrame s.cur).1).2.2)) ||
    (t3 s && !(popFrame s.reg).2.2)

/-- One step of the row-reading machine. -/
def tick0 (s : St0) : St0 := ⟨nReg0 s, nCur0 s, nRows0 s, nInRow0 s, nBad0 s, s.pad⟩

theorem rep_entOf : Rep entOf := by
  have key := Rep.pair (Rep.comp rep_classify Rep.fst)
    (Rep.comp rep_classify (Rep.comp Rep.snd Rep.fst))
  exact key

theorem rep_curE : Rep curE := by
  have key := Rep.comp (Rep.pair rep0_cur (Rep.const true)) Rep.isEmptyEnc
  exact key

theorem rep_regE : Rep regE := by
  have key := Rep.comp (Rep.pair rep0_reg (Rep.const true)) Rep.isEmptyEnc
  exact key

theorem rep_t1 : Rep t1 := rep_not rep_curE
theorem rep_t2 : Rep t2 := rep_and rep_curE rep0_inRow
theorem rep_t3 : Rep t3 := by
  have key := rep_and (rep_and rep_curE (rep_not rep0_inRow)) (rep_not rep_regE)
  exact key

theorem rep_popCur : Rep (fun s : St0 => popFrame s.cur) := Rep.comp rep0_cur rep_popFrame
theorem rep_popReg : Rep (fun s : St0 => popFrame s.reg) := Rep.comp rep0_reg rep_popFrame

theorem rep_nReg0 : Rep nReg0 := by
  have key := Rep.cond rep_t3 (Rep.comp (Rep.comp rep_popReg Rep.snd) Rep.fst) rep0_reg
  exact key

theorem rep_nCur0 : Rep nCur0 := by
  have key := Rep.cond rep_t1 (Rep.comp (Rep.comp rep_popCur Rep.snd) Rep.fst)
    (Rep.cond rep_t3 (Rep.comp rep_popReg Rep.fst) rep0_cur)
  exact key

theorem rep_nRows0 : Rep nRows0 := by
  have hent := Rep.comp (Rep.comp rep_popCur Rep.fst) rep_entOf
  have hhd := Rep.comp rep0_rows (Rep.headD ([] : List E))
  have hrow := Rep.comp (Rep.pair hent hhd) Rep.snoc
  have hnew := Rep.comp (Rep.pair hrow (Rep.comp rep0_rows Rep.tail)) Rep.cons
  have hopen := Rep.comp (Rep.pair (Rep.const ([] : List E)) rep0_rows) Rep.cons
  have key := Rep.cond rep_t1 hnew (Rep.cond rep_t3 hopen rep0_rows)
  exact key

theorem rep_nInRow0 : Rep nInRow0 := by
  have key := Rep.cond rep_t2 (Rep.const false) (Rep.cond rep_t3 (Rep.const true) rep0_inRow)
  exact key

theorem rep_nBad0 : Rep nBad0 := by
  have hok := Rep.comp (Rep.comp rep_popCur Rep.snd) Rep.snd
  have hcl := Rep.comp (Rep.comp (Rep.comp rep_popCur Rep.fst) rep_classify)
    (Rep.comp Rep.snd Rep.snd)
  have hok2 := Rep.comp (Rep.comp rep_popReg Rep.snd) Rep.snd
  have key := rep_or (rep_or rep0_bad (rep_and rep_t1 (rep_or (rep_not hok) hcl)))
    (rep_and rep_t3 (rep_not hok2))
  exact key

theorem rep_tick0 : Rep tick0 := by
  have key := Rep.comp (Rep.pair rep_nReg0 (Rep.pair rep_nCur0 (Rep.pair rep_nRows0
    (Rep.pair rep_nInRow0 (Rep.pair rep_nBad0 rep0_pad))))) rep0_ofT
  exact key

theorem len_St0 (s : St0) : (bitEncode s).length =
    2 * s.reg.bits.length + 1 + (2 * s.cur.bits.length + 1 +
      (2 * (bitEncode s.rows).length + 1 + (3 + (3 + (bitEncode s.pad).length)))) := by
  simp [bitEncode_St0, St0.toT, len_pair, len_bool, bitEncode_raw]

theorem tick0_growth (s : St0) : (bitEncode (tick0 s)).length ≤ (bitEncode s).length + 100 := by
  obtain ⟨⟨rb⟩, ⟨cb⟩, rows, inRow, bad, pad⟩ := s
  have hc := popFrame_bound ⟨cb⟩
  have hr := popFrame_bound ⟨rb⟩
  dsimp only at hc hr
  rw [len_St0, len_St0]
  simp only [tick0, nReg0, nCur0, nRows0, nInRow0, nBad0, t1, t2, t3, curE, regE]
  by_cases hcb : cb = []
  · subst hcb
    by_cases hrb : rb = []
    · subst hrb
      cases inRow <;> simp
    · cases inRow <;> simp [hrb, len_cons, len_nil]; omega
  · rcases rows with _ | ⟨hd, tl⟩
    · simp [hcb, len_cons, len_E, len_nil]
      omega
    · simp [hcb, len_cons, len_append, len_E, len_nil]
      omega

/-! ### Runs of the row-reading machine -/

/-- The concatenation of the frames of a list of payloads. -/
def frames (ps : List (List Bool)) : List Bool := (ps.map delimit).flatten

theorem frames_append (ps qs : List (List Bool)) : frames (ps ++ qs) = frames ps ++ frames qs := by
  simp [frames]

@[simp] theorem frames_nil : frames [] = [] := rfl

theorem frames_cons (p : List Bool) (ps : List (List Bool)) :
    frames (p :: ps) = delimit p ++ frames ps := by simp [frames]

/-- The class of an entry payload. -/
def classOf (p : List Bool) : E := entOf ⟨p⟩

/-- Whether an entry payload is too large. -/
def badOf (p : List Bool) : Bool := (classify ⟨p⟩).2.2

theorem delimit_ne_nil' (l : List Bool) : delimit l ≠ [] := by
  cases l <;> simp [delimit]

theorem tick0_t1 (reg : RawBits) (p rest : List Bool) (rows : List (List E)) (inRow bad : Bool)
    (pad : Carry) :
    tick0 ⟨reg, ⟨delimit p ++ rest⟩, rows, inRow, bad, pad⟩ =
      ⟨reg, ⟨rest⟩, (rows.headD [] ++ [classOf p]) :: rows.tail, inRow, bad || badOf p, pad⟩ := by
  have hne : delimit p ++ rest ≠ [] := by
    intro h; exact delimit_ne_nil' p (List.append_eq_nil_iff.mp h).1
  simp [tick0, nReg0, nCur0, nRows0, nInRow0, nBad0, t1, t2, t3, curE, hne, popFrame_delimit,
    classOf, badOf]

theorem tick0_t2 (reg : RawBits) (rows : List (List E)) (bad : Bool) (pad : Carry) :
    tick0 ⟨reg, ⟨[]⟩, rows, true, bad, pad⟩ = ⟨reg, ⟨[]⟩, rows, false, bad, pad⟩ := by
  simp [tick0, nReg0, nCur0, nRows0, nInRow0, nBad0, t1, t2, t3, curE]

theorem tick0_t3 (p rest : List Bool) (rows : List (List E)) (bad : Bool) (pad : Carry) :
    tick0 ⟨⟨delimit p ++ rest⟩, ⟨[]⟩, rows, false, bad, pad⟩ =
      ⟨⟨rest⟩, ⟨p⟩, [] :: rows, true, bad, pad⟩ := by
  have hne : delimit p ++ rest ≠ [] := by
    intro h; exact delimit_ne_nil' p (List.append_eq_nil_iff.mp h).1
  simp [tick0, nReg0, nCur0, nRows0, nInRow0, nBad0, t1, t2, t3, curE, regE, hne, popFrame_delimit]

theorem tick0_done (rows : List (List E)) (bad : Bool) (pad : Carry) :
    tick0 ⟨⟨[]⟩, ⟨[]⟩, rows, false, bad, pad⟩ = ⟨⟨[]⟩, ⟨[]⟩, rows, false, bad, pad⟩ := by
  simp [tick0, nReg0, nCur0, nRows0, nInRow0, nBad0, t1, t2, t3, curE, regE]

theorem run0_entries (ps : List (List Bool)) : ∀ (reg : RawBits) (rest : List Bool)
    (hd : List E) (tl : List (List E)) (inRow bad : Bool) (pad : Carry),
    tick0^[ps.length] ⟨reg, ⟨frames ps ++ rest⟩, hd :: tl, inRow, bad, pad⟩ =
      ⟨reg, ⟨rest⟩, (hd ++ ps.map classOf) :: tl, inRow, bad || ps.any badOf, pad⟩ := by
  induction ps with
  | nil => intro reg rest hd tl inRow bad pad; simp [frames]
  | cons p ps ih =>
    intro reg rest hd tl inRow bad pad
    rw [List.length_cons, Function.iterate_succ_apply, frames_cons, List.append_assoc, tick0_t1,
      List.headD_cons, List.tail_cons, ih]
    simp [Bool.or_assoc]

theorem run0_row (r : List (List Bool)) (tail : List Bool) (rows : List (List E)) (bad : Bool)
    (pad : Carry) :
    tick0^[r.length + 2] ⟨⟨delimit (frames r) ++ tail⟩, ⟨[]⟩, rows, false, bad, pad⟩ =
      ⟨⟨tail⟩, ⟨[]⟩, (r.map classOf) :: rows, false, bad || r.any badOf, pad⟩ := by
  have h : r.length + 2 = (r.length + 1) + 1 := rfl
  rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply, tick0_t3]
  have e : (⟨frames r⟩ : RawBits) = ⟨frames r ++ []⟩ := by simp
  rw [e, run0_entries, tick0_t2]
  simp

/-- The frames of the rows of a matrix. -/
def outer (fin : List (List (List Bool))) : List Bool :=
  (fin.map fun r => delimit (frames r)).flatten

/-- The number of steps taken to read the rows. -/
def rowTicks0 (fin : List (List (List Bool))) : ℕ := (fin.map fun r => r.length + 2).sum

theorem run0_rows (fin : List (List (List Bool))) : ∀ (tail : List Bool) (rows : List (List E))
    (bad : Bool) (pad : Carry),
    tick0^[rowTicks0 fin] ⟨⟨outer fin ++ tail⟩, ⟨[]⟩, rows, false, bad, pad⟩ =
      ⟨⟨tail⟩, ⟨[]⟩, (fin.map fun r => r.map classOf).reverse ++ rows, false,
        bad || fin.any fun r => r.any badOf, pad⟩ := by
  induction fin with
  | nil => intro tail rows bad pad; simp [rowTicks0, outer]
  | cons r fin ih =>
    intro tail rows bad pad
    have h : rowTicks0 (r :: fin) = rowTicks0 fin + (r.length + 2) := by
      simp [rowTicks0]; omega
    have e : outer (r :: fin) ++ tail = delimit (frames r) ++ (outer fin ++ tail) := by
      simp [outer]
    rw [h, Function.iterate_add_apply, e, run0_row, ih]
    simp [Bool.or_assoc]

theorem run0_done (rows : List (List E)) (bad : Bool) (pad : Carry) (k : ℕ) :
    tick0^[k] ⟨⟨[]⟩, ⟨[]⟩, rows, false, bad, pad⟩ = ⟨⟨[]⟩, ⟨[]⟩, rows, false, bad, pad⟩ :=
  Function.iterate_fixed (tick0_done rows bad pad) k

/-! ### Soundness: a finished run without mismatch read well-framed rows -/

/-- What a run that has had no mismatch has read of the original region `reg0`. -/
def Inv0 (reg0 : List Bool) (s : St0) : Prop :=
  s.bad = false → ∃ (fin : List (List (List Bool))) (ce : List (List Bool)),
    (∀ r ∈ fin, ∀ p ∈ r, badOf p = false) ∧ (∀ p ∈ ce, badOf p = false) ∧
    reg0 = outer fin ++ (if s.inRow then delimit (frames ce ++ s.cur.bits) else []) ++ s.reg.bits ∧
    (s.inRow = false → s.cur.bits = [] ∧ ce = []) ∧
    s.rows = (if s.inRow then [ce.map classOf] else []) ++ (fin.map fun r => r.map classOf).reverse

theorem inv0_init (reg0 : List Bool) (pad : Carry) :
    Inv0 reg0 ⟨⟨reg0⟩, ⟨[]⟩, [], false, false, pad⟩ := by
  intro _
  exact ⟨[], [], by simp, by simp, by simp [outer], by simp, by simp⟩

theorem popFrame_cases (r : List Bool) :
    (popFrame ⟨r⟩).2.2 = false ∨
      ∃ p rest, r = delimit p ++ rest ∧ popFrame ⟨r⟩ = (⟨p⟩, ⟨rest⟩, true) := by
  cases hu : undelimit r with
  | none => left; simp [popFrame, hu]
  | some pr =>
    obtain ⟨p, rest⟩ := pr
    right
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    exact ⟨p, rest, he, by rw [he]; exact popFrame_delimit p rest⟩

theorem inv0_step (reg0 : List Bool) (s : St0) (h : Inv0 reg0 s) : Inv0 reg0 (tick0 s) := by
  intro hbad'
  obtain ⟨⟨rb⟩, ⟨cb⟩, rows, inRow, bad, pad⟩ := s
  by_cases hcb : cb = []
  · subst hcb
    cases inRow
    · by_cases hrb : rb = []
      · subst hrb
        rw [tick0_done] at hbad' ⊢
        exact h hbad'
      · rcases popFrame_cases rb with hf | ⟨p, rest, hrb', hpf⟩
        · exfalso
          simp [tick0, nBad0, t1, t3, curE, regE, hrb, hf] at hbad'
        · subst hrb'
          rw [tick0_t3] at hbad' ⊢
          obtain ⟨fin, ce, hfin, hce, hreg, hnr, hrows⟩ := h hbad'
          simp only [Bool.false_eq_true, ite_false, List.append_nil, List.nil_append] at hreg hrows
          obtain ⟨-, rfl⟩ := hnr rfl
          refine ⟨fin, [], hfin, by simp, ?_, by simp, ?_⟩
          · simp [frames, hreg]
          · simp [hrows]
    · rw [tick0_t2] at hbad' ⊢
      obtain ⟨fin, ce, hfin, hce, hreg, hnr, hrows⟩ := h hbad'
      simp only [ite_true, List.append_nil] at hreg hrows
      refine ⟨fin ++ [ce], [], ?_, by simp, ?_, by simp, ?_⟩
      · intro r hr p hp
        rcases List.mem_append.mp hr with hr | hr
        · exact hfin r hr p hp
        · rw [List.mem_singleton] at hr; subst hr; exact hce p hp
      · simp [outer, hreg]
      · simp [hrows]
  · rcases popFrame_cases cb with hf | ⟨p, rest, hcb', hpf⟩
    · exfalso
      simp [tick0, nBad0, t1, t3, curE, hcb, hf] at hbad'
    · subst hcb'
      rw [tick0_t1] at hbad' ⊢
      have hb : bad = false ∧ badOf p = false := by simpa using hbad'
      obtain ⟨fin, ce, hfin, hce, hreg, hnr, hrows⟩ := h hb.1
      cases inRow
      · exact absurd (hnr rfl).1 hcb
      · simp only [ite_true] at hreg hrows
        refine ⟨fin, ce ++ [p], hfin, ?_, ?_, by simp, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hce q hq
          · rw [List.mem_singleton] at hq; subst hq; exact hb.2
        · simp [frames_append, frames_cons, hreg]
        · simp [hrows]

theorem inv0_iter (reg0 : List Bool) (s : St0) (h : Inv0 reg0 s) (n : ℕ) :
    Inv0 reg0 (tick0^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact inv0_step _ _ ih

/-- The initial state of the row-reading machine, carrying the entries `lh` of the first row and
the padding `fuel` of the next machine; `bad0` starts it with a mismatch already recorded. -/
def init0 (r : RawBits) (lh : List E) (fuel : RawBits) (bad0 : Bool) : St0 :=
  ⟨r, ⟨[]⟩, [], false, bad0, (⟨r.bits ++ r.bits ++ r.bits⟩, lh, fuel)⟩

/-- Run the row-reading machine for as many steps as its state has bits. -/
def run0 (b : St0) : St0 := tick0^[(bitEncode b).length + 1] b

/-- Whether the machine has read everything without a mismatch. -/
def done0 (s : St0) : Bool := regE s && curE s && !s.inRow && !s.bad

theorem tick0_bad (s : St0) (h : s.bad = true) : (tick0 s).bad = true := by
  simp [tick0, nBad0, h]

theorem tick0_iter_bad (s : St0) (h : s.bad = true) (n : ℕ) : (tick0^[n] s).bad = true := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact tick0_bad _ ih

theorem run0_sound (r : RawBits) (lh : List E) (fuel : RawBits) (bad0 : Bool)
    (h : done0 (run0 (init0 r lh fuel bad0)) = true) :
    bad0 = false ∧ ∃ fin : List (List (List Bool)), r.bits = outer fin ∧
      (∀ x ∈ fin, ∀ p ∈ x, badOf p = false) ∧
      (run0 (init0 r lh fuel bad0)).rows = (fin.map fun x => x.map classOf).reverse := by
  unfold done0 at h
  obtain ⟨⟨⟨hr, hc⟩, hi⟩, hb⟩ := (show ((_ ∧ _) ∧ _) ∧ _ by simpa [regE, curE] using h)
  have hb0 : bad0 = false := by
    by_contra hne
    have hne' : bad0 = true := by simpa using hne
    have := tick0_iter_bad (init0 r lh fuel bad0) hne'
      ((bitEncode (init0 r lh fuel bad0)).length + 1)
    change (run0 (init0 r lh fuel bad0)).bad = true at this
    rw [hb] at this
    exact Bool.false_ne_true this
  refine ⟨hb0, ?_⟩
  subst hb0
  obtain ⟨rb⟩ := r
  have hI := inv0_iter rb (init0 ⟨rb⟩ lh fuel false)
    (inv0_init rb (⟨rb ++ rb ++ rb⟩, lh, fuel)) ((bitEncode (init0 ⟨rb⟩ lh fuel false)).length + 1)
  change Inv0 rb (run0 (init0 ⟨rb⟩ lh fuel false)) at hI
  obtain ⟨fin, ce, hfin, hce, hreg, hnr, hrows⟩ := hI hb
  refine ⟨fin, ?_, hfin, ?_⟩
  · simpa [hi, hr] using hreg
  · simpa [hi] using hrows

theorem frames_length_le (r : List (List Bool)) : r.length ≤ (frames r).length := by
  induction r with
  | nil => simp
  | cons p r ih =>
    rw [frames_cons, List.length_append, List.length_cons]
    have : 1 ≤ (delimit p).length := by simp [length_delimit]
    omega

theorem rowTicks0_le (fin : List (List (List Bool))) : rowTicks0 fin ≤ 2 * (outer fin).length := by
  induction fin with
  | nil => simp [rowTicks0, outer]
  | cons r fin ih =>
    have h1 := frames_length_le r
    have : rowTicks0 (r :: fin) = rowTicks0 fin + (r.length + 2) := by
      simp [rowTicks0]; omega
    have h2 : (outer (r :: fin)).length = (outer fin).length + (2 * (frames r).length + 1) := by
      simp [outer, length_delimit]; omega
    omega

theorem run0_complete (rb : List Bool) (lh : List E) (fuel : RawBits)
    (fin : List (List (List Bool))) (hr : rb = outer fin)
    (hok : ∀ x ∈ fin, ∀ p ∈ x, badOf p = false) :
    run0 (init0 ⟨rb⟩ lh fuel false) = ⟨⟨[]⟩, ⟨[]⟩, (fin.map fun x => x.map classOf).reverse,
      false, false, (⟨rb ++ rb ++ rb⟩, lh, fuel)⟩ := by
  subst hr
  have hlen : rowTicks0 fin ≤ (bitEncode (init0 ⟨outer fin⟩ lh fuel false)).length + 1 := by
    have h1 := rowTicks0_le fin
    have h2 : 3 * (outer fin).length ≤ (bitEncode (init0 ⟨outer fin⟩ lh fuel false)).length := by
      simp [init0, bitEncode_St0, St0.toT, bitEncode_raw, len_pair, len_bool]
      omega
    omega
  have hb : (fin.any fun x => x.any badOf) = false := by
    simp only [List.any_eq_false, Bool.not_eq_true]
    intro x hx p hp
    exact hok x hx p hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hlen
  unfold run0
  rw [hk, Function.iterate_add_apply]
  have := run0_rows fin [] [] false (⟨outer fin ++ outer fin ++ outer fin⟩, lh, fuel)
  have e : init0 ⟨outer fin⟩ lh fuel false =
      ⟨⟨outer fin ++ []⟩, ⟨[]⟩, [], false, false,
        (⟨outer fin ++ outer fin ++ outer fin⟩, lh, fuel)⟩ := by
    simp [init0]
  rw [e, this]
  simp [hb, run0_done]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
