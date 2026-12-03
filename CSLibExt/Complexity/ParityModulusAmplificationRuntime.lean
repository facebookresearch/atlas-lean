/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.ExactStackEmbedding
public import CSLibExt.Complexity.ParityModulusAmplification
public import MathlibExt.Computability.Complexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype

/-!
# Bit-machine runtime of parity modulus amplification

The input contains a delimited unary modulus parameter followed by a counted
preorder formula stream. The machine reads the parameter, computes the number
of rounds by halving, and repeatedly writes the next coded formula. The proof
accounts for staging, copying, clearing temporary stacks, and moving the output
back to the input stack after each round, including the final one.

The deterministic polynomial bound in `isPolyTime_amplify` is in the number of
input bits, with the parameter written in unary. It is not a bound in the bit
length of a binary encoding of the parameter.
-/

@[expose] public section

namespace Cslib.Complexity.ParityModulusAmplification.Runtime

open Turing MetaMathlibExt.TM2Program

/-- Stacks of the unary prefix reader. -/
inductive HeaderStack where
  | input
  | count
  deriving DecidableEq, Inhabited

/-- Continuation labels of the unary prefix reader. -/
inductive HeaderLabel where
  | read
  | done
  deriving DecidableEq, Inhabited

/-- A prefix of `n` true symbols terminated by one false symbol. -/
def header (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Stack contents consist of the unread input and the count accumulated so far. -/
def headerStacks (input counter : List Bool) : HeaderStack → List Bool
  | .input => input
  | .count => counter

/-- A prefix-reading configuration with its current label, last popped symbol, unread
input and most-recent-first unary counter stack. -/
def headerCfg (l : HeaderLabel) (bit : Option Bool) (input count : List Bool) :
    TM2.Cfg (fun _ : HeaderStack => Bool) HeaderLabel (Option Bool) :=
  ⟨some l, bit, headerStacks input count⟩

/-- A fixed instruction consumes a bit, adds a counter symbol if it is true, and otherwise
passes to the continuation. `Option Bool` holds the most recent pop. -/
def headerMachine : HeaderLabel →
    TM2.Stmt (fun _ : HeaderStack => Bool) HeaderLabel (Option Bool)
  | .read => .pop .input (fun _ b => b) (.branch (· == some true)
      (.push .count (fun _ => true) (.goto fun _ => .read)) (.goto fun _ => .done))
  | .done => .halt

private theorem headerStep_true (v : Option Bool) (inp cnt : List Bool) :
    TM2.step headerMachine (headerCfg .read v (true :: inp) cnt) =
      some (headerCfg .read (some true) inp (true :: cnt)) := by
  change some (TM2.stepAux (headerMachine .read) v (headerStacks (true :: inp) cnt)) = _
  congr 1
  have h₁ : Function.update (headerStacks (true :: inp) cnt) .input inp = headerStacks inp cnt := by
    funext k; cases k <;> simp [headerStacks, Function.update]
  have h₂ : Function.update (headerStacks inp cnt) .count (true :: cnt) =
      headerStacks inp (true :: cnt) := by
    funext k; cases k <;> simp [headerStacks, Function.update]
  change TM2.Cfg.mk (some HeaderLabel.read) (some true)
    (Function.update (Function.update (headerStacks (true :: inp) cnt) .input inp) .count
      (true :: (Function.update (headerStacks (true :: inp) cnt) .input inp) .count)) = _
  rw [h₁]
  change TM2.Cfg.mk (some HeaderLabel.read) (some true)
    (Function.update (headerStacks inp cnt) .count (true :: cnt)) = _
  rw [h₂]
  rfl

private theorem headerStep_false (v : Option Bool) (inp cnt : List Bool) :
    TM2.step headerMachine (headerCfg .read v (false :: inp) cnt) =
      some (headerCfg .done (some false) inp cnt) := by
  change some (TM2.stepAux (headerMachine .read) v (headerStacks (false :: inp) cnt)) = _
  congr 1
  have h : Function.update (headerStacks (false :: inp) cnt) .input inp = headerStacks inp cnt := by
    funext k; cases k <;> simp [headerStacks, Function.update]
  change TM2.Cfg.mk (some HeaderLabel.done) (some false)
    (Function.update (headerStacks (false :: inp) cnt) .input inp) = _
  rw [h]
  rfl

private theorem unary_shift (n : ℕ) (acc : List Bool) :
    List.replicate n true ++ true :: acc = true :: (List.replicate n true ++ acc) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append] using congrArg (true :: ·) ih

/-- The reader consumes the prefix and separator in exactly `n + 1` transitions, leaving the
entire suffix untouched and prepending the unary value to the counter stack. -/
theorem headerMachine_run (n : ℕ) (v : Option Bool) (tail acc : List Bool) :
    Run headerMachine (n + 1)
      (headerCfg .read v (header n ++ tail) acc)
      (headerCfg .done (some false) tail (List.replicate n true ++ acc)) := by
  induction n generalizing v acc with
  | zero =>
    exact Run.head (headerStep_false v tail acc) (Run.zero _)
  | succ n ih =>
    change Run headerMachine (n + 1 + 1)
      (headerCfg .read v (true :: (header n ++ tail)) acc)
      (headerCfg .done (some false) tail (true :: (List.replicate n true ++ acc)))
    have h := Run.head (headerStep_true v (header n ++ tail) acc) (ih (some true) (true :: acc))
    rw [unary_shift] at h
    exact h


open Cslib.Complexity

/-- Decode one unary count from the start of a bitstring. -/
def takeHeader : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (takeHeader rest).map fun p => (p.1 + 1, p.2)

@[simp] theorem takeHeader_header (n : ℕ) (rest : List Bool) :
    takeHeader (header n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (takeHeader (header n ++ rest)).map _ = _
    rw [ih]
    rfl

/-- Serialized preorder tree. Variable leaves are the sole variable-width tokens; their
three-bit tag is followed by a unary index and its delimiter. -/
def encodeBody {n : ℕ} : BooleanFormula n → List Bool
  | .input i => false :: false :: false :: header i.val
  | .const false => [false, false, true]
  | .const true => [false, true, false]
  | .not g => false :: true :: true :: encodeBody g
  | .and g h => true :: false :: false :: (encodeBody g ++ encodeBody h)
  | .or g h => true :: false :: true :: (encodeBody g ++ encodeBody h)

/-- Parse one preorder tree with bounded nesting. An index outside the announced arity
is invalid. The parser returns the unused suffix so that a binary node can parse both operands. -/
def decodeBody (n : ℕ) : ℕ → List Bool → Option (BooleanFormula n × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest => do
      let (i, rest) ← takeHeader rest
      if hi : i < n then some (.input ⟨i, hi⟩, rest) else none
  | _ + 1, false :: false :: true :: rest => some (.const false, rest)
  | _ + 1, false :: true :: false :: rest => some (.const true, rest)
  | fuel + 1, false :: true :: true :: rest => do
      let (g, rest) ← decodeBody n fuel rest
      return (.not g, rest)
  | fuel + 1, true :: false :: false :: rest => do
      let (g, middle) ← decodeBody n fuel rest
      let (h, rest) ← decodeBody n fuel middle
      return (.and g h, rest)
  | fuel + 1, true :: false :: true :: rest => do
      let (g, middle) ← decodeBody n fuel rest
      let (h, rest) ← decodeBody n fuel middle
      return (.or g h, rest)
  | _ + 1, _ => none

/-- Every encoded body can be parsed with one unit of fuel per gate and one for a leaf;
parsing preserves arbitrary trailing bits. -/
theorem decodeBody_encodeBody {n : ℕ} (f : BooleanFormula n) (fuel : ℕ)
    (hf : f.size < fuel) (rest : List Bool) :
    decodeBody n fuel (encodeBody f ++ rest) = some (f, rest) := by
  induction f generalizing fuel rest with
  | input i =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [decodeBody, encodeBody, i.isLt]
  | const b => cases fuel <;> cases b <;> simp_all [BooleanFormula.size, decodeBody, encodeBody]
  | not g ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hg : g.size < k := by simp only [BooleanFormula.size] at hf; omega
      simp [decodeBody, encodeBody, ih k hg]
  | and g h ig ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hg : g.size < k := by simp only [BooleanFormula.size] at hf; omega
      have hh : h.size < k := by simp only [BooleanFormula.size] at hf; omega
      simp [decodeBody, encodeBody, List.append_assoc, ig k hg, ih k hh]
  | or g h ig ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hg : g.size < k := by simp only [BooleanFormula.size] at hf; omega
      have hh : h.size < k := by simp only [BooleanFormula.size] at hf; omega
      simp [decodeBody, encodeBody, List.append_assoc, ig k hg, ih k hh]

/-- The encoded body has strictly more bits than the number of its internal gates. -/
theorem size_lt_length_encodeBody {n : ℕ} (f : BooleanFormula n) :
    f.size < (encodeBody f).length := by
  induction f with
  | input i => simp [BooleanFormula.size, encodeBody]
  | const b => cases b <;> simp [BooleanFormula.size, encodeBody]
  | not g ih => simp only [BooleanFormula.size, encodeBody, List.length_cons]; omega
  | and g h ig ih => simp only [BooleanFormula.size, encodeBody, List.length_cons,
      List.length_append]; omega
  | or g h ig ih => simp only [BooleanFormula.size, encodeBody, List.length_cons,
      List.length_append]; omega


open Cslib.Complexity.ParityModulusAmplification (Formula weight)

/-- The unary arity header records all assignment variables, including unused ones. -/
def encodeFormula (f : Formula) : List Bool := header f.arity ++ encodeBody f.body

/-- Parse one whole encoded formula, rejecting any trailing junk. -/
def decodeFormula (bits : List Bool) : Option Formula := do
  let (arity, rest) ← takeHeader bits
  let (body, rest') ← decodeBody arity rest.length rest
  if rest'.isEmpty then some ⟨arity, body⟩ else none

@[simp] theorem decodeFormula_encodeFormula (f : Formula) :
    decodeFormula (encodeFormula f) = some f := by
  cases f with
  | mk n g =>
    unfold decodeFormula encodeFormula
    rw [takeHeader_header]
    change (do
      let (body, rest') ← decodeBody n (encodeBody g).length (encodeBody g)
      if rest'.isEmpty then some (Formula.mk n body) else none) = _
    have h := decodeBody_encodeBody g (encodeBody g).length (size_lt_length_encodeBody g) []
    rw [List.append_nil] at h
    rw [h]
    rfl

/-- A formula's unary arity header followed by its preorder body encoding, with a decoder
that recovers the formula from that bitstring. -/
@[instance_reducible] def formulaEncoding : MetaMathlibExt.BitstringEncoding Formula where
  encode := encodeFormula
  decode := decodeFormula
  decode_encode := decodeFormula_encodeFormula

/-- Each token has at most `n+4` bits, and the number of tokens is at most twice the number
of gates plus one. -/
theorem length_encodeBody_le {n : ℕ} (g : BooleanFormula n) :
    (encodeBody g).length ≤ (n + 4) * (2 * g.size + 1) := by
  induction g with
  | input i => simp [encodeBody, BooleanFormula.size, header]
  | const b => cases b <;> simp [encodeBody, BooleanFormula.size]
  | not g ih =>
    simp only [encodeBody, BooleanFormula.size, List.length_cons]
    nlinarith
  | and g h ig ih =>
    simp only [encodeBody, BooleanFormula.size, List.length_cons, List.length_append]
    nlinarith
  | or g h ig ih =>
    simp only [encodeBody, BooleanFormula.size, List.length_cons, List.length_append]
    nlinarith

/-- Input bit length controls the charged formula weight, including the arity. -/
theorem weight_le_length_encodeFormula (f : Formula) : weight f ≤ (encodeFormula f).length := by
  have h := size_lt_length_encodeBody f.body
  simp only [weight, encodeFormula, header, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

/-- With unary indices the fixed preorder bit encoding still has polynomial length. -/
theorem length_encodeFormula_le (f : Formula) :
    (encodeFormula f).length ≤ 2 * (weight f + 4) ^ 2 := by
  have h := length_encodeBody_le f.body
  simp only [weight, encodeFormula, header, List.length_append, List.length_replicate,
    List.length_singleton]
  nlinarith


/-- Logical frames of the preorder bit stream. A variable is a unary index; all other frames
are fixed three-bit tags. -/
inductive Frame where
  | var (i : ℕ)
  | lit (b : Bool)
  | not
  | and
  | or
  deriving DecidableEq

/-- Flatten a stock formula to the sequence of preorder frames without evaluating it. -/
def frames {n : ℕ} : BooleanFormula n → List Frame
  | .input i => [.var i.val]
  | .const b => [.lit b]
  | .not g => .not :: frames g
  | .and g h => .and :: (frames g ++ frames h)
  | .or g h => .or :: (frames g ++ frames h)

/-- The checked bit representation of one frame. -/
def Frame.bits : Frame → List Bool
  | .var i => false :: false :: false :: header i
  | .lit false => [false, false, true]
  | .lit true => [false, true, false]
  | .not => [false, true, true]
  | .and => [true, false, false]
  | .or => [true, false, true]

/-- Concatenate the bit representations of consecutive logical frames. -/
def bitsOf (xs : List Frame) : List Bool := xs.flatMap Frame.bits

@[simp] theorem bitsOf_nil : bitsOf [] = [] := rfl
@[simp] theorem bitsOf_cons (a : Frame) (xs : List Frame) :
    bitsOf (a :: xs) = a.bits ++ bitsOf xs := rfl
@[simp] theorem bitsOf_append (xs ys : List Frame) :
    bitsOf (xs ++ ys) = bitsOf xs ++ bitsOf ys := by simp [bitsOf]

/-- The frame and tree encodings agree exactly, including all delimiters. -/
theorem bitsOf_frames {n : ℕ} (g : BooleanFormula n) : bitsOf (frames g) = encodeBody g := by
  induction g with
  | input i => simp [frames, Frame.bits, encodeBody]
  | const b => cases b <;> simp [frames, Frame.bits, encodeBody]
  | not g ih => simp [frames, Frame.bits, encodeBody, ih]
  | and g h ig ih => simp [frames, Frame.bits, encodeBody, ig, ih]
  | or g h ig ih => simp [frames, Frame.bits, encodeBody, ig, ih]

/-- Add a uniform offset to an index frame, leaving tags untouched. -/
def Frame.shift (off : ℕ) : Frame → Frame
  | .var i => .var (off + i)
  | a => a

/-- A rename adding `off` is implemented by changing exactly the index frames. -/
theorem frames_rename_offset {n m : ℕ} (g : BooleanFormula n) (embed : Fin n → Fin m)
    (off : ℕ) (h : ∀ i, (embed i).val = off + i.val) :
    frames (rename g embed) = (frames g).map (Frame.shift off) := by
  induction g with
  | input i => simp [rename, BooleanFormula.subst, frames, Frame.shift, h]
  | const b => simp [rename, BooleanFormula.subst, frames, Frame.shift]
  | not g ih =>
    change .not :: frames (rename g embed) = _
    simp [frames, Frame.shift, ih]
  | and g h ig ih =>
    change .and :: (frames (rename g embed) ++ frames (rename h embed)) = _
    simp [frames, Frame.shift, ig, ih]
  | or g h ig ih =>
    change .or :: (frames (rename g embed) ++ frames (rename h embed)) = _
    simp [frames, Frame.shift, ig, ih]


/-- Generate zero tests for the consecutive indices `start, …, start + count - 1`. -/
def guardFrames (start : ℕ) : ℕ → List Frame
  | 0 => [.lit true]
  | count + 1 => .and :: .not :: .var start :: guardFrames (start + 1) count

private theorem frames_foldr_zero {n m : ℕ} (idx : Fin n → Fin m) (xs : List (Fin n)) :
    frames (xs.foldr (fun i (f : BooleanFormula m) => .and (.not (.input (idx i))) f)
      (.const true)) =
        xs.foldr (fun i fs => .and :: .not :: .var (idx i).val :: fs) [.lit true] := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [frames, ih]

private theorem consecutive_foldr {n : ℕ} (start : ℕ) :
    (List.finRange n).foldr (fun i fs => .and :: .not :: .var (start + i.val) :: fs) [.lit true] =
      guardFrames start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, guardFrames]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have he (i : Fin n) : start + (i.val + 1) = start + 1 + i.val := by omega
    simp only [he, ih]

/-- The stock inactive-variable test expands to the same index-tag stream. -/
theorem frames_zeroTests {n m : ℕ} (idx : Fin n → Fin m) (start : ℕ)
    (h : ∀ i, (idx i).val = start + i.val) :
    frames (zeroTests idx) = guardFrames start n := by
  rw [zeroTests, frames_foldr_zero]
  simp only [h, consecutive_foldr]

/-- Arity and flat preorder frames suffice for the streaming construction. -/
structure FrameFormula where
  /-- The assignment-universe size. -/
  arity : ℕ
  /-- The preorder frame stream. -/
  stream : List Frame
  deriving DecidableEq

/-- Project a stock formula to a flat frame representation with its explicit arity. -/
def toFrames (f : Formula) : FrameFormula := ⟨f.arity, frames f.body⟩

/-- The product writer emits an AND tag and two copies, shifting only the right operand. -/
def FrameFormula.mul (x y : FrameFormula) : FrameFormula :=
  ⟨x.arity + y.arity, .and :: (x.stream ++ y.stream.map (Frame.shift x.arity))⟩

/-- The sum writer emits a selecting OR, two guard blocks and a shifted right operand. -/
def FrameFormula.add (x y : FrameFormula) : FrameFormula :=
  let s := x.arity + y.arity
  ⟨s + 1,
    [.or, .and, .not, .var s, .and] ++ x.stream ++ guardFrames x.arity y.arity ++
      [.and, .var s, .and] ++ guardFrames 0 x.arity ++ y.stream.map (Frame.shift x.arity)⟩

private theorem frames_rename_zero {n m : ℕ} (g : BooleanFormula n) (idx : Fin n → Fin m)
    (h : ∀ i, (idx i).val = i.val) : frames (rename g idx) = frames g := by
  rw [frames_rename_offset g idx 0 (by simpa using h)]
  have hzero : Frame.shift 0 = id := by funext x; cases x <;> simp [Frame.shift]
  simp [hzero]

/-- The logical product writer is exactly the flattening of the stock formula construction. -/
theorem toFrames_multiply (f g : Formula) :
    toFrames (multiply f g) = (toFrames f).mul (toFrames g) := by
  have h₁ : ∀ i : Fin f.arity, (Fin.castAdd g.arity i).val = i.val := fun _ => rfl
  have h₂ : ∀ j : Fin g.arity, (Fin.natAdd f.arity j).val = f.arity + j.val := fun _ => rfl
  simp [toFrames, multiply, FrameFormula.mul, frames, frames_rename_zero _ _ h₁,
    frames_rename_offset _ _ _ h₂]

/-- The logical sum writer is exactly the flattening of the stock formula construction. -/
theorem toFrames_add (f g : Formula) : toFrames (add f g) = (toFrames f).add (toFrames g) := by
  let l : Fin f.arity → Fin (f.arity + g.arity + 1) := fun i =>
    Fin.castAdd 1 (Fin.castAdd g.arity i)
  let r : Fin g.arity → Fin (f.arity + g.arity + 1) := fun j =>
    Fin.castAdd 1 (Fin.natAdd f.arity j)
  let ss : BooleanFormula (f.arity + g.arity + 1) := .input (Fin.natAdd (f.arity + g.arity) 0)
  change FrameFormula.mk (f.arity + g.arity + 1)
    (frames (.or (.and (.not ss) (.and (rename f.body l) (zeroTests r)))
      (.and ss (.and (zeroTests l) (rename g.body r))))) = _
  have hl (i) : (l i).val = i.val := rfl
  have hr (i) : (r i).val = f.arity + i.val := rfl
  have h₁ := frames_rename_zero f.body l hl
  have h₂ := frames_rename_offset g.body r f.arity hr
  have h₃ := frames_zeroTests l 0 (by simpa using hl)
  have h₄ := frames_zeroTests r f.arity hr
  simp [FrameFormula.add, toFrames, ss, frames, h₁, h₂, h₃, h₄, List.append_assoc]

/-- One streaming round uses the same seven independent copies and two selected products. -/
def FrameFormula.round (x : FrameFormula) : FrameFormula :=
  let square := x.mul x
  let cube := square.mul x
  let fourth := square.mul square
  ((toFrames fourChoices).mul cube).add ((toFrames threeChoices).mul fourth)

/-- The flat streaming recipe writes exactly the logical frames of one amplification round. -/
theorem toFrames_round (f : Formula) : toFrames (round f) = (toFrames f).round := by
  simp only [round, FrameFormula.round, toFrames_multiply, toFrames_add]


/-- Bit stacks of the variable-index shifter. Offset is restored after writing its symbols. -/
inductive ShiftStack where
  | input
  | offset
  | temp
  | output
  deriving DecidableEq, Inhabited

/-- Labels of the variable-index shifter. -/
inductive ShiftLabel where
  | copyOffset
  | restoreOffset
  | copyIndex
  | done
  deriving DecidableEq, Inhabited

/-- The input, preserved offset, temporary replay stack and reversed output. -/
def shiftStacks (input offset temp output : List Bool) : ShiftStack → List Bool
  | .input => input
  | .offset => offset
  | .temp => temp
  | .output => output

/-- Configuration for the current shift phase. -/
def shiftCfg (l : ShiftLabel) (flag : Option Bool) (i o t y : List Bool) :
    TM2.Cfg (fun _ : ShiftStack => Bool) ShiftLabel (Option Bool) :=
  ⟨some l, flag, shiftStacks i o t y⟩

/-- Copy a unary offset into output, restore the offset, then stream the index and delimiter. -/
def shiftMachine : ShiftLabel →
    TM2.Stmt (fun _ : ShiftStack => Bool) ShiftLabel (Option Bool)
  | .copyOffset => .pop .offset (fun _ v => v) (.branch Option.isSome
      (.push .temp (fun _ => true) (.push .output (fun _ => true) (.goto fun _ => .copyOffset)))
      (.goto fun _ => .restoreOffset))
  | .restoreOffset => .pop .temp (fun _ v => v) (.branch Option.isSome
      (.push .offset (fun _ => true) (.goto fun _ => .restoreOffset)) (.goto fun _ => .copyIndex))
  | .copyIndex => .pop .input (fun _ v => v) (.branch (· == some true)
      (.push .output (fun _ => true) (.goto fun _ => .copyIndex))
      (.push .output (fun _ => false) (.goto fun _ => .done)))
  | .done => .halt

private theorem updInput (i o t y i' : List Bool) :
    Function.update (shiftStacks i o t y) .input i' = shiftStacks i' o t y := by
  funext k; cases k <;> simp [shiftStacks, Function.update]

private theorem updOffset (i o t y o' : List Bool) :
    Function.update (shiftStacks i o t y) .offset o' = shiftStacks i o' t y := by
  funext k; cases k <;> simp [shiftStacks, Function.update]

private theorem updTemp (i o t y t' : List Bool) :
    Function.update (shiftStacks i o t y) .temp t' = shiftStacks i o t' y := by
  funext k; cases k <;> simp [shiftStacks, Function.update]

private theorem updOutput (i o t y y' : List Bool) :
    Function.update (shiftStacks i o t y) .output y' = shiftStacks i o t y' := by
  funext k; cases k <;> simp [shiftStacks, Function.update]

private theorem copyOffset_true (v : Option Bool) (i o t y : List Bool) :
    TM2.step shiftMachine (shiftCfg .copyOffset v i (true :: o) t y) =
      some (shiftCfg .copyOffset (some true) i o (true :: t) (true :: y)) := by
  change some (TM2.Cfg.mk (some ShiftLabel.copyOffset) (some true)
    (Function.update (Function.update (Function.update (shiftStacks i (true :: o) t y)
      .offset o) .temp (true :: t)) .output (true :: y))) = _
  rw [updOffset, updTemp, updOutput]
  rfl

private theorem copyOffset_nil (v : Option Bool) (i t y : List Bool) :
    TM2.step shiftMachine (shiftCfg .copyOffset v i [] t y) =
      some (shiftCfg .restoreOffset none i [] t y) := by
  change some (TM2.Cfg.mk (some ShiftLabel.restoreOffset) none
    (Function.update (shiftStacks i [] t y) .offset [])) = _
  rw [updOffset]
  rfl

private theorem restoreOffset_true (v : Option Bool) (i o t y : List Bool) :
    TM2.step shiftMachine (shiftCfg .restoreOffset v i o (true :: t) y) =
      some (shiftCfg .restoreOffset (some true) i (true :: o) t y) := by
  change some (TM2.Cfg.mk (some ShiftLabel.restoreOffset) (some true)
    (Function.update (Function.update (shiftStacks i o (true :: t) y) .temp t)
      .offset (true :: o))) = _
  rw [updTemp, updOffset]
  rfl

private theorem restoreOffset_nil (v : Option Bool) (i o y : List Bool) :
    TM2.step shiftMachine (shiftCfg .restoreOffset v i o [] y) =
      some (shiftCfg .copyIndex none i o [] y) := by
  change some (TM2.Cfg.mk (some ShiftLabel.copyIndex) none
    (Function.update (shiftStacks i o [] y) .temp [])) = _
  rw [updTemp]
  rfl

private theorem copyIndex_true (v : Option Bool) (i o t y : List Bool) :
    TM2.step shiftMachine (shiftCfg .copyIndex v (true :: i) o t y) =
      some (shiftCfg .copyIndex (some true) i o t (true :: y)) := by
  change some (TM2.Cfg.mk (some ShiftLabel.copyIndex) (some true)
    (Function.update (Function.update (shiftStacks (true :: i) o t y) .input i)
      .output (true :: y))) = _
  rw [updInput, updOutput]
  rfl

private theorem copyIndex_false (v : Option Bool) (i o t y : List Bool) :
    TM2.step shiftMachine (shiftCfg .copyIndex v (false :: i) o t y) =
      some (shiftCfg .done (some false) i o t (false :: y)) := by
  change some (TM2.Cfg.mk (some ShiftLabel.done) (some false)
    (Function.update (Function.update (shiftStacks (false :: i) o t y) .input i)
      .output (false :: y))) = _
  rw [updInput, updOutput]
  rfl

private theorem copyOffset_run (k : ℕ) (v : Option Bool) (i t y : List Bool) :
    Run shiftMachine (k + 1)
      (shiftCfg .copyOffset v i (List.replicate k true) t y)
      (shiftCfg .restoreOffset none i [] (List.replicate k true ++ t)
        (List.replicate k true ++ y)) := by
  induction k generalizing v t y with
  | zero => exact Run.head (copyOffset_nil v i t y) (Run.zero _)
  | succ k ih =>
    have h := Run.head (copyOffset_true v i (List.replicate k true) t y)
      (ih (some true) (true :: t) (true :: y))
    rw [unary_shift k t, unary_shift k y] at h
    exact h

private theorem restoreOffset_run (k : ℕ) (v : Option Bool) (i o y : List Bool) :
    Run shiftMachine (k + 1)
      (shiftCfg .restoreOffset v i o (List.replicate k true) y)
      (shiftCfg .copyIndex none i (List.replicate k true ++ o) [] y) := by
  induction k generalizing v o with
  | zero => exact Run.head (restoreOffset_nil v i o y) (Run.zero _)
  | succ k ih =>
    have h := Run.head (restoreOffset_true v i o (List.replicate k true) y)
      (ih (some true) (true :: o))
    rw [unary_shift k o] at h
    exact h

private theorem copyIndex_run (n : ℕ) (v : Option Bool) (i o t y : List Bool) :
    Run shiftMachine (n + 1)
      (shiftCfg .copyIndex v (header n ++ i) o t y)
      (shiftCfg .done (some false) i o t (false :: (List.replicate n true ++ y))) := by
  induction n generalizing v y with
  | zero => exact Run.head (copyIndex_false v i o t y) (Run.zero _)
  | succ n ih =>
    have h := Run.head (copyIndex_true v (header n ++ i) o t y) (ih (some true) (true :: y))
    rw [unary_shift n y] at h
    exact h

/-- The index shifter consumes `header n` and writes the reversal of `header (k+n)`, preserving
both the unread suffix and the original offset and leaving temporary storage empty. -/
theorem shiftMachine_run (k n : ℕ) (v : Option Bool) (i y : List Bool) :
    Run shiftMachine (2 * k + n + 3)
      (shiftCfg .copyOffset v (header n ++ i) (List.replicate k true) [] y)
      (shiftCfg .done (some false) i (List.replicate k true) []
        (false :: (List.replicate (k + n) true ++ y))) := by
  have hk := copyOffset_run k v (header n ++ i) [] y
  rw [List.append_nil] at hk
  have hr := restoreOffset_run k none (header n ++ i) [] (List.replicate k true ++ y)
  rw [List.append_nil] at hr
  have hn := copyIndex_run n none i (List.replicate k true) [] (List.replicate k true ++ y)
  have h := (hk.trans hr).trans hn
  rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm n k] at h
  exact h.of_eq (by omega)


open MetaMathlibExt.TM2Embedding

/-- Control labels for copying the three-bit frame tag, then shifting a variable payload. -/
inductive FrameCopyLabel where
  | first
  | second (a : Bool)
  | third (a b : Bool)
  | index (label : ShiftLabel)
  deriving DecidableEq, Inhabited

private def sameShiftStacks : SEmb (fun _ : ShiftStack => Bool) (fun _ : ShiftStack => Bool) :=
  ⟨id, fun _ _ h => h, fun _ => Equiv.refl Bool⟩

private def copyFrameBit (next : Bool → FrameCopyLabel) :
    TM2.Stmt (fun _ : ShiftStack => Bool) FrameCopyLabel (Option Bool) :=
  .pop .input (fun _ bit => bit) (.push .output (fun bit => bit.getD false)
    (.goto fun bit => next (bit.getD false)))

private def afterTag (a b c : Bool) : FrameCopyLabel :=
  if a || b || c then .index .done else .index .copyOffset

/-- Copy the frame tag and run the unary index shifter only for the variable tag `000`. -/
private def copyFrameMachine : FrameCopyLabel →
    TM2.Stmt (fun _ : ShiftStack => Bool) FrameCopyLabel (Option Bool)
  | .first => copyFrameBit .second
  | .second a => copyFrameBit (.third a)
  | .third a b => copyFrameBit (afterTag a b)
  | .index l => mapS sameShiftStacks FrameCopyLabel.index (shiftMachine l)

/-- One configuration of the frame copier, with separate input, offset, scratch and output. -/
def frameCopyCfg (label : FrameCopyLabel) (flag : Option Bool)
    (i o t y : List Bool) : TM2.Cfg (fun _ : ShiftStack => Bool) FrameCopyLabel (Option Bool) :=
  ⟨some label, flag, shiftStacks i o t y⟩

private theorem copyFrameBit_run {label : FrameCopyLabel} {next : Bool → FrameCopyLabel}
    (h : copyFrameMachine label = copyFrameBit next) (bit : Bool) (v : Option Bool)
    (i o t y : List Bool) :
    Run copyFrameMachine 1 (frameCopyCfg label v (bit :: i) o t y)
      (frameCopyCfg (next bit) (some bit) i o t (bit :: y)) := by
  apply Run.single
  simp only [h, copyFrameBit, TM2.stepAux, shiftStacks, List.head?_cons, List.tail_cons,
    Option.getD_some, updInput, updOutput, frameCopyCfg]

private theorem copyTag_run (a b c : Bool) (v : Option Bool) (i o t y : List Bool) :
    Run copyFrameMachine 3 (frameCopyCfg .first v (a :: b :: c :: i) o t y)
      (frameCopyCfg (afterTag a b c) (some c) i o t (c :: b :: a :: y)) :=
  ((copyFrameBit_run (label := .first) (next := .second) rfl a v (b :: c :: i) o t y).trans
    (copyFrameBit_run (label := .second a) (next := .third a) rfl b (some a) (c :: i)
      o t (a :: y))).trans
    (copyFrameBit_run (label := .third a b) (next := afterTag a b) rfl c (some b) i o t
      (b :: a :: y))

private theorem agrees (s : ShiftStack → List Bool) : Agree sameShiftStacks s s := by
  intro k
  simp [sameShiftStacks]

private theorem frameTrivial (s t : ShiftStack → List Bool) :
    MetaMathlibExt.TM2Embedding.Frame sameShiftStacks s t := by
  intro k hk
  exact (hk k rfl).elim

private theorem copyIndexPayload_run (k n : Nat) (i y : List Bool) :
    Run copyFrameMachine (2 * k + n + 3)
      (frameCopyCfg (.index .copyOffset) (some false) (header n ++ i)
        (List.replicate k true) [] y)
      (frameCopyCfg (.index .done) (some false) i (List.replicate k true) []
        (false :: (List.replicate (k + n) true ++ y))) := by
  -- The stock exact embedding keeps the same shifter stacks and only changes the label type.
  exact run_embed_exact_of_agree_frame sameShiftStacks FrameCopyLabel.index
    (fun _ => rfl) (shiftMachine_run k n (some false) i y) (agrees _) (agrees _) (frameTrivial _ _)

/-- The variable branch preserves the unread suffix and offset and emits the exact transformed
frame, in reverse order, on the output stack. -/
private theorem copyVariableFrame_run (k n : Nat) (v : Option Bool) (i y : List Bool) :
    Run copyFrameMachine (2 * k + n + 6)
      (frameCopyCfg .first v ((Frame.var n).bits ++ i) (List.replicate k true) [] y)
      (frameCopyCfg (.index .done) (some false) i (List.replicate k true) []
        (((Frame.var (k + n)).bits).reverse ++ y)) := by
  have a := copyTag_run false false false v (header n ++ i) (List.replicate k true) [] y
  have b := copyIndexPayload_run k n i (false :: false :: false :: y)
  have r := (a.trans b).of_eq (show 3 + (2 * k + n + 3) = 2 * k + n + 6 by omega)
  simpa [Frame.bits, header, List.reverse_replicate, List.reverse_append, List.append_assoc] using r

/-- A fixed tag takes three steps, with no changes to offset, scratch, or input after its tag. -/
private theorem copyFixedFrame_run (a b c : Bool) (h : (a || b || c) = true) (v : Option Bool)
    (i o t y : List Bool) : Run copyFrameMachine 3 (frameCopyCfg .first v (a :: b :: c :: i) o t y)
      (frameCopyCfg (.index .done) (some c) i o t (c :: b :: a :: y)) := by
  simpa [afterTag, h] using copyTag_run a b c v i o t y


/-- Exact time of one frame, before the count test and continuation jump. -/
private def frameCost (k : Nat) : Frame → Nat
  | .var n => 2 * k + n + 6
  | _ => 3

private def frameLast : Frame → Bool
  | .var _ => false
  | .lit b => !b
  | .not => true
  | .and => false
  | .or => true

private theorem copyOneFrame_run (k : Nat) (f : Frame) (v : Option Bool) (i y : List Bool) :
    Run copyFrameMachine (frameCost k f)
      (frameCopyCfg .first v (f.bits ++ i) (List.replicate k true) [] y)
      (frameCopyCfg (.index .done) (some (frameLast f)) i (List.replicate k true) []
        ((f.shift k).bits.reverse ++ y)) := by
  cases f with
  | var n => exact copyVariableFrame_run k n v i y
  | lit b =>
    cases b
    · exact copyFixedFrame_run false false true rfl v i (List.replicate k true) [] y
    · exact copyFixedFrame_run false true false rfl v i (List.replicate k true) [] y
  | not => exact copyFixedFrame_run false true true rfl v i (List.replicate k true) [] y
  | and => exact copyFixedFrame_run true false false rfl v i (List.replicate k true) [] y
  | or => exact copyFixedFrame_run true false true rfl v i (List.replicate k true) [] y

private abbrev LoopStack := ShiftStack ⊕ Unit

private inductive FrameLoopLabel where
  | check
  | copy (l : FrameCopyLabel)
  | done
  deriving DecidableEq, Inhabited

private def addCountStack : SEmb (fun _ : ShiftStack => Bool) (fun _ : LoopStack => Bool) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl Bool⟩

private def loopStacks (old : ShiftStack → List Bool) (count : List Bool) :
    LoopStack → List Bool
  | .inl k => old k
  | .inr _ => count

private def loopCfg (l : FrameLoopLabel) (v : Option Bool)
    (i o t y count : List Bool) :
    TM2.Cfg (fun _ : LoopStack => Bool) FrameLoopLabel (Option Bool) :=
  ⟨some l, v, loopStacks (shiftStacks i o t y) count⟩

private def frameLoopMachine : FrameLoopLabel →
    TM2.Stmt (fun _ : LoopStack => Bool) FrameLoopLabel (Option Bool)
  | .check => .pop (.inr ()) (fun _ b => b) (.branch Option.isSome
      (.goto fun _ => .copy .first) (.goto fun _ => .done))
  | .copy (.index .done) => .goto fun _ => .check
  | .copy l => mapS addCountStack FrameLoopLabel.copy (copyFrameMachine l)
  | .done => .halt

private theorem frameLoop_embeds : Embeds addCountStack FrameLoopLabel.copy
    copyFrameMachine frameLoopMachine := by
  intro l
  cases l with
  | first => exact Or.inl rfl
  | second _ => exact Or.inl rfl
  | third _ _ => exact Or.inl rfl
  | index l =>
    cases l
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem countStack_update (s : ShiftStack → List Bool) (p q : List Bool) :
    Function.update (loopStacks s p) (.inr ()) q = loopStacks s q := by
  funext k
  cases k with
  | inl l => simp [Function.update, loopStacks]
  | inr u => cases u; simp [Function.update, loopStacks]

private theorem loopCheck_pos (v : Option Bool) (i o t y count : List Bool) :
    Run frameLoopMachine 1 (loopCfg .check v i o t y (true :: count))
      (loopCfg (.copy .first) (some true) i o t y count) := by
  apply Run.single
  change TM2.Cfg.mk (some (FrameLoopLabel.copy .first)) (some true)
      (Function.update (loopStacks (shiftStacks i o t y) (true :: count)) (.inr ()) count) = _
  rw [countStack_update]
  rfl

private theorem loopCheck_end (v : Option Bool) (i o t y : List Bool) :
    Run frameLoopMachine 1 (loopCfg .check v i o t y []) (loopCfg .done none i o t y []) := by
  apply Run.single
  change TM2.Cfg.mk (some FrameLoopLabel.done) none
      (Function.update (loopStacks (shiftStacks i o t y) []) (.inr ()) []) = _
  rw [countStack_update]
  rfl

private theorem loopCopy_resume (v : Option Bool) (i o t y count : List Bool) :
    Run frameLoopMachine 1 (loopCfg (.copy (.index .done)) v i o t y count)
      (loopCfg .check v i o t y count) := Run.single rfl

private theorem loopCopyOne_run (k : Nat) (f : Frame) (v : Option Bool) (i y count : List Bool) :
    Run frameLoopMachine (frameCost k f)
      (loopCfg (.copy .first) v (f.bits ++ i) (List.replicate k true) [] y count)
      (loopCfg (.copy (.index .done)) (some (frameLast f)) i (List.replicate k true) []
        ((f.shift k).bits.reverse ++ y) count) := by
  let s := shiftStacks (f.bits ++ i) (List.replicate k true) [] y
  let t := shiftStacks i (List.replicate k true) [] ((f.shift k).bits.reverse ++ y)
  have agree : Agree addCountStack s (loopStacks s count) := by
    intro l
    simp [addCountStack, loopStacks]
  obtain ⟨t', hr, ha, hf⟩ := run_embed FrameLoopLabel.copy frameLoop_embeds (frameCost k f)
    (some .first) v s (.index .done) (some (frameLast f)) t (loopStacks s count)
    (copyOneFrame_run k f v i y) agree
  have heq : t' = loopStacks t count := by
    funext l
    cases l with
    | inl a => simpa [addCountStack, loopStacks] using ha a
    | inr u => exact hf (.inr u) (fun _ h => by cases h)
  rw [heq] at hr
  exact hr

/-- Total time of a frame block including the exhausted-count test. -/
private def framesCost (k : Nat) : List Frame → Nat
  | [] => 1
  | f :: fs => 1 + frameCost k f + 1 + framesCost k fs

/-- Copy a counted preorder block, applying one uniform index shift, restoring the offset and
leaving the unread suffix intact. The result is pushed in reverse order; the count is consumed. -/
private theorem frameLoop_run (k : Nat) (fs : List Frame) (v : Option Bool) (i y : List Bool) :
    Run frameLoopMachine (framesCost k fs)
      (loopCfg .check v (bitsOf fs ++ i) (List.replicate k true) [] y
        (List.replicate fs.length true))
      (loopCfg .done none i (List.replicate k true) []
        ((bitsOf (fs.map (Frame.shift k))).reverse ++ y) []) := by
  induction fs generalizing v y with
  | nil => exact loopCheck_end v i (List.replicate k true) [] y
  | cons f fs ih =>
    let count := List.replicate fs.length true
    let inp := bitsOf fs ++ i
    let offset := List.replicate k true
    let out := (f.shift k).bits.reverse ++ y
    have h₀ := loopCheck_pos v (f.bits ++ inp) offset [] y count
    have h₁ := loopCopyOne_run k f (some true) inp y count
    have h₂ := loopCopy_resume (some (frameLast f)) inp offset [] out count
    have h₃ := ih (some (frameLast f)) out
    simpa only [framesCost, bitsOf_cons, List.map_cons, List.reverse_append, List.append_assoc,
      List.length_cons, List.replicate_succ, count, inp, offset, out]
      using ((h₀.trans h₁).trans h₂).trans h₃

/-- Bound the actual number of transitions by the unshifted bits and overhead per frame. -/
private theorem framesCost_le (k : Nat) (fs : List Frame) :
    framesCost k fs ≤ (2 * k + 4) * fs.length + (bitsOf fs).length + 1 := by
  induction fs with
  | nil => simp [framesCost]
  | cons f fs ih =>
    have h : frameCost k f + 2 ≤ 2 * k + 4 + f.bits.length := by
      cases f with
      | var n => simp [frameCost, Frame.bits, header]; omega
      | lit b => cases b <;> simp [frameCost, Frame.bits]
      | not => simp [frameCost, Frame.bits]
      | and => simp [frameCost, Frame.bits]
      | or => simp [frameCost, Frame.bits]
    simp only [framesCost, List.length_cons, Nat.mul_succ, bitsOf_cons, List.length_append]
    omega


/-- Continuation labels for a guard block. The shifter is reused at a live return label. -/
private inductive GuardLabel where
  | check
  | prefix
  | payload
  | shift (l : ShiftLabel)
  | last
  | done
  deriving DecidableEq, Inhabited

private def guardCfg (l : GuardLabel) (v : Option Bool) (i o y count : List Bool) :
    TM2.Cfg (fun _ : LoopStack => Bool) GuardLabel (Option Bool) :=
  ⟨some l, v, loopStacks (shiftStacks i o [] y) count⟩

private def guardPrefix : List Bool :=
  Frame.and.bits ++ Frame.not.bits ++ [false, false, false]

private def guardMachine : GuardLabel →
    TM2.Stmt (fun _ : LoopStack => Bool) GuardLabel (Option Bool)
  | .check => .pop (.inr ()) (fun _ b => b) (.branch Option.isSome
      (.goto fun _ => .prefix) (.goto fun _ => .last))
  | .prefix => emit (.inl .output) guardPrefix .payload
  | .payload => incr (.inl .input) false (.shift .copyOffset)
  | .shift .done => incr (.inl .offset) true .check
  | .shift l => mapS addCountStack GuardLabel.shift (shiftMachine l)
  | .last => emit (.inl .output) (Frame.lit true).bits .done
  | .done => .halt

private theorem guard_embeds : Embeds addCountStack GuardLabel.shift shiftMachine guardMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem guard_upd_input (i o y c i' : List Bool) :
    Function.update (loopStacks (shiftStacks i o [] y) c) (.inl .input) i' =
      loopStacks (shiftStacks i' o [] y) c := by
  funext k
  cases k with
  | inl l => cases l <;> simp [Function.update, loopStacks, shiftStacks]
  | inr u => cases u; simp [Function.update, loopStacks]

private theorem guard_upd_offset (i o y c o' : List Bool) :
    Function.update (loopStacks (shiftStacks i o [] y) c) (.inl .offset) o' =
      loopStacks (shiftStacks i o' [] y) c := by
  funext k
  cases k with
  | inl l => cases l <;> simp [Function.update, loopStacks, shiftStacks]
  | inr u => cases u; simp [Function.update, loopStacks]

private theorem guard_upd_output (i o y c y' : List Bool) :
    Function.update (loopStacks (shiftStacks i o [] y) c) (.inl .output) y' =
      loopStacks (shiftStacks i o [] y') c := by
  funext k
  cases k with
  | inl l => cases l <;> simp [Function.update, loopStacks, shiftStacks]
  | inr u => cases u; simp [Function.update, loopStacks]

private theorem guard_check_one (v : Option Bool) (i o y count : List Bool) :
    Run guardMachine 1 (guardCfg .check v i o y (true :: count))
      (guardCfg .prefix (some true) i o y count) := by
  apply Run.single
  change TM2.Cfg.mk (some GuardLabel.prefix) (some true)
    (Function.update (loopStacks (shiftStacks i o [] y) (true :: count)) (.inr ()) count) = _
  rw [countStack_update]
  rfl

private theorem guard_check_last (v : Option Bool) (i o y : List Bool) :
    Run guardMachine 1 (guardCfg .check v i o y []) (guardCfg .last none i o y []) := by
  apply Run.single
  change TM2.Cfg.mk (some GuardLabel.last) none
    (Function.update (loopStacks (shiftStacks i o [] y) []) (.inr ()) []) = _
  rw [countStack_update]
  rfl

private theorem guard_shift_run (k : Nat) (v : Option Bool) (i y c : List Bool) :
    Run guardMachine (2 * k + 3)
      (guardCfg (.shift .copyOffset) v (header 0 ++ i) (List.replicate k true) y c)
      (guardCfg (.shift .done) (some false) i (List.replicate k true) (false ::
        (List.replicate k true ++ y)) c) := by
  let s := shiftStacks (header 0 ++ i) (List.replicate k true) [] y
  let t := shiftStacks i (List.replicate k true) [] (false :: (List.replicate k true ++ y))
  have agree : Agree addCountStack s (loopStacks s c) := by
    intro l
    simp [addCountStack, loopStacks]
  obtain ⟨w, hw, ha, hf⟩ := run_embed GuardLabel.shift guard_embeds (2 * k + 3)
    (some .copyOffset) v s .done (some false) t (loopStacks s c)
    (by simpa only [Nat.add_zero, shiftCfg, s, t] using shiftMachine_run k 0 v i y) agree
  have heq : w = loopStacks t c := by
    funext l
    cases l with
    | inl a => simpa [addCountStack, loopStacks] using ha a
    | inr u => exact hf (.inr u) (fun _ e => by cases e)
  rw [heq] at hw
  exact hw

private theorem guard_emit_move (k : Nat) (v : Option Bool) (i y c : List Bool) :
    Run guardMachine (2 * k + 7)
      (guardCfg .check v i (List.replicate k true) y (true :: c))
      (guardCfg .check (some false) i (List.replicate (k + 1) true)
        ((bitsOf [Frame.and, Frame.not, Frame.var k]).reverse ++ y) c) := by
  let o := List.replicate k true
  let y₁ := guardPrefix.reverse ++ y
  let y₂ := false :: (List.replicate k true ++ y₁)
  have h₀ := guard_check_one v i o y c
  have h₁ : Run guardMachine 1 (guardCfg .prefix (some true) i o y c)
      (guardCfg .payload (some true) i o y₁ c) :=
    by simpa only [guardCfg, loopStacks, shiftStacks, guard_upd_output, y₁] using
      (emit_run (M := guardMachine) (self := .prefix) (next := .payload)
        (k := .inl .output) (xs := guardPrefix) rfl (some true)
        (loopStacks (shiftStacks i o [] y) c))
  have h₂ : Run guardMachine 1 (guardCfg .payload (some true) i o y₁ c)
      (guardCfg (.shift .copyOffset) (some true) (false :: i) o y₁ c) := by
    simpa only [guardCfg, loopStacks, shiftStacks, guard_upd_input] using
      (incr_run (M := guardMachine) (self := .payload) (next := .shift .copyOffset)
        (k := .inl .input) (u := false) rfl (some true) (loopStacks (shiftStacks i o [] y₁) c))
  have h₃ := guard_shift_run k (some true) i y₁ c
  have h₄ : Run guardMachine 1 (guardCfg (.shift .done) (some false) i o y₂ c)
      (guardCfg .check (some false) i (true :: o) y₂ c) := by
    simpa only [guardCfg, loopStacks, shiftStacks, guard_upd_offset] using
      (incr_run (M := guardMachine) (self := .shift .done) (next := .check)
        (k := .inl .offset) (u := true) rfl (some false) (loopStacks (shiftStacks i o [] y₂) c))
  have hrun := ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).of_eq
    (show 1 + 1 + 1 + (2 * k + 3) + 1 = 2 * k + 7 by omega)
  simpa [guardPrefix, bitsOf, Frame.bits, header, List.reverse_append, List.reverse_replicate,
    List.append_assoc, List.replicate_succ, y₁, y₂, o] using hrun

/-- Time of emitting the consecutive guard checks, including the final true constant. -/
private def guardCost (start : Nat) : Nat → Nat
  | 0 => 2
  | n + 1 => 2 * start + 7 + guardCost (start + 1) n

private theorem guard_terminate (v : Option Bool) (k : Nat) (i y : List Bool) :
    Run guardMachine 2 (guardCfg .check v i (List.replicate k true) y [])
      (guardCfg .done none i (List.replicate k true)
        ((Frame.lit true).bits.reverse ++ y) []) := by
  have h₀ := guard_check_last v i (List.replicate k true) y
  have h₁ : Run guardMachine 1 (guardCfg .last none i (List.replicate k true) y [])
      (guardCfg .done none i (List.replicate k true) ((Frame.lit true).bits.reverse ++ y) []) := by
    simpa only [guardCfg, loopStacks, shiftStacks, guard_upd_output] using
      (emit_run (M := guardMachine) (self := .last) (next := .done)
        (k := .inl .output) (xs := (Frame.lit true).bits) rfl none
        (loopStacks (shiftStacks i (List.replicate k true) [] y) []))
  exact h₀.trans h₁

/-- Emit a guard for every consecutive inactive variable using exact machine transitions.
The relative input suffix is preserved and the next free index is left on the offset stack. -/
private theorem guard_run (k n : Nat) (v : Option Bool) (i y : List Bool) :
    Run guardMachine (guardCost k n)
      (guardCfg .check v i (List.replicate k true) y (List.replicate n true))
      (guardCfg .done none i (List.replicate (k + n) true)
        ((bitsOf (guardFrames k n)).reverse ++ y) []) := by
  induction n generalizing k v y with
  | zero => exact guard_terminate v k i y
  | succ n ih =>
    have h₀ := guard_emit_move k v i y (List.replicate n true)
    have h₁ := ih (k + 1) (some false) ((bitsOf [Frame.and, Frame.not, Frame.var k]).reverse ++ y)
    have h := h₀.trans h₁
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    simpa only [guardCost, guardFrames, bitsOf_cons, List.reverse_append, List.append_assoc,
      List.replicate_succ, List.append_nil, bitsOf_nil] using h


/-- Exact running time of the guard writer, a quadratic in the count. -/
private theorem guardCost_eq (start count : Nat) :
    guardCost start count = 2 + count * (2 * start + count + 6) := by
  induction count generalizing start with
  | zero => simp [guardCost]
  | succ n ih =>
    rw [guardCost, ih]
    ring

/-- A frame has at least its three-bit tag. -/
private theorem frames_length_le_bitsOf (fs : List Frame) : fs.length ≤ (bitsOf fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h : 1 ≤ f.bits.length := by
      cases f with
      | var n => simp [Frame.bits]
      | lit b => cases b <;> decide
      | not => decide
      | and => decide
      | or => decide
    simp only [bitsOf_cons, List.length_cons, List.length_append]
    omega

/-- A counted formula stream has unary headers for the arity and the number of frames.
The count bounds the streaming block without imposing a bound on the unread suffix. -/
def encodeFramed (f : Formula) : List Bool :=
  header f.arity ++ header (frames f.body).length ++ bitsOf (frames f.body)

/-- Decode one counted formula, rejecting a wrong count or trailing bits. -/
def decodeFramed (s : List Bool) : Option Formula := do
  let (arity, s) ← takeHeader s
  let (count, s) ← takeHeader s
  let (f, rest) ← decodeBody arity s.length s
  if rest.isEmpty && ((frames f).length == count) then some ⟨arity, f⟩ else none

@[simp] theorem decodeFramed_encodeFramed (f : Formula) :
    decodeFramed (encodeFramed f) = some f := by
  cases f with
  | mk n body =>
    unfold decodeFramed encodeFramed
    rw [List.append_assoc, takeHeader_header]
    change (do
      let (count, s) ←
        takeHeader (header (frames body).length ++ bitsOf (frames body))
      let (f, rest) ← decodeBody n s.length s
      if rest.isEmpty && ((frames f).length == count) then some (Formula.mk n f) else none) = _
    rw [takeHeader_header]
    simp only [bitsOf_frames]
    have hd := decodeBody_encodeBody body (encodeBody body).length
      (size_lt_length_encodeBody body) []
    rw [List.append_nil] at hd
    change (do
      let (f, rest) ← decodeBody n (encodeBody body).length (encodeBody body)
      if rest.isEmpty && ((frames f).length == (frames body).length) then
        some (Formula.mk n f) else none) = _
    rw [hd]
    simp

/-- A formula's unary arity and frame-count headers followed by the encoded preorder frames. -/
@[instance_reducible] def framedEncoding : MetaMathlibExt.BitstringEncoding Formula where
  encode := encodeFramed
  decode := decodeFramed
  decode_encode := decodeFramed_encodeFramed

/-- The counted formula encoding uses at most twice the plain encoding's length plus one bit. -/
theorem length_encodeFramed_le (f : Formula) :
    (encodeFramed f).length ≤ 2 * (encodeFormula f).length + 1 := by
  have h := frames_length_le_bitsOf (frames f.body)
  rw [bitsOf_frames] at h
  simp only [encodeFramed, encodeFormula, bitsOf_frames, List.length_append, header,
    List.length_replicate, List.length_singleton]
  omega

/-- The counted encoding directly bounds the formula weight. -/
theorem weight_le_length_encodeFramed (f : Formula) : weight f ≤ (encodeFramed f).length := by
  have h := weight_le_length_encodeFormula f
  simp only [encodeFormula, encodeFramed, bitsOf_frames, List.length_append] at h ⊢
  omega

/-- The extra header preserves the polynomial bound on the encoding length. -/
theorem length_encodeFramed_le_polynomial (f : Formula) :
    (encodeFramed f).length ≤ 4 * (weight f + 4) ^ 2 + 1 := by
  have h := length_encodeFormula_le f
  have g := length_encodeFramed_le f
  omega


private inductive LayoutLabel where
  | header (countHeader : Bool) (localLabel : HeaderLabel)
  | done
  deriving DecidableEq, Inhabited

private def headerStackMap (countHeader : Bool) : HeaderStack → LoopStack
  | .input => .inl .input
  | .count => if countHeader then .inr () else .inl .offset

private def layoutEmb (b : Bool) : SEmb (fun _ : HeaderStack => Bool) (fun _ : LoopStack => Bool) :=
  ⟨headerStackMap b, by
    intro s t h
    cases b <;> cases s <;> cases t <;> simp_all [headerStackMap], fun _ => Equiv.refl Bool⟩

private def layoutMachine : LayoutLabel →
    TM2.Stmt (fun _ : LoopStack => Bool) LayoutLabel (Option Bool)
  | .header false .done => .goto fun _ => .header true .read
  | .header true .done => .goto fun _ => .done
  | .header b .read => mapS (layoutEmb b) (LayoutLabel.header b) (headerMachine .read)
  | .done => .halt

private def layoutCfg (l : LayoutLabel) (v : Option Bool) (input offset count : List Bool) :
    TM2.Cfg (fun _ : LoopStack => Bool) LayoutLabel (Option Bool) :=
  ⟨some l, v, loopStacks (shiftStacks input offset [] []) count⟩

private theorem layout_embeds (b : Bool) :
    Embeds (layoutEmb b) (LayoutLabel.header b) headerMachine layoutMachine := by
  intro l
  cases l
  · exact Or.inl (by cases b <;> rfl)
  · exact Or.inr rfl

private theorem readLayoutHeader (b : Bool) (n : Nat) (v : Option Bool)
    (input offset count : List Bool) :
    Run layoutMachine (n + 1)
      (layoutCfg (.header b .read) v (header n ++ input) offset count)
      (layoutCfg (.header b .done) (some false) input
        (if b then offset else List.replicate n true ++ offset)
        (if b then List.replicate n true ++ count else count)) := by
  let start := (layoutCfg (.header b .read) v (header n ++ input) offset count).stk
  let localCount := if b then count else offset
  let s := headerStacks (header n ++ input) localCount
  let t := headerStacks input (List.replicate n true ++ localCount)
  have ha : Agree (layoutEmb b) s start := by
    intro k
    cases b <;> cases k <;>
      simp [start, s, localCount, layoutCfg, layoutEmb, headerStackMap, headerStacks,
        loopStacks, shiftStacks]
  obtain ⟨res, hh, hr, hf⟩ := run_embed (LayoutLabel.header b) (layout_embeds b) (n + 1)
    (some .read) v s .done (some false) t start (headerMachine_run n v input localCount) ha
  let finish := (layoutCfg (.header b .done) (some false) input
    (if b then offset else List.replicate n true ++ offset)
    (if b then List.replicate n true ++ count else count)).stk
  have he : res = finish := by
    funext k
    have hi := hr .input
    have hc := hr .count
    cases b with
    | false =>
      cases k with
      | inl k =>
        cases k with
        | input =>
          simpa [finish, t, layoutCfg, layoutEmb, headerStackMap, headerStacks, loopStacks,
            shiftStacks] using hi
        | offset =>
          simpa [finish, t, localCount, layoutCfg, layoutEmb, headerStackMap, headerStacks,
            loopStacks, shiftStacks] using hc
        | temp =>
          exact hf (.inl .temp) (by intro a; cases a <;> decide)
        | output =>
          exact hf (.inl .output) (by intro a; cases a <;> decide)
      | inr u =>
        cases u
        exact hf (.inr ()) (by intro a; cases a <;> decide)
    | true =>
      cases k with
      | inl k =>
        cases k with
        | input =>
          simpa [finish, t, layoutCfg, layoutEmb, headerStackMap, headerStacks, loopStacks,
            shiftStacks] using hi
        | offset =>
          exact hf (.inl .offset) (by intro a; cases a <;> decide)
        | temp =>
          exact hf (.inl .temp) (by intro a; cases a <;> decide)
        | output =>
          exact hf (.inl .output) (by intro a; cases a <;> decide)
      | inr u =>
        cases u
        simpa [finish, t, localCount, layoutCfg, layoutEmb, headerStackMap, headerStacks,
          loopStacks, shiftStacks] using hc
  rw [he] at hh
  exact hh

/-- The actual machine reads both count headers of an encoded formula and leaves the full
preorder frame block still unread. The arity and frame count occupy separate stacks. -/
private theorem readLayout_run (a n : Nat) (v : Option Bool) (input : List Bool) :
    Run layoutMachine (a + n + 4)
      (layoutCfg (.header false .read) v (header a ++ header n ++ input) [] [])
      (layoutCfg .done (some false) input (List.replicate a true) (List.replicate n true)) := by
  have ha := readLayoutHeader false a v (header n ++ input) [] []
  simp only [Bool.false_eq_true, ite_false, List.append_nil] at ha
  have hm : Run layoutMachine 1
      (layoutCfg (.header false .done) (some false)
        (header n ++ input) (List.replicate a true) [])
      (layoutCfg (.header true .read) (some false)
        (header n ++ input) (List.replicate a true) []) := Run.single rfl
  have hn := readLayoutHeader true n (some false) input (List.replicate a true) []
  simp only [ite_true, List.append_nil] at hn
  have hd : Run layoutMachine 1
      (layoutCfg (.header true .done) (some false) input
        (List.replicate a true) (List.replicate n true))
      (layoutCfg .done (some false) input (List.replicate a true) (List.replicate n true)) :=
    Run.single rfl
  have run := (((ha.trans hm).trans hn).trans hd).of_eq
    (show (a + 1) + 1 + (n + 1) + 1 = a + n + 4 by omega)
  simpa only [List.append_assoc] using run


private inductive FanoutLabel where
  | copy
  | done
  deriving DecidableEq, Inhabited

/-- The `none` index is the input; `some j` is the `j`th output lane. -/
private abbrev FanoutStack (p : Nat) := Option (Fin p)

private def fanoutStacks {p : Nat} (i : List Bool) (y : Fin p → List Bool) :
    FanoutStack p → List Bool
  | none => i
  | some j => y j

private def fanoutCfg {p : Nat} (l : FanoutLabel) (v : Option Bool) (i : List Bool)
    (y : Fin p → List Bool) : TM2.Cfg (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool) :=
  ⟨some l, v, fanoutStacks i y⟩

/-- Push the most recent input bit once onto each statically specified output lane. -/
private def pushLanes {p : Nat} : List (Fin p) →
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool) →
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)
  | [], next => next
  | j :: js, next => .push (some j) (fun b => b.getD false) (pushLanes js next)

private def fanoutMachine (p : Nat) : FanoutLabel →
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)
  | .copy => .pop none (fun _ b => b) (.branch Option.isSome
      (pushLanes (List.finRange p) (.goto fun _ => .copy)) (.goto fun _ => .done))
  | .done => .halt

private theorem pushLanes_run {p : Nat} (js : List (Fin p)) (hn : js.Nodup)
    (x : Bool) (i : List Bool) (y : Fin p → List Bool)
    (s : TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)) :
    TM2.stepAux (pushLanes js s) (some x) (fanoutStacks i y) =
      TM2.stepAux s (some x) (fanoutStacks i (fun j => if j ∈ js then x :: y j else y j)) := by
  induction js generalizing y with
  | nil => simp [pushLanes]
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    have hu : Function.update (fanoutStacks i y) (some j) (x :: y j) =
        fanoutStacks i (Function.update y j (x :: y j)) := by
      funext l
      cases l with
      | none => simp [Function.update, fanoutStacks]
      | some l => by_cases hh : l = j <;> simp [Function.update, fanoutStacks, hh]
    simp only [pushLanes, TM2.stepAux, Option.getD_some, fanoutStacks, hu]
    rw [ih hjs]
    congr 1
    funext l
    cases l with
    | none => rfl
    | some l =>
      by_cases hh : l = j
      · subst l
        simp [fanoutStacks, Function.update, hj]
      · simp [fanoutStacks, Function.update, hh]

private theorem fanout_step {p : Nat} (x : Bool) (v : Option Bool) (i : List Bool)
    (y : Fin p → List Bool) :
    TM2.step (fanoutMachine p) (fanoutCfg .copy v (x :: i) y) =
      some (fanoutCfg .copy (some x) i (fun j => x :: y j)) := by
  have hupdate : Function.update (fanoutStacks (x :: i) y) none i = fanoutStacks i y := by
    funext l
    cases l <;> simp [Function.update, fanoutStacks]
  change some (TM2.stepAux (pushLanes (List.finRange p) (.goto fun _ => .copy))
    (some x) (Function.update (fanoutStacks (x :: i) y) none i)) = _
  rw [hupdate, pushLanes_run _ (List.nodup_finRange p)]
  simp [fanoutCfg]

private theorem fanout_end {p : Nat} (v : Option Bool) (y : Fin p → List Bool) :
    TM2.step (fanoutMachine p) (fanoutCfg .copy v [] y) = some (fanoutCfg .done none [] y) := by
  have hupdate : Function.update (fanoutStacks [] y) none [] = fanoutStacks [] y := by
    funext l
    cases l <;> simp [Function.update, fanoutStacks]
  change some (TM2.Cfg.mk (some FanoutLabel.done) none
    (Function.update (fanoutStacks [] y) none [])) = _
  rw [hupdate]
  rfl

/-- Simultaneously stage every copy of the input body, in reverse order. The machine drains
only the input stack and takes exactly one transition per bit plus the exhausted-input test. -/
private theorem fanout_run {p : Nat} (xs : List Bool) (v : Option Bool) (y : Fin p → List Bool) :
    Run (fanoutMachine p) (xs.length + 1) (fanoutCfg .copy v xs y)
      (fanoutCfg .done none [] (fun j => xs.reverse ++ y j)) := by
  induction xs generalizing v y with
  | nil => exact Run.head (fanout_end v y) (Run.zero _)
  | cons x xs ih =>
    have h := Run.head (fanout_step x v xs y) (ih (some x) (fun j => x :: y j))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using h


/-- The three streaming actions of an amplification round. `copy` uses the original body
and adds an offset; `guard` writes negative tests at consecutive indices. -/
private inductive RoundOp where
  | literal (frames : List Frame)
  | copy (offset : Nat)
  | guard (start count : Nat)

private def RoundOp.expand (src : List Frame) : RoundOp → List Frame
  | .literal fs => fs
  | .copy k => src.map (Frame.shift k)
  | .guard k n => guardFrames k n

/-- A fixed sequence of constant writes, copies and guards implements one round. A copy
operation consumes a separate staged operand; the original formula is not evaluated. -/
private def roundOps (n : Nat) : List RoundOp :=
  let a := 2 + (n + n + n)
  let b := 2 + (n + n + (n + n))
  let s := a + b
  [.literal [.or, .and, .not, .var s, .and, .and, .lit true, .and, .and],
    .copy 2, .copy (2 + n), .copy (2 + (n + n)), .guard a b,
    .literal [.and, .var s, .and], .guard 0 a,
    .literal [.and, .not, .and, .var a, .var (a + 1), .and, .and],
    .copy (a + 2), .copy (a + (2 + n)), .literal [.and],
    .copy (a + (2 + (n + n))), .copy (a + (2 + ((n + n) + n)))]

private theorem shift_shift (a b : Nat) (f : Frame) :
    (f.shift b).shift a = f.shift (a + b) := by
  cases f <;> simp [Frame.shift, Nat.add_assoc]

private theorem map_shift_shift (a b : Nat) (fs : List Frame) :
    (fs.map (Frame.shift b)).map (Frame.shift a) = fs.map (Frame.shift (a + b)) := by
  rw [List.map_map]
  congr 1
  funext f
  exact shift_shift a b f

/-- The fixed action sequence emits precisely the stock round's ordered preorder frames. -/
private theorem roundOps_frames (f : Formula) :
    (roundOps f.arity).flatMap (RoundOp.expand (frames f.body)) = frames (round f).body := by
  have h := congrArg FrameFormula.stream (toFrames_round f)
  change frames (round f).body = (FrameFormula.round (toFrames f)).stream at h
  rw [h]
  simp only [roundOps, RoundOp.expand, List.flatMap_cons, List.flatMap_nil, FrameFormula.round,
    FrameFormula.mul, FrameFormula.add, toFrames, fourChoices, threeChoices, frames,
    List.map_append, List.map_cons, Frame.shift, map_shift_shift, List.append_nil,
    List.cons_append, List.nil_append, List.append_assoc]
  rfl

private theorem guardFrames_length (k n : Nat) : (guardFrames k n).length = 3 * n + 1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [guardFrames, List.length_cons, ih, Nat.mul_succ]

/-- Exactly seven staged copies, two counted guards, and the fixed tags contribute to the
next frame count. This gives the output count before any body has been copied. -/
private theorem round_frame_count (f : Formula) :
    (frames (round f).body).length = 7 * (frames f.body).length + 21 * f.arity + 34 := by
  rw [← roundOps_frames]
  simp only [roundOps, List.flatMap_cons, List.flatMap_nil, RoundOp.expand, List.length_append,
    List.length_cons, List.length_map, List.length_nil, guardFrames_length]
  omega

/-- The unary arity header for the next round is known as soon as the input header is read. -/
private theorem round_arity_formula (f : Formula) : (round f).arity = 7 * f.arity + 5 := by
  unfold round add multiply fourChoices threeChoices
  dsimp
  omega


/-- Dedicated work stacks for writing the two affine header counts. The body is already present
on `out`; this program does not read or change any of its bits. -/
private inductive EmitHeaderStack where
  | arity
  | count
  | left
  | right
  | out
  deriving DecidableEq, Inhabited

private inductive EmitHeaderLabel where
  | forkArity
  | countDelimiter
  | countArity
  | countFrames
  | countConstant
  | arityDelimiter
  | arityTerm
  | arityConstant
  | done
  deriving DecidableEq, Inhabited

local instance emitHeaderFlag : MetaMathlibExt.TM2Program.Flag (Option Bool) :=
  ⟨some, (·.getD false), fun _ => rfl⟩

private abbrev HC := EmitHeaderStack
private abbrev HL := EmitHeaderLabel
private abbrev HCStacks := HC → List Bool

private def emitHeaderStacks (a c l r y : List Bool) : HCStacks
  | .arity => a
  | .count => c
  | .left => l
  | .right => r
  | .out => y

private def emitHeaderMachine : HL → TM2.Stmt (fun _ : HC => Bool) HL (Option Bool)
  | .forkArity => xfer .arity [⟨.left, true⟩, ⟨.right, true⟩] .forkArity .countDelimiter
  | .countDelimiter => emitR .out [false] .countArity
  | .countArity => xferE .right .out (List.replicate 21 true) .countArity .countFrames
  | .countFrames => xferE .count .out (List.replicate 7 true) .countFrames .countConstant
  | .countConstant => emitR .out (List.replicate 34 true) .arityDelimiter
  | .arityDelimiter => emitR .out [false] .arityTerm
  | .arityTerm => xferE .left .out (List.replicate 7 true) .arityTerm .arityConstant
  | .arityConstant => emitR .out (List.replicate 5 true) .done
  | .done => .halt

private def emitHeaderCfg (l : HL) (v : Option Bool) (a c x z y : List Bool) :
    TM2.Cfg (fun _ : HC => Bool) HL (Option Bool) :=
  ⟨some l, v, emitHeaderStacks a c x z y⟩

private theorem rep_replicate_true (k n : Nat) :
    rep (List.replicate k true) n = List.replicate (k * n) true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ', ih, ← List.replicate_add, Nat.mul_succ]

private theorem emitHeader_dup (a c : Nat) (v : Option Bool) (y : List Bool) :
    Run emitHeaderMachine (a + 1)
      (emitHeaderCfg .forkArity v (cnt true a) (cnt true c) [] [] y)
      (emitHeaderCfg .countDelimiter (some false) [] (cnt true c) (cnt true a) (cnt true a) y) := by
  let S := emitHeaderStacks (cnt true a) (cnt true c) [] [] y
  have h := xfer_run (M := emitHeaderMachine) (self := .forkArity) (k := .arity)
    (ps := [⟨.left, true⟩, ⟨.right, true⟩]) rfl (pair_nodupKeys _ _ (by decide))
    (by decide) true a v S rfl
  have hs : addU [⟨.left, true⟩, ⟨.right, true⟩] a (Function.update S .arity []) =
      emitHeaderStacks [] (cnt true c) (cnt true a) (cnt true a) y := by
    funext k
    cases k
    · rw [addU_pair_ne _ _ _ _ (by decide) (by decide), Function.update_self]
      rfl
    · rw [addU_pair_ne _ _ _ _ (by decide) (by decide), Function.update_of_ne (by decide)]
      rfl
    · rw [addU_pair_fst, Function.update_of_ne (by decide)]
      simp [S, emitHeaderStacks]
    · rw [addU_pair_snd _ _ _ _ (by decide), Function.update_of_ne (by decide)]
      simp [S, emitHeaderStacks]
    · rw [addU_pair_ne _ _ _ _ (by decide) (by decide), Function.update_of_ne (by decide)]
      rfl
  rw [hs] at h
  exact h

private theorem emitHeader_prepend {self next : HL} {block : List Bool}
    (h : emitHeaderMachine self = emitR .out block next) (v : Option Bool)
    (a c l r y : List Bool) :
    Run emitHeaderMachine 1 (emitHeaderCfg self v a c l r y)
      (emitHeaderCfg next v a c l r (block ++ y)) := by
  have hrun := emitR_run h v (emitHeaderStacks a c l r y)
  have hs : Function.update (emitHeaderStacks a c l r y) .out (block ++ y) =
      emitHeaderStacks a c l r (block ++ y) := by
    funext k
    cases k <;> rfl
  change Run emitHeaderMachine 1 _
    ⟨some next, v, emitHeaderStacks a c l r (block ++ y)⟩
  rw [← hs]
  exact hrun

private theorem emitHeader_scaled {self next : HL} {src : HC} (hsrc : src ≠ .out)
    (m n : Nat) (hp : emitHeaderMachine self =
      xferE src .out (List.replicate m true) self next)
    (S : HCStacks) (hS : S src = cnt true n) (v : Option Bool) :
    Run emitHeaderMachine (n + 1) ⟨some self, v, S⟩
      ⟨some next, some false, Function.update (Function.update S src []) .out
        (List.replicate (m * n) true ++ S .out)⟩ := by
  have h := xferE_run hp hsrc true n v S hS
  rw [rep_replicate_true] at h
  exact h

/-- The stack machine writes both exact next-round headers in linear time in the input counts.
All four unary work stacks are drained and the prior body is an unchanged suffix. -/
private theorem emitHeader_run (a c : Nat) (v : Option Bool) (y : List Bool) :
    Run emitHeaderMachine (3 * a + c + 8)
      (emitHeaderCfg .forkArity v (cnt true a) (cnt true c) [] [] y)
      (emitHeaderCfg .done (some false) [] [] [] []
        (header (7 * a + 5) ++ header (7 * c + 21 * a + 34) ++ y)) := by
  let y₁ := false :: y
  let y₂ := List.replicate (21 * a) true ++ y₁
  let y₃ := List.replicate (7 * c) true ++ y₂
  let y₄ := List.replicate 34 true ++ y₃
  let y₅ := false :: y₄
  let y₆ := List.replicate (7 * a) true ++ y₅
  have hr : Run emitHeaderMachine (a + 1)
      (emitHeaderCfg .countArity (some false) [] (cnt true c) (cnt true a) (cnt true a) y₁)
      (emitHeaderCfg .countFrames (some false) [] (cnt true c) (cnt true a) [] y₂) := by
    have h := emitHeader_scaled (self := .countArity) (next := .countFrames)
      (src := .right) (by decide) 21 a rfl
      (emitHeaderStacks [] (cnt true c) (cnt true a) (cnt true a) y₁) rfl (some false)
    have hu : Function.update (Function.update
        (emitHeaderStacks [] (cnt true c) (cnt true a) (cnt true a) y₁) .right []) .out y₂ =
        emitHeaderStacks [] (cnt true c) (cnt true a) [] y₂ := by
      funext k
      cases k <;> rfl
    unfold emitHeaderCfg
    rw [← hu]
    exact h
  have hc : Run emitHeaderMachine (c + 1)
      (emitHeaderCfg .countFrames (some false) [] (cnt true c) (cnt true a) [] y₂)
      (emitHeaderCfg .countConstant (some false) [] [] (cnt true a) [] y₃) := by
    have h := emitHeader_scaled (self := .countFrames) (next := .countConstant)
      (src := .count) (by decide) 7 c rfl
      (emitHeaderStacks [] (cnt true c) (cnt true a) [] y₂) rfl (some false)
    have hu : Function.update (Function.update
        (emitHeaderStacks [] (cnt true c) (cnt true a) [] y₂) .count []) .out y₃ =
        emitHeaderStacks [] [] (cnt true a) [] y₃ := by
      funext k
      cases k <;> rfl
    unfold emitHeaderCfg
    rw [← hu]
    exact h
  have ha : Run emitHeaderMachine (a + 1)
      (emitHeaderCfg .arityTerm (some false) [] [] (cnt true a) [] y₅)
      (emitHeaderCfg .arityConstant (some false) [] [] [] [] y₆) := by
    have h := emitHeader_scaled (self := .arityTerm) (next := .arityConstant)
      (src := .left) (by decide) 7 a rfl
      (emitHeaderStacks [] [] (cnt true a) [] y₅) rfl (some false)
    have hu : Function.update (Function.update
        (emitHeaderStacks [] [] (cnt true a) [] y₅) .left []) .out y₆ =
        emitHeaderStacks [] [] [] [] y₆ := by
      funext k
      cases k <;> rfl
    unfold emitHeaderCfg
    rw [← hu]
    exact h
  have h₁ := emitHeader_dup a c v y
  have h₂ := emitHeader_prepend (self := .countDelimiter) (block := [false]) rfl
    (some false) [] (cnt true c) (cnt true a) (cnt true a) y
  have h₅ := emitHeader_prepend (self := .countConstant) (block := List.replicate 34 true)
    rfl (some false) [] [] (cnt true a) [] y₃
  have h₆ := emitHeader_prepend (self := .arityDelimiter) (block := [false]) rfl
    (some false) [] [] (cnt true a) [] y₄
  have h₈ := emitHeader_prepend (self := .arityConstant) (block := List.replicate 5 true)
    rfl (some false) [] [] [] [] y₆
  have run := ((((((h₁.trans h₂).trans hr).trans hc).trans h₅).trans h₆).trans ha).trans h₈
  have t : (a + 1) + 1 + (a + 1) + (c + 1) + 1 + 1 + (a + 1) + 1 = 3 * a + c + 8 := by
    omega
  have out : List.replicate 5 true ++ y₆ =
      header (7 * a + 5) ++ header (7 * c + 21 * a + 34) ++ y := by
    unfold y₆ y₅ y₄ y₃ y₂ y₁ header
    rw [show 7 * a + 5 = 5 + 7 * a by omega,
      show 7 * c + 21 * a + 34 = 34 + (7 * c + 21 * a) by omega]
    simp only [List.replicate_add, List.append_assoc, List.cons_append, List.nil_append]
  rw [out] at run
  exact run.of_eq t


/-- Cost of invoking the already verified operand-copy and guard writer blocks.
This does not include literal emission, cursor setup, scheduling or final assembly. -/
private def RoundOp.blockCost (src : List Frame) : RoundOp → Nat
  | .literal _ => 0
  | .copy k => framesCost k src
  | .guard k n => guardCost k n

private theorem copy_cost_quadratic (n k : Nat) (fs : List Frame) (hk : k ≤ 7 * n + 4) :
    framesCost k fs ≤ 15 * (n + (bitsOf fs).length + 1) ^ 2 := by
  let w := n + (bitsOf fs).length + 1
  have h₁ : 2 * k + 4 ≤ 14 * w := by dsimp [w]; omega
  have h₂ : fs.length ≤ w := (frames_length_le_bitsOf fs).trans (by dsimp [w]; omega)
  have h₃ : (bitsOf fs).length + 1 ≤ w := by dsimp [w]; omega
  have hs : 1 ≤ w := by dsimp [w]; omega
  have h₄ : w ≤ w * w := by simpa using Nat.mul_le_mul_right w hs
  calc
    framesCost k fs ≤ (2 * k + 4) * fs.length + (bitsOf fs).length + 1 := framesCost_le _ _
    _ ≤ (14 * w) * w + w := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul h₁ h₂) h₃
    _ ≤ 15 * w ^ 2 := by nlinarith

private theorem guard_cost_quadratic (n k d : Nat) (fs : List Frame) (hk : k + d ≤ 7 * n + 4) :
    guardCost k d ≤ 100 * (n + (bitsOf fs).length + 1) ^ 2 := by
  let w := n + (bitsOf fs).length + 1
  have h₁ : d ≤ 7 * w := by dsimp [w]; omega
  have h₂ : 2 * k + d + 6 ≤ 14 * w := by dsimp [w]; omega
  have hs : 1 ≤ w := by dsimp [w]; omega
  have hs' : 1 ≤ w * w := by simpa using Nat.mul_le_mul hs hs
  calc
    guardCost k d = 2 + d * (2 * k + d + 6) := guardCost_eq _ _
    _ ≤ 2 + (7 * w) * (14 * w) := Nat.add_le_add_left (Nat.mul_le_mul h₁ h₂) 2
    _ ≤ 100 * w ^ 2 := by nlinarith

/-- In one round the seven actual shifted copies and two actual guards have a quadratic
aggregate transition budget. The wrapper still needs its own scheduling and length bound. -/
private theorem roundBlockCost_le (n : Nat) (fs : List Frame) :
    ((roundOps n).map (RoundOp.blockCost fs)).sum ≤ 305 * (n + (bitsOf fs).length + 1) ^ 2 := by
  let a := 2 + (n + n + n)
  let b := 2 + (n + n + (n + n))
  have h₁ := copy_cost_quadratic n 2 fs (by omega)
  have h₂ := copy_cost_quadratic n (2 + n) fs (by omega)
  have h₃ := copy_cost_quadratic n (2 + (n + n)) fs (by omega)
  have h₄ := copy_cost_quadratic n (a + 2) fs (by dsimp [a]; omega)
  have h₅ := copy_cost_quadratic n (a + (2 + n)) fs (by dsimp [a]; omega)
  have h₆ := copy_cost_quadratic n (a + (2 + (n + n))) fs (by dsimp [a]; omega)
  have h₇ := copy_cost_quadratic n (a + (2 + ((n + n) + n))) fs (by dsimp [a]; omega)
  have hg₁ := guard_cost_quadratic n a b fs (by dsimp [a, b]; omega)
  have hg₂ := guard_cost_quadratic n 0 a fs (by dsimp [a]; omega)
  simp only [roundOps, RoundOp.blockCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  dsimp [a, b] at h₄ h₅ h₆ h₇ hg₁ hg₂
  omega

private inductive StageLabel where
  | first : FanoutLabel → StageLabel
  | second : FanoutLabel → StageLabel
  | done
  deriving DecidableEq, Inhabited

/-- The input is at `none`; the reversal buffer is at `some none`; the operand
copies are at `some (some j)`. -/
private abbrev StageStack (p : Nat) := Option (FanoutStack p)

private def stageStackMap (p : Nat) : FanoutStack 1 → StageStack p
  | none => none
  | some _ => some none

private def stageFirstEmb (p : Nat) :
    SEmb (fun _ : FanoutStack 1 => Bool) (fun _ : StageStack p => Bool) :=
  ⟨stageStackMap p, by
    intro a b h
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · congr 1
      exact Subsingleton.elim _ _, fun _ => Equiv.refl Bool⟩

private def stageSecondEmb (p : Nat) :
    SEmb (fun _ : FanoutStack p => Bool) (fun _ : StageStack p => Bool) :=
  ⟨some, fun _ _ => Option.some.inj, fun _ => Equiv.refl Bool⟩

private def stageMachine (p : Nat) : StageLabel →
    TM2.Stmt (fun _ : StageStack p => Bool) StageLabel (Option Bool)
  | .first .copy => mapS (stageFirstEmb p) StageLabel.first (fanoutMachine 1 .copy)
  | .first .done => .goto fun _ => .second .copy
  | .second .copy => mapS (stageSecondEmb p) StageLabel.second (fanoutMachine p .copy)
  | .second .done => .goto fun _ => .done
  | .done => .halt

private def stageStacks {p : Nat} (input rev : List Bool) (lanes : Fin p → List Bool) :
    StageStack p → List Bool
  | none => input
  | some k => fanoutStacks rev lanes k

private def stageCfg {p : Nat} (l : StageLabel) (v : Option Bool) (input rev : List Bool)
    (lanes : Fin p → List Bool) :
    TM2.Cfg (fun _ : StageStack p => Bool) StageLabel (Option Bool) :=
  ⟨some l, v, stageStacks input rev lanes⟩

private theorem stage_first_embeds (p : Nat) :
    Embeds (stageFirstEmb p) StageLabel.first (fanoutMachine 1) (stageMachine p) := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem stage_second_embeds (p : Nat) :
    Embeds (stageSecondEmb p) StageLabel.second (fanoutMachine p) (stageMachine p) := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem stage_first_run {p : Nat} (xs : List Bool) (v : Option Bool)
    (lanes : Fin p → List Bool) :
    Run (stageMachine p) (xs.length + 1) (stageCfg (.first .copy) v xs [] lanes)
      (stageCfg (.first .done) none [] xs.reverse lanes) := by
  let S := fanoutStacks (p := 1) xs (fun _ => [])
  let T := fanoutStacks (p := 1) [] (fun _ => xs.reverse ++ [])
  let H := stageStacks xs [] lanes
  have ha : Agree (stageFirstEmb p) S H := by
    intro k
    cases k <;> simp [S, H, stageFirstEmb, stageStackMap, stageStacks, fanoutStacks]
  obtain ⟨U, hr, hu, hf⟩ := run_embed StageLabel.first (stage_first_embeds p)
    (xs.length + 1) (some .copy) v S .done none T H (fanout_run xs v fun _ => []) ha
  have he : U = stageStacks [] xs.reverse lanes := by
    funext k
    rcases k with _ | (_ | j)
    · simpa [T, stageFirstEmb, stageStackMap, stageStacks, fanoutStacks] using hu none
    · simpa [T, stageFirstEmb, stageStackMap, stageStacks, fanoutStacks] using hu (some 0)
    · apply hf
      intro k
      cases k <;> simp [stageFirstEmb, stageStackMap]
  rw [he] at hr
  exact hr

private theorem stage_second_run {p : Nat} (xs : List Bool) (v : Option Bool)
    (lanes : Fin p → List Bool) :
    Run (stageMachine p) (xs.length + 1) (stageCfg (.second .copy) v [] xs.reverse lanes)
      (stageCfg (.second .done) none [] [] (fun j => xs ++ lanes j)) := by
  let S := fanoutStacks xs.reverse lanes
  let T := fanoutStacks [] (fun j => xs.reverse.reverse ++ lanes j)
  let H := stageStacks [] xs.reverse lanes
  have ha : Agree (stageSecondEmb p) S H := by
    intro k
    simp [S, H, stageSecondEmb, stageStacks]
  obtain ⟨U, hr, hu, hf⟩ := run_embed StageLabel.second (stage_second_embeds p)
    (xs.reverse.length + 1) (some .copy) v S .done none T H (fanout_run xs.reverse v lanes) ha
  have he : U = stageStacks [] [] (fun j => xs ++ lanes j) := by
    funext k
    cases k with
    | none => exact hf none (fun _ => by simp [stageSecondEmb])
    | some k =>
      cases k <;> simpa [T, stageSecondEmb, stageStacks, fanoutStacks] using hu _
  rw [he, List.length_reverse] at hr
  exact hr

/-- Stage the same forward-oriented body in every operand lane. The machine first
reverses it into the buffer, then reverses into all lanes in one pass, leaving the
input and buffer empty. It costs two transitions per input bit plus four. -/
private theorem stage_run {p : Nat} (xs : List Bool) (v : Option Bool)
    (lanes : Fin p → List Bool) :
    Run (stageMachine p) (2 * xs.length + 4) (stageCfg (.first .copy) v xs [] lanes)
      (stageCfg .done none [] [] (fun j => xs ++ lanes j)) := by
  have h₁ := stage_first_run xs v lanes
  have hj : Run (stageMachine p) 1 (stageCfg (.first .done) none [] xs.reverse lanes)
      (stageCfg (.second .copy) none [] xs.reverse lanes) := Run.single rfl
  have h₂ := stage_second_run xs none lanes
  have hd : Run (stageMachine p) 1
      (stageCfg (.second .done) none [] [] (fun j => xs ++ lanes j))
      (stageCfg .done none [] [] (fun j => xs ++ lanes j)) := Run.single rfl
  exact (((h₁.trans hj).trans h₂).trans hd).of_eq (by omega)

private inductive LoadRegister where
  | arity
  | count
  | temporary
  | output
  deriving DecidableEq, Inhabited

private abbrev LoadStack (p : Nat) := StageStack p ⊕ LoadRegister

private inductive LoadLabel where
  | read : LayoutLabel → LoadLabel
  | stage : StageLabel → LoadLabel
  | done
  deriving DecidableEq, Inhabited

private def loadHeaderMap (p : Nat) : LoopStack → LoadStack p
  | .inl .input => .inl none
  | .inl .offset => .inr .arity
  | .inl .temp => .inr .temporary
  | .inl .output => .inr .output
  | .inr _ => .inr .count

private def loadHeaderEmb (p : Nat) :
    SEmb (fun _ : LoopStack => Bool) (fun _ : LoadStack p => Bool) :=
  ⟨loadHeaderMap p, by
    rintro (a | ⟨⟩) (b | ⟨⟩) h
    · cases a <;> cases b <;> simp_all [loadHeaderMap]
    · cases a <;> simp_all [loadHeaderMap]
    · cases b <;> simp_all [loadHeaderMap]
    · rfl, fun _ => Equiv.refl Bool⟩

private def loadStageEmb (p : Nat) :
    SEmb (fun _ : StageStack p => Bool) (fun _ : LoadStack p => Bool) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl Bool⟩

private def loadMachine (p : Nat) : LoadLabel →
    TM2.Stmt (fun _ : LoadStack p => Bool) LoadLabel (Option Bool)
  | .read .done => .goto fun _ => .stage (.first .copy)
  | .read l => mapS (loadHeaderEmb p) LoadLabel.read (layoutMachine l)
  | .stage .done => .goto fun _ => .done
  | .stage l => mapS (loadStageEmb p) LoadLabel.stage (stageMachine p l)
  | .done => .halt

private def loadStacks {p : Nat} (i x : List Bool) (lanes : Fin p → List Bool)
    (arity count : List Bool) : LoadStack p → List Bool
  | .inl k => stageStacks i x lanes k
  | .inr .arity => arity
  | .inr .count => count
  | .inr .temporary | .inr .output => []

private def loadCfg {p : Nat} (l : LoadLabel) (v : Option Bool) (i x : List Bool)
    (lanes : Fin p → List Bool) (arity count : List Bool) :
    TM2.Cfg (fun _ : LoadStack p => Bool) LoadLabel (Option Bool) :=
  ⟨some l, v, loadStacks i x lanes arity count⟩

private theorem load_header_embeds (p : Nat) :
    Embeds (loadHeaderEmb p) LoadLabel.read layoutMachine (loadMachine p) := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem load_stage_embeds (p : Nat) :
    Embeds (loadStageEmb p) LoadLabel.stage (stageMachine p) (loadMachine p) := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem load_read_run {p : Nat} (a n : Nat) (v : Option Bool) (xs : List Bool) :
    Run (loadMachine p) (a + n + 4)
      (loadCfg (.read (.header false .read)) v (header a ++ header n ++ xs) [] (fun _ => []) [] [])
      (loadCfg (.read .done) (some false) xs [] (fun _ => []) (cnt true a) (cnt true n)) := by
  let src := header a ++ header n ++ xs
  let S := loopStacks (shiftStacks src [] [] []) []
  let T := loopStacks (shiftStacks xs (cnt true a) [] []) (cnt true n)
  let H := loadStacks (p := p) src [] (fun _ => []) [] []
  have ha : Agree (loadHeaderEmb p) S H := by
    rintro (k | ⟨⟩)
    · cases k <;> simp [S, H, loadHeaderEmb, loadHeaderMap, loopStacks, shiftStacks, loadStacks,
        stageStacks]
    · rfl
  obtain ⟨U, hr, hu, hf⟩ := run_embed LoadLabel.read (load_header_embeds p) (a + n + 4)
    (some (.header false .read)) v S .done (some false) T H (readLayout_run a n v xs) ha
  have he : U = loadStacks xs [] (fun _ => []) (cnt true a) (cnt true n) := by
    funext k
    rcases k with (_ | l) | r
    · simpa [T, loadHeaderEmb, loadHeaderMap, loopStacks, shiftStacks, loadStacks, stageStacks]
        using hu (.inl .input)
    · apply hf
      rintro (k | ⟨⟩)
      · cases k <;> simp [loadHeaderEmb, loadHeaderMap]
      · simp [loadHeaderEmb, loadHeaderMap]
    · cases r
      · simpa [T, loadHeaderEmb, loadHeaderMap, loopStacks, shiftStacks, loadStacks]
          using hu (.inl .offset)
      · simpa [T, loadHeaderEmb, loadHeaderMap, loopStacks, shiftStacks, loadStacks]
          using hu (.inr ())
      · simpa [T, loadHeaderEmb, loadHeaderMap, loopStacks, shiftStacks, loadStacks]
          using hu (.inl .temp)
      · simpa [T, loadHeaderEmb, loadHeaderMap, loopStacks, shiftStacks, loadStacks]
          using hu (.inl .output)
  rw [he] at hr
  exact hr

private theorem load_stage_run {p : Nat} (a n : Nat) (v : Option Bool) (xs : List Bool) :
    Run (loadMachine p) (2 * xs.length + 4)
      (loadCfg (.stage (.first .copy)) v xs [] (fun _ => []) (cnt true a) (cnt true n))
      (loadCfg (.stage .done) none [] [] (fun _ => xs) (cnt true a) (cnt true n)) := by
  let S := stageStacks (p := p) xs [] (fun _ => [])
  let T := stageStacks (p := p) [] [] (fun _ => xs ++ [])
  let H := loadStacks (p := p) xs [] (fun _ => []) (cnt true a) (cnt true n)
  have ha : Agree (loadStageEmb p) S H := by
    intro k
    simp [S, H, loadStageEmb, loadStacks]
  obtain ⟨U, hr, hu, hf⟩ := run_embed LoadLabel.stage (load_stage_embeds p) (2 * xs.length + 4)
    (some (.first .copy)) v S .done none T H (stage_run xs v fun _ => []) ha
  have he : U = loadStacks [] [] (fun _ => xs) (cnt true a) (cnt true n) := by
    funext k
    cases k with
    | inl k =>
      rcases k with _ | (_ | j) <;>
        simpa [T, loadStageEmb, loadStacks, stageStacks, fanoutStacks] using hu _
    | inr k =>
      have hframe := hf (.inr k) (fun _ => by simp [loadStageEmb])
      cases k <;> exact hframe
  rw [he] at hr
  exact hr

/-- Parse the two input headers and stage the encoded body, in its original order,
on each operand stack. The arity and frame-count registers remain available. -/
private theorem load_round_run (p a n : Nat) (v : Option Bool) (xs : List Bool) :
    Run (loadMachine p) (a + n + 2 * xs.length + 10)
      (loadCfg (.read (.header false .read)) v (header a ++ header n ++ xs) [] (fun _ => []) [] [])
      (loadCfg .done none [] [] (fun _ => xs) (cnt true a) (cnt true n)) := by
  have r := load_read_run (p := p) a n v xs
  have h : Run (loadMachine p) 1
      (loadCfg (.read .done) (some false) xs [] (fun _ => []) (cnt true a) (cnt true n))
      (loadCfg (.stage (.first .copy)) (some false) xs []
        (fun _ => []) (cnt true a) (cnt true n)) := Run.single rfl
  have r' := load_stage_run (p := p) a n (some false) xs
  have h' : Run (loadMachine p) 1
      (loadCfg (.stage .done) none [] [] (fun _ => xs) (cnt true a) (cnt true n))
      (loadCfg .done none [] [] (fun _ => xs) (cnt true a) (cnt true n)) := Run.single rfl
  exact (((r.trans h).trans r').trans h').of_eq (by omega)

private def pushTrueBlock {p : Nat} (j : Fin p) (width : Nat)
    (next : TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)) :
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool) :=
  Nat.rec next (fun _ s => .push (some j) (fun _ => true) s) width

private theorem pushTrueBlock_run {p : Nat} (j : Fin p) (width : Nat) (v : Option Bool)
    (i : List Bool) (y : Fin p → List Bool)
    (next : TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)) :
    TM2.stepAux (pushTrueBlock j width next) v (fanoutStacks i y) =
      TM2.stepAux next v (fanoutStacks i (Function.update y j (cnt true width ++ y j))) := by
  induction width generalizing y with
  | zero => simp [pushTrueBlock, cnt]
  | succ w ih =>
    have he : Function.update (fanoutStacks i y) (some j) (true :: y j) =
        fanoutStacks i (Function.update y j (true :: y j)) := by
      funext k
      cases k with
      | none => simp [Function.update, fanoutStacks]
      | some k => by_cases hk : k = j <;> simp [Function.update, fanoutStacks, hk]
    change TM2.stepAux (pushTrueBlock j w next) v
      (Function.update (fanoutStacks i y) (some j) (true :: y j)) = _
    rw [he, ih]
    congr 1
    funext k
    cases k with
    | none => rfl
    | some k =>
      by_cases hk : k = j
      · subst k
        simp only [fanoutStacks, Function.update_self]
        change cnt true w ++ (cnt true 1 ++ y j) = cnt true (w + 1) ++ y j
        rw [← List.append_assoc, cnt_add]
      · simp [fanoutStacks, Function.update_of_ne hk]

private def pushScaledLanes {p : Nat} (widths : Fin p → Nat) : List (Fin p) →
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool) →
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)
  | [], next => next
  | j :: js, next => pushTrueBlock j (widths j) (pushScaledLanes widths js next)

private theorem pushScaledLanes_run {p : Nat} (widths : Fin p → Nat) (js : List (Fin p))
    (hn : js.Nodup) (v : Option Bool) (i : List Bool) (y : Fin p → List Bool)
    (next : TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)) :
    TM2.stepAux (pushScaledLanes widths js next) v (fanoutStacks i y) =
      TM2.stepAux next v
        (fanoutStacks i (fun j => if j ∈ js then cnt true (widths j) ++ y j else y j)) := by
  induction js generalizing y with
  | nil => simp [pushScaledLanes]
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    rw [pushScaledLanes, pushTrueBlock_run, ih hjs]
    congr 1
    funext k
    cases k with
    | none => rfl
    | some k =>
      by_cases hk : k = j
      · subst k
        simp [fanoutStacks, hj]
      · simp [fanoutStacks, hk]

private def scaleFanout (p : Nat) (widths : Fin p → Nat) : FanoutLabel →
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool)
  | .copy => .pop none (fun _ b => b) (.branch Option.isSome
      (pushScaledLanes widths (List.finRange p) (.goto fun _ => .copy)) (.goto fun _ => .done))
  | .done => .halt

private theorem scaleFanout_step {p : Nat} (widths : Fin p → Nat)
    (v : Option Bool) (i : List Bool) (y : Fin p → List Bool) :
    TM2.step (scaleFanout p widths) (fanoutCfg .copy v (true :: i) y) =
      some (fanoutCfg .copy (some true) i (fun j => cnt true (widths j) ++ y j)) := by
  have he : Function.update (fanoutStacks (true :: i) y) none i = fanoutStacks i y := by
    funext k
    cases k <;> simp [Function.update, fanoutStacks]
  change some (TM2.stepAux (pushScaledLanes widths (List.finRange p) (.goto fun _ => .copy))
    (some true) (Function.update (fanoutStacks (true :: i) y) none i)) = _
  rw [he, pushScaledLanes_run _ _ (List.nodup_finRange p)]
  simp [fanoutCfg]

private theorem scaleFanout_end {p : Nat} (widths : Fin p → Nat)
    (v : Option Bool) (y : Fin p → List Bool) :
    TM2.step (scaleFanout p widths) (fanoutCfg .copy v [] y) =
      some (fanoutCfg .done none [] y) := by
  have he : Function.update (fanoutStacks [] y) none [] = fanoutStacks [] y := by
    funext k
    cases k <;> simp [Function.update, fanoutStacks]
  change some (TM2.Cfg.mk (some FanoutLabel.done) none
    (Function.update (fanoutStacks [] y) none [])) = _
  rw [he]
  rfl

/-- Distribute a unary input counter to fixed affine slots. Each input cell
adds the statically specified number of cells to each lane in a single
transition; existing lane contents may supply the constant offsets. -/
private theorem scaleFanout_run {p : Nat} (widths : Fin p → Nat) (n : Nat)
    (v : Option Bool) (y : Fin p → List Bool) :
    Run (scaleFanout p widths) (n + 1) (fanoutCfg .copy v (cnt true n) y)
      (fanoutCfg .done none [] (fun j => cnt true (widths j * n) ++ y j)) := by
  induction n generalizing v y with
  | zero => simpa [cnt] using Run.head (scaleFanout_end widths v y) (Run.zero _)
  | succ n ih =>
    have he : (fun j => cnt true (widths j * n) ++ (cnt true (widths j) ++ y j)) =
        (fun j => cnt true (widths j * (n + 1)) ++ y j) := by
      funext j
      rw [← List.append_assoc, cnt_add, Nat.mul_succ]
    have h := Run.head (scaleFanout_step widths v (cnt true n) y)
      (ih (some true) (fun j => cnt true (widths j) ++ y j))
    rw [he] at h
    exact h

private inductive CursorLabel where
  | seed
  | phase : Bool → FanoutLabel → CursorLabel
  | done
  deriving DecidableEq, Inhabited

private abbrev CursorStack (p : Nat) := Option (FanoutStack p)

private def cursorStackMap {p : Nat} (arity : Bool) : FanoutStack p → CursorStack p
  | none => if arity then none else some none
  | some j => some (some j)

private def cursorEmb (p : Nat) (arity : Bool) :
    SEmb (fun _ : FanoutStack p => Bool) (fun _ : CursorStack p => Bool) :=
  ⟨cursorStackMap arity, by
    intro k l h
    cases arity <;> cases k <;> cases l <;> simp_all [cursorStackMap], fun _ => Equiv.refl Bool⟩

private def cursorSeed {p : Nat} (base : Fin p → Nat) :
    TM2.Stmt (fun _ : FanoutStack p => Bool) FanoutLabel (Option Bool) :=
  pushScaledLanes base (List.finRange p) (.goto fun _ => .copy)

private def cursorMachine (p : Nat) (base arities counts : Fin p → Nat) :
    CursorLabel → TM2.Stmt (fun _ : CursorStack p => Bool) CursorLabel (Option Bool)
  | .seed => mapS (cursorEmb p true) (CursorLabel.phase true) (cursorSeed base)
  | .phase true .done => .goto fun _ => .phase false .copy
  | .phase false .done => .goto fun _ => .done
  | .phase arity l =>
    mapS (cursorEmb p arity) (CursorLabel.phase arity)
      (scaleFanout p (if arity then arities else counts) l)
  | .done => .halt

private def cursorStacks {p : Nat} (a c : List Bool) (lanes : Fin p → List Bool) :
    CursorStack p → List Bool
  | none => a
  | some k => fanoutStacks c lanes k

private def cursorCfg {p : Nat} (l : CursorLabel) (v : Option Bool) (a c : List Bool)
    (lanes : Fin p → List Bool) :
    TM2.Cfg (fun _ : CursorStack p => Bool) CursorLabel (Option Bool) :=
  ⟨some l, v, cursorStacks a c lanes⟩

private theorem cursor_agree {p : Nat} (arity : Bool) (a c : List Bool)
    (lanes : Fin p → List Bool) :
    Agree (cursorEmb p arity) (fanoutStacks (if arity then a else c) lanes)
      (cursorStacks a c lanes) := by
  intro k
  cases arity <;> cases k <;> simp [cursorEmb, cursorStackMap, cursorStacks, fanoutStacks]

private theorem cursor_outside {p : Nat} (arity : Bool) (k : FanoutStack p) :
    (cursorEmb p arity).e k ≠ (if arity then some none else none) := by
  cases arity <;> cases k <;> simp [cursorEmb, cursorStackMap]

private theorem cursor_identify {p : Nat} (arity : Bool) (src other : List Bool)
    (lanes : Fin p → List Bool) (T : CursorStack p → List Bool)
    (ha : Agree (cursorEmb p arity) (fanoutStacks src lanes) T)
    (hf : T (if arity then some none else none) = other) :
    T = cursorStacks (if arity then src else other) (if arity then other else src) lanes := by
  funext j
  have hi := ha none
  cases arity <;> rcases j with _ | (_ | k) <;>
    first
    | simpa [cursorEmb, cursorStackMap, cursorStacks, fanoutStacks] using hi
    | simpa [cursorStacks, fanoutStacks] using hf
    | simpa [cursorEmb, cursorStackMap, cursorStacks, fanoutStacks] using ha (some k)

private theorem cursor_seed_run {p : Nat} (base arities counts : Fin p → Nat) (v : Option Bool)
    (a c : List Bool) (lanes : Fin p → List Bool) :
    Run (cursorMachine p base arities counts) 1 (cursorCfg .seed v a c lanes)
      (cursorCfg (.phase true .copy) v a c (fun j => cnt true (base j) ++ lanes j)) := by
  have h := cursor_agree true a c lanes
  obtain ⟨T, he, ha, hf⟩ := stepAux_mapS (E := cursorEmb p true) (CursorLabel.phase true)
    (cursorSeed base) v (fanoutStacks a lanes) (cursorStacks a c lanes) h
  have hs : TM2.stepAux (cursorSeed base) v (fanoutStacks a lanes) =
      ⟨some .copy, v, fanoutStacks a (fun j => cnt true (base j) ++ lanes j)⟩ := by
    unfold cursorSeed
    rw [pushScaledLanes_run _ _ (List.nodup_finRange p)]
    simp [TM2.stepAux]
  rw [hs] at he ha
  have ht := cursor_identify true a c _ T ha (hf (some none) (cursor_outside true))
  rw [ht] at he
  apply Run.single
  exact he

private theorem cursor_scaled_run {p : Nat} (base arities counts : Fin p → Nat)
    (arity : Bool) (n : Nat) (v : Option Bool) (other : List Bool) (lanes : Fin p → List Bool) :
    Run (cursorMachine p base arities counts) (n + 1)
      (cursorCfg (.phase arity .copy) v (if arity then cnt true n else other)
        (if arity then other else cnt true n) lanes)
      (cursorCfg (.phase arity .done) none (if arity then [] else other)
        (if arity then other else [])
        (fun j => cnt true ((if arity then arities else counts) j * n) ++ lanes j)) := by
  let a := if arity then cnt true n else other
  let c := if arity then other else cnt true n
  let sc := if arity then arities else counts
  let dest := fun j => cnt true (sc j * n) ++ lanes j
  have hm : Embeds (cursorEmb p arity) (CursorLabel.phase arity)
      (scaleFanout p sc) (cursorMachine p base arities counts) := by
    intro l
    cases l
    · exact Or.inl (by cases arity <;> rfl)
    · exact Or.inr rfl
  have h : Agree (cursorEmb p arity) (fanoutStacks (cnt true n) lanes)
      (cursorStacks a c lanes) := by
    cases arity with
    | false => exact cursor_agree false a c lanes
    | true => exact cursor_agree true a c lanes
  obtain ⟨T, hr, ha, hf⟩ := run_embed (CursorLabel.phase arity) hm (n + 1)
    (some .copy) v (fanoutStacks (cnt true n) lanes) .done none
    (fanoutStacks [] dest) (cursorStacks a c lanes) (scaleFanout_run sc n v lanes) h
  have ho : T (if arity then some none else none) = other := by
    have hf' := hf _ (cursor_outside arity)
    cases arity <;> simpa [a, c, cursorStacks, fanoutStacks] using hf'
  rw [cursor_identify arity [] other dest T ha ho] at hr
  exact hr

/-- Seed all numeric registers with their constant offsets, then distribute the
old arity and frame count. After both input counters are drained, lane `j`
contains the selected affine function of the two original counters. -/
private theorem cursor_run {p : Nat} (base arities counts : Fin p → Nat) (a c : Nat)
    (v : Option Bool) (lanes : Fin p → List Bool) :
    Run (cursorMachine p base arities counts) (a + c + 5)
      (cursorCfg .seed v (cnt true a) (cnt true c) lanes)
      (cursorCfg .done none [] []
        (fun j => cnt true (counts j * c + arities j * a + base j) ++ lanes j)) := by
  let M := cursorMachine p base arities counts
  let L₀ := fun j => cnt true (base j) ++ lanes j
  let L₁ := fun j => cnt true (arities j * a) ++ L₀ j
  let L₂ := fun j => cnt true (counts j * c) ++ L₁ j
  have hs := cursor_seed_run base arities counts v (cnt true a) (cnt true c) lanes
  have ha : Run M (a + 1) (cursorCfg (.phase true .copy) v (cnt true a) (cnt true c) L₀)
      (cursorCfg (.phase true .done) none [] (cnt true c) L₁) :=
    cursor_scaled_run base arities counts true a v (cnt true c) L₀
  have hj : Run M 1 (cursorCfg (.phase true .done) none [] (cnt true c) L₁)
      (cursorCfg (.phase false .copy) none [] (cnt true c) L₁) := Run.single rfl
  have hc : Run M (c + 1) (cursorCfg (.phase false .copy) none [] (cnt true c) L₁)
      (cursorCfg (.phase false .done) none [] [] L₂) :=
    cursor_scaled_run base arities counts false c none [] L₁
  have hd : Run M 1 (cursorCfg (.phase false .done) none [] [] L₂)
      (cursorCfg .done none [] [] L₂) := Run.single rfl
  have he : L₂ = fun j => cnt true (counts j * c + arities j * a + base j) ++ lanes j := by
    funext j
    dsimp [L₂, L₁, L₀]
    rw [← List.append_assoc, ← List.append_assoc, cnt_add, cnt_add]
  have timeEq : 1 + (a + 1) + 1 + (c + 1) + 1 = a + c + 5 := by omega
  have run := ((((hs.trans ha).trans hj).trans hc).trans hd).of_eq timeEq
  rw [he] at run
  exact run

/-- Seven copy offsets, seven copy counts, then the two guard offset/count
pairs, the three fixed variable-index registers, and the two original headers. -/
private abbrev RoundNumericLane := Fin 23

private def roundLaneBase (j : RoundNumericLane) : Nat :=
  [2, 2, 2, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 4, 2, 3, 0, 0].getD j 0

private def roundLaneArity (j : RoundNumericLane) : Nat :=
  [0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0, 3, 7, 3, 3, 1, 0].getD j 0

private def roundLaneCount (j : RoundNumericLane) : Nat :=
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1].getD j 0

private def roundLaneValue (a c : Nat) (j : RoundNumericLane) : Nat :=
  roundLaneCount j * c + roundLaneArity j * a + roundLaneBase j

private def roundCursorMachine : CursorLabel →
    TM2.Stmt (fun _ : CursorStack 23 => Bool) CursorLabel (Option Bool) :=
  cursorMachine 23 roundLaneBase roundLaneArity roundLaneCount

private theorem roundCursor_run (a c : Nat) (v : Option Bool) :
    Run roundCursorMachine (a + c + 5)
      (cursorCfg .seed v (cnt true a) (cnt true c) (fun _ => []))
      (cursorCfg .done none [] [] (fun j => cnt true (roundLaneValue a c j))) := by
  simpa only [roundCursorMachine, roundLaneValue, List.append_nil] using
    cursor_run roundLaneBase roundLaneArity roundLaneCount a c v (fun _ => [])

private theorem roundCursor_copyOffsets (a c : Nat) :
    (roundOps a).filterMap (fun op => match op with
      | .copy k => some k
      | _ => none) =
      [roundLaneValue a c 0, roundLaneValue a c 1, roundLaneValue a c 2, roundLaneValue a c 3,
        roundLaneValue a c 4, roundLaneValue a c 5, roundLaneValue a c 6] := by
  simp [roundOps, roundLaneValue, roundLaneCount, roundLaneArity, roundLaneBase]
  omega

private theorem roundCursor_copyCounts (a c : Nat) (j : Fin 7) :
    roundLaneValue a c (Fin.natAdd 7 (Fin.castAdd 9 j)) = c := by
  let k (i : Fin 7) : RoundNumericLane := Fin.natAdd 7 (Fin.castAdd 9 i)
  have h : ∀ i : Fin 7, roundLaneCount (k i) = 1 ∧
      roundLaneArity (k i) = 0 ∧ roundLaneBase (k i) = 0 := by decide +kernel
  obtain ⟨hc, ha, hb⟩ := h j
  change roundLaneValue a c (k j) = c
  simp [roundLaneValue, hc, ha, hb]

private theorem roundCursor_guardRegisters (a c : Nat) :
    (roundOps a).filterMap (fun op => match op with
      | .guard k n => some (k, n)
      | _ => none) =
      [(roundLaneValue a c 14, roundLaneValue a c 15),
        (roundLaneValue a c 16, roundLaneValue a c 17)] := by
  simp [roundOps, roundLaneValue, roundLaneCount, roundLaneArity, roundLaneBase]
  omega

private theorem roundCursor_fixedRegisters (a c : Nat) :
    roundLaneValue a c 18 = 7 * a + 4 ∧ roundLaneValue a c 19 = 3 * a + 2 ∧
      roundLaneValue a c 20 = 3 * a + 3 ∧ roundLaneValue a c 21 = a ∧
      roundLaneValue a c 22 = c := by
  simp [roundLaneValue, roundLaneCount, roundLaneArity, roundLaneBase]

private abbrev RoundPrepStack := LoadStack 7 ⊕ RoundNumericLane

private inductive RoundPrepLabel where
  | load : LoadLabel → RoundPrepLabel
  | cursor : CursorLabel → RoundPrepLabel
  | ready
  deriving DecidableEq, Inhabited

private def prepLoadEmb : SEmb (fun _ : LoadStack 7 => Bool) (fun _ : RoundPrepStack => Bool) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl Bool⟩

private def prepCursorMap : CursorStack 23 → RoundPrepStack
  | none => .inl (.inr .arity)
  | some none => .inl (.inr .count)
  | some (some j) => .inr j

private def prepCursorEmb :
    SEmb (fun _ : CursorStack 23 => Bool) (fun _ : RoundPrepStack => Bool) :=
  ⟨prepCursorMap, by
    intro j k h
    rcases j with _ | (_ | j) <;> rcases k with _ | (_ | k) <;> simp_all [prepCursorMap],
    fun _ => Equiv.refl Bool⟩

private def prepMachine : RoundPrepLabel →
    TM2.Stmt (fun _ : RoundPrepStack => Bool) RoundPrepLabel (Option Bool)
  | .load .done => .goto fun _ => .cursor .seed
  | .load l => mapS prepLoadEmb RoundPrepLabel.load (loadMachine 7 l)
  | .cursor .done => .goto fun _ => .ready
  | .cursor l => mapS prepCursorEmb RoundPrepLabel.cursor (roundCursorMachine l)
  | .ready => .halt

private def prepStacks (input : List Bool) (body : Fin 7 → List Bool) (a c : List Bool)
    (numeric : RoundNumericLane → List Bool) : RoundPrepStack → List Bool
  | .inl k => loadStacks input [] body a c k
  | .inr j => numeric j

private def prepCfg (l : RoundPrepLabel) (v : Option Bool) (input : List Bool)
    (body : Fin 7 → List Bool) (a c : List Bool) (numeric : RoundNumericLane → List Bool) :
    TM2.Cfg (fun _ : RoundPrepStack => Bool) RoundPrepLabel (Option Bool) :=
  ⟨some l, v, prepStacks input body a c numeric⟩

private theorem prep_load_embeds :
    Embeds prepLoadEmb RoundPrepLabel.load (loadMachine 7) prepMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem prep_cursor_embeds :
    Embeds prepCursorEmb RoundPrepLabel.cursor roundCursorMachine prepMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem prep_load_run (a c : Nat) (v : Option Bool) (bits : List Bool) :
    Run prepMachine (a + c + 2 * bits.length + 10)
      (prepCfg (.load (.read (.header false .read))) v
        (header a ++ header c ++ bits) (fun _ => []) [] [] (fun _ => []))
      (prepCfg (.load .done) none [] (fun _ => bits) (cnt true a) (cnt true c) (fun _ => [])) := by
  let input := header a ++ header c ++ bits
  let S := loadStacks (p := 7) input [] (fun _ => []) [] []
  let T := loadStacks (p := 7) [] [] (fun _ => bits) (cnt true a) (cnt true c)
  let H := prepStacks input (fun _ => []) [] [] (fun _ => [])
  have h : Agree prepLoadEmb S H := by
    intro k
    simp [S, H, prepLoadEmb, prepStacks]
  obtain ⟨U, hr, hu, hf⟩ := run_embed RoundPrepLabel.load prep_load_embeds
    (a + c + 2 * bits.length + 10) (some (.read (.header false .read))) v S .done
    none T H (load_round_run 7 a c v bits) h
  have he : U = prepStacks [] (fun _ => bits) (cnt true a) (cnt true c) (fun _ => []) := by
    funext k
    cases k with
    | inl k => simpa [T, prepLoadEmb, prepStacks] using hu k
    | inr j => exact hf (.inr j) (fun _ => by simp [prepLoadEmb])
  rw [he] at hr
  exact hr

private theorem prep_cursor_run (a c : Nat) (v : Option Bool) (bits : List Bool) :
    Run prepMachine (a + c + 5)
      (prepCfg (.cursor .seed) v [] (fun _ => bits) (cnt true a) (cnt true c) (fun _ => []))
      (prepCfg (.cursor .done) none [] (fun _ => bits) [] []
        (fun j => cnt true (roundLaneValue a c j))) := by
  let S := cursorStacks (p := 23) (cnt true a) (cnt true c) (fun _ => [])
  let T := cursorStacks (p := 23) [] [] (fun j => cnt true (roundLaneValue a c j))
  let H := prepStacks [] (fun _ => bits) (cnt true a) (cnt true c) (fun _ => [])
  have h : Agree prepCursorEmb S H := by
    intro k
    rcases k with _ | (_ | j) <;>
      simp [S, H, prepCursorEmb, prepCursorMap, prepStacks, loadStacks, cursorStacks, fanoutStacks]
  obtain ⟨U, hr, hu, hf⟩ := run_embed RoundPrepLabel.cursor prep_cursor_embeds
    (a + c + 5) (some .seed) v S .done none T H (roundCursor_run a c v) h
  have he : U = prepStacks [] (fun _ => bits) [] [] (fun j => cnt true (roundLaneValue a c j)) := by
    funext k
    cases k with
    | inr j =>
      simpa [T, prepCursorEmb, prepCursorMap, prepStacks, cursorStacks, fanoutStacks] using
        hu (some (some j))
    | inl k =>
      rcases k with k | r
      · apply hf
        rintro (_ | (_ | j)) <;> simp [prepCursorEmb, prepCursorMap]
      · cases r with
        | arity =>
          simpa [T, prepCursorEmb, prepCursorMap, prepStacks, loadStacks, cursorStacks] using
            hu none
        | count =>
          simpa [T, prepCursorEmb, prepCursorMap, prepStacks, loadStacks, cursorStacks,
            fanoutStacks] using hu (some none)
        | temporary =>
          apply hf
          rintro (_ | (_ | j)) <;> simp [prepCursorEmb, prepCursorMap]
        | output =>
          apply hf
          rintro (_ | (_ | j)) <;> simp [prepCursorEmb, prepCursorMap]
  rw [he] at hr
  exact hr

/-- Load the old round body onto seven input lanes and fill the exact numeric
registers for the scheduler. Stack preparation takes a linear number of
transitions in the header and body lengths. -/
private theorem prep_round_run (a c : Nat) (v : Option Bool) (bits : List Bool) :
    Run prepMachine (2 * a + 2 * c + 2 * bits.length + 17)
      (prepCfg (.load (.read (.header false .read))) v
        (header a ++ header c ++ bits) (fun _ => []) [] [] (fun _ => []))
      (prepCfg .ready none [] (fun _ => bits) [] []
        (fun j => cnt true (roundLaneValue a c j))) := by
  have h := prep_load_run a c v bits
  have j : Run prepMachine 1
      (prepCfg (.load .done) none [] (fun _ => bits) (cnt true a) (cnt true c) (fun _ => []))
      (prepCfg (.cursor .seed) none [] (fun _ => bits) (cnt true a) (cnt true c)
        (fun _ => [])) := Run.single rfl
  have h' := prep_cursor_run a c none bits
  have j' : Run prepMachine 1
      (prepCfg (.cursor .done) none [] (fun _ => bits) [] []
        (fun k => cnt true (roundLaneValue a c k)))
      (prepCfg .ready none [] (fun _ => bits) [] [] (fun k => cnt true (roundLaneValue a c k))) :=
    Run.single rfl
  have steps : a + c + 2 * bits.length + 10 + 1 + (a + c + 5) + 1 =
      2 * a + 2 * c + 2 * bits.length + 17 := by omega
  exact (((h.trans j).trans h').trans j').of_eq steps

private inductive VarEmitStack where
  | index
  | out
  deriving DecidableEq, Inhabited

private inductive VarEmitLabel where
  | tag
  | index
  | delimiter
  | done
  deriving DecidableEq, Inhabited

private def varEmitStacks (i y : List Bool) : VarEmitStack → List Bool
  | .index => i
  | .out => y

private def varEmitCfg (l : VarEmitLabel) (v : Option Bool) (i y : List Bool) :
    TM2.Cfg (fun _ : VarEmitStack => Bool) VarEmitLabel (Option Bool) :=
  ⟨some l, v, varEmitStacks i y⟩

private def varEmitMachine : VarEmitLabel →
    TM2.Stmt (fun _ : VarEmitStack => Bool) VarEmitLabel (Option Bool)
  | .tag => emitR .out [false, false, false] .index
  | .index => xferE .index .out [true] .index .delimiter
  | .delimiter => emitR .out [false] .done
  | .done => .halt

private theorem varEmit_prepend {self next : VarEmitLabel} {block : List Bool}
    (h : varEmitMachine self = emitR .out block next) (v : Option Bool) (i y : List Bool) :
    Run varEmitMachine 1 (varEmitCfg self v i y) (varEmitCfg next v i (block ++ y)) := by
  have hrun := emitR_run h v (varEmitStacks i y)
  have hs : Function.update (varEmitStacks i y) .out (block ++ y) =
      varEmitStacks i (block ++ y) := by
    funext k
    cases k <;> rfl
  change Run varEmitMachine 1 (varEmitCfg self v i y)
    ⟨some next, v, varEmitStacks i (block ++ y)⟩
  rw [← hs]
  exact hrun

/-- Emit a variable reference into the reverse output stream and consume its dedicated
unary index register. The source index is read by the machine, not its finite control. -/
private theorem varEmit_run (n : Nat) (v : Option Bool) (y : List Bool) :
    Run varEmitMachine (n + 3) (varEmitCfg .tag v (cnt true n) y)
      (varEmitCfg .done (some false) [] ((Frame.var n).bits.reverse ++ y)) := by
  let tag := [false, false, false] ++ y
  let indexed := cnt true n ++ tag
  let S := varEmitStacks (cnt true n) tag
  have h₀ : Run varEmitMachine 1 (varEmitCfg .tag v (cnt true n) y)
      (varEmitCfg .index v (cnt true n) tag) := varEmit_prepend rfl v (cnt true n) y
  have h₁ : Run varEmitMachine (n + 1) (varEmitCfg .index v (cnt true n) tag)
      (varEmitCfg .delimiter (some false) [] indexed) := by
    have h : varEmitMachine .index =
        xferE .index .out (List.replicate 1 true) .index .delimiter := rfl
    have res := xferE_run h (by decide : (VarEmitStack.index : VarEmitStack) ≠ .out)
      true n v S (by rfl)
    rw [rep_replicate_true, Nat.one_mul] at res
    have eq : Function.update (Function.update S .index []) .out indexed =
        varEmitStacks [] indexed := by
      funext j
      cases j <;> rfl
    change Run varEmitMachine (n + 1) _ ⟨some .delimiter, some false, _⟩ at res
    change Function.update (Function.update S .index []) .out indexed = _ at eq
    rw [show List.replicate n true ++ S .out = indexed by rfl, eq] at res
    exact res
  have h₂ : Run varEmitMachine 1 (varEmitCfg .delimiter (some false) [] indexed)
      (varEmitCfg .done (some false) [] ([false] ++ indexed)) :=
    varEmit_prepend rfl (some false) [] indexed
  have steps : 1 + (n + 1) + 1 = n + 3 := by omega
  have out : [false] ++ indexed = (Frame.var n).bits.reverse ++ y := by
    simp [indexed, tag, cnt, header, Frame.bits, List.reverse_append, List.reverse_replicate,
      List.append_assoc]
  simpa only [out] using ((h₀.trans h₁).trans h₂).of_eq steps

/-- The finite scheduler uses only statically determined tag blocks and register addresses.
A variable index, shifted input offset, or guard count is taken from a numeric register. -/
private inductive RoundInstr where
  | tags (fs : List Frame)
  | reference (register : Fin 3)
  | copy (lane : Fin 7)
  | guard (rightBlock : Bool)

private def copyOffsetReg (j : Fin 7) : RoundNumericLane := Fin.castAdd 16 j

private def copyCountReg (j : Fin 7) : RoundNumericLane := Fin.natAdd 7 (Fin.castAdd 9 j)

private def guardOffsetReg (r : Bool) : RoundNumericLane := if r then 14 else 16

private def guardCountReg (r : Bool) : RoundNumericLane := if r then 15 else 17

private def varIndexReg (j : Fin 3) : RoundNumericLane := Fin.natAdd 18 (Fin.castAdd 2 j)

private def RoundInstr.frames (a c : Nat) (src : List Frame) : RoundInstr → List Frame
  | .tags fs => fs
  | .reference j => [.var (roundLaneValue a c (varIndexReg j))]
  | .copy j => src.map (Frame.shift (roundLaneValue a c (copyOffsetReg j)))
  | .guard r => guardFrames (roundLaneValue a c (guardOffsetReg r))
      (roundLaneValue a c (guardCountReg r))

private def roundSchedule : List RoundInstr :=
  [.tags [.or, .and, .not], .reference 0, .tags [.and, .and, .lit true, .and, .and],
    .copy 0, .copy 1, .copy 2, .guard true, .tags [.and], .reference 0, .tags [.and],
    .guard false, .tags [.and, .not, .and], .reference 1, .reference 2, .tags [.and, .and],
    .copy 3, .copy 4, .tags [.and], .copy 5, .copy 6]

private theorem roundSchedule_length : roundSchedule.length = 20 := rfl

private theorem roundSchedule_copy_count (a c : Nat) (j : Fin 7) :
    roundLaneValue a c (copyCountReg j) = c := roundCursor_copyCounts a c j

/-- The numeric registers are the only variable inputs to the fixed schedule; its
expansion emits exactly the existing round operation stream in the original order. -/
private theorem roundSchedule_frames (a c : Nat) (src : List Frame) :
    roundSchedule.flatMap (RoundInstr.frames a c src) =
      (roundOps a).flatMap (RoundOp.expand src) := by
  have indices : 7 * a + 4 = 2 + (a + a + a) + (2 + (a + a + (a + a))) ∧
      3 * a + 2 = 2 + (a + a + a) ∧ 3 * a + 3 = 2 + (a + a + a) + 1 := by omega
  have offsets :
      4 + 3 * a = 2 + (a + a + a) + 2 ∧
      4 + 4 * a = 2 + (a + a + a) + (2 + a) ∧
      4 + 5 * a = 2 + (a + a + a) + (2 + (a + a)) ∧
      4 + 6 * a = 2 + (a + a + a) + (2 + ((a + a) + a)) := by omega
  have copy₂ : 2 + 2 * a = a + a + 2 := by omega
  have guard₀ : 2 + 4 * a = a + a + (a + a) + 2 := by omega
  have copy₃ : 3 * a + 4 = 2 + (a + (a + a) + 2) := by omega
  simp [roundSchedule, RoundInstr.frames, roundOps, RoundOp.expand, copyOffsetReg,
    guardOffsetReg, guardCountReg, varIndexReg, Fin.castAdd, Fin.natAdd, roundLaneValue,
    roundLaneBase, roundLaneArity, roundLaneCount, Nat.add_comm,
    indices.1, indices.2.1, indices.2.2, offsets.2.1, offsets.2.2.1, offsets.2.2.2,
    copy₂, guard₀, copy₃]

private theorem roundSchedule_formula (f : Formula) :
    roundSchedule.flatMap (RoundInstr.frames f.arity (frames f.body).length (frames f.body)) =
      frames (round f).body := by
  rw [roundSchedule_frames]
  exact roundOps_frames f

private inductive CloneIndexStack where
  | src
  | spill
  | copy
  deriving DecidableEq, Inhabited

private inductive CloneIndexLabel where
  | fork
  | restore
  | done
  deriving DecidableEq, Inhabited

private def cloneIndexStacks (s t c : List Bool) : CloneIndexStack → List Bool
  | .src => s
  | .spill => t
  | .copy => c

private def cloneIndexCfg (l : CloneIndexLabel) (v : Option Bool) (s t c : List Bool) :
    TM2.Cfg (fun _ : CloneIndexStack => Bool) CloneIndexLabel (Option Bool) :=
  ⟨some l, v, cloneIndexStacks s t c⟩

private def cloneIndexMachine : CloneIndexLabel →
    TM2.Stmt (fun _ : CloneIndexStack => Bool) CloneIndexLabel (Option Bool)
  | .fork => xfer .src [⟨.spill, true⟩, ⟨.copy, true⟩] .fork .restore
  | .restore => xferE .spill .src [true] .restore .done
  | .done => .halt

private theorem cloneIndex_fork (n : Nat) (v : Option Bool) :
    Run cloneIndexMachine (n + 1) (cloneIndexCfg .fork v (cnt true n) [] [])
      (cloneIndexCfg .restore (some false) [] (cnt true n) (cnt true n)) := by
  let S := cloneIndexStacks (cnt true n) [] []
  have h := xfer_run (M := cloneIndexMachine) (self := .fork) (k := .src)
    (ps := [⟨.spill, true⟩, ⟨.copy, true⟩]) rfl (pair_nodupKeys _ _ (by decide))
    (by decide) true n v S rfl
  have hs : addU [⟨.spill, true⟩, ⟨.copy, true⟩] n (Function.update S .src []) =
      cloneIndexStacks [] (cnt true n) (cnt true n) := by
    funext k
    cases k
    · rw [addU_pair_ne _ _ _ _ (by decide) (by decide), Function.update_self]
      rfl
    · rw [addU_pair_fst, Function.update_of_ne (by decide)]
      simp [S, cloneIndexStacks]
    · rw [addU_pair_snd _ _ _ _ (by decide), Function.update_of_ne (by decide)]
      simp [S, cloneIndexStacks]
  rw [hs] at h
  exact h

private theorem cloneIndex_restore (n : Nat) (v : Option Bool) :
    Run cloneIndexMachine (n + 1) (cloneIndexCfg .restore v [] (cnt true n) (cnt true n))
      (cloneIndexCfg .done (some false) (cnt true n) [] (cnt true n)) := by
  let S := cloneIndexStacks [] (cnt true n) (cnt true n)
  have h : cloneIndexMachine .restore =
      xferE .spill .src (List.replicate 1 true) .restore .done := rfl
  have hr := xferE_run h (by decide : (CloneIndexStack.spill : CloneIndexStack) ≠ .src)
    true n v S (by rfl)
  rw [rep_replicate_true, Nat.one_mul] at hr
  have hs : Function.update (Function.update S .spill []) .src (cnt true n ++ S .src) =
      cloneIndexStacks (cnt true n) [] (cnt true n) := by
    funext k
    cases k <;> simp [S, cloneIndexStacks, Function.update]
  rw [hs] at hr
  exact hr

/-- Preserve the selector index and put an independent stack copy alongside it.
Both occurrences of the selector reference can then consume their own copies. -/
private theorem cloneIndex_run (n : Nat) (v : Option Bool) :
    Run cloneIndexMachine (2 * n + 2) (cloneIndexCfg .fork v (cnt true n) [] [])
      (cloneIndexCfg .done (some false) (cnt true n) [] (cnt true n)) := by
  have timeEq : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  exact ((cloneIndex_fork n v).trans (cloneIndex_restore n (some false))).of_eq timeEq

/-- The scheduler reuses the prepared stacks and adds one spare selector index. -/
private abbrev ScheduleStack := RoundPrepStack ⊕ Unit

private def scheduleInput (k : StageStack 7) : ScheduleStack := .inl (.inl (.inl k))
private def scheduleNumeric (j : RoundNumericLane) : ScheduleStack := .inl (.inr j)
private def scheduleTemp : ScheduleStack := .inl (.inl (.inr .temporary))
private def scheduleOut : ScheduleStack := .inl (.inl (.inr .output))
private def scheduleSpare : ScheduleStack := .inr ()

private def scheduleLoopMap (input : StageStack 7) (offset count : RoundNumericLane) :
    LoopStack → ScheduleStack
  | .inl .input => scheduleInput input
  | .inl .offset => scheduleNumeric offset
  | .inl .temp => scheduleTemp
  | .inl .output => scheduleOut
  | .inr _ => scheduleNumeric count

private def scheduleLoopEmb (input : StageStack 7) (offset count : RoundNumericLane)
    (hne : offset ≠ count) : SEmb (fun _ : LoopStack => Bool) (fun _ : ScheduleStack => Bool) :=
  ⟨scheduleLoopMap input offset count, by
    intro a b h
    rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
    · cases a <;> cases b <;>
        simp_all [scheduleLoopMap, scheduleInput, scheduleNumeric, scheduleTemp, scheduleOut]
    · cases a <;>
        simp_all [scheduleLoopMap, scheduleInput, scheduleNumeric, scheduleTemp, scheduleOut]
    · cases b <;>
        simp_all [scheduleLoopMap, scheduleInput, scheduleNumeric, scheduleTemp, scheduleOut,
          Ne.symm hne]
    · rfl, fun _ => Equiv.refl Bool⟩

private theorem copy_regs_ne (j : Fin 7) : copyOffsetReg j ≠ copyCountReg j := by
  intro h
  have h' := congrArg Fin.val h
  simp [copyOffsetReg, copyCountReg, Fin.castAdd, Fin.natAdd] at h'

private def scheduleCopyEmb (j : Fin 7) :
    SEmb (fun _ : LoopStack => Bool) (fun _ : ScheduleStack => Bool) :=
  scheduleLoopEmb (some (some j)) (copyOffsetReg j) (copyCountReg j) (copy_regs_ne j)

private def scheduleGuardEmb (r : Bool) :
    SEmb (fun _ : LoopStack => Bool) (fun _ : ScheduleStack => Bool) :=
  scheduleLoopEmb none (guardOffsetReg r) (guardCountReg r) (by cases r <;> decide)

private def scheduleCloneMap : CloneIndexStack → ScheduleStack
  | .src => scheduleNumeric (varIndexReg 0)
  | .spill => scheduleTemp
  | .copy => scheduleSpare

private def scheduleCloneEmb :
    SEmb (fun _ : CloneIndexStack => Bool) (fun _ : ScheduleStack => Bool) :=
  ⟨scheduleCloneMap, by
    intro a b h
    cases a <;> cases b <;> simp_all [scheduleCloneMap, scheduleNumeric, scheduleTemp,
      scheduleSpare], fun _ => Equiv.refl Bool⟩

private def scheduleRefMap (first : Bool) (j : Fin 3) : VarEmitStack → ScheduleStack
  | .index => if first then scheduleSpare else scheduleNumeric (varIndexReg j)
  | .out => scheduleOut

private def scheduleRefEmb (first : Bool) (j : Fin 3) :
    SEmb (fun _ : VarEmitStack => Bool) (fun _ : ScheduleStack => Bool) :=
  ⟨scheduleRefMap first j, by
    intro a b h
    cases first <;> cases a <;> cases b <;>
      simp_all [scheduleRefMap, scheduleSpare, scheduleNumeric, scheduleOut],
    fun _ => Equiv.refl Bool⟩

private abbrev StepIndex := Fin 20

private def scheduleInstruction (k : StepIndex) : RoundInstr :=
  roundSchedule[k.val]'(by simpa only [roundSchedule_length] using k.isLt)

private inductive ScheduleLabel where
  | clone (l : CloneIndexLabel)
  | dispatch (k : StepIndex)
  | copy (k : StepIndex) (l : FrameLoopLabel)
  | guard (k : StepIndex) (l : GuardLabel)
  | reference (k : StepIndex) (l : VarEmitLabel)
  | done
  deriving DecidableEq, Inhabited

private def scheduleNext (k : StepIndex) : ScheduleLabel :=
  if h : k.val + 1 < 20 then .dispatch ⟨k.val + 1, h⟩ else .done

/-- The actual finite-control interpreter for the twenty static instructions.
A local subroutine's return state goes to the next instruction rather than halting. -/
private def scheduleMachine : ScheduleLabel →
    TM2.Stmt (fun _ : ScheduleStack => Bool) ScheduleLabel (Option Bool)
  | .clone .done => .goto fun _ => .dispatch 0
  | .clone l => mapS scheduleCloneEmb ScheduleLabel.clone (cloneIndexMachine l)
  | .dispatch k =>
    match scheduleInstruction k with
    | .tags fs => emitR scheduleOut (bitsOf fs).reverse (scheduleNext k)
    | .reference _ => .goto fun _ => .reference k .tag
    | .copy _ => .goto fun _ => .copy k .check
    | .guard _ => .goto fun _ => .guard k .check
  | .copy k .done => .goto fun _ => scheduleNext k
  | .copy k l =>
    match scheduleInstruction k with
    | .copy j => mapS (scheduleCopyEmb j) (ScheduleLabel.copy k) (frameLoopMachine l)
    | _ => .halt
  | .guard k .done => .goto fun _ => scheduleNext k
  | .guard k l =>
    match scheduleInstruction k with
    | .guard r => mapS (scheduleGuardEmb r) (ScheduleLabel.guard k) (guardMachine l)
    | _ => .halt
  | .reference k .done => .goto fun _ => scheduleNext k
  | .reference k l =>
    match scheduleInstruction k with
    | .reference j =>
      mapS (scheduleRefEmb (decide (k.val = 1)) j) (ScheduleLabel.reference k) (varEmitMachine l)
    | _ => .halt
  | .done => .halt

private theorem schedule_clone_embeds :
    Embeds scheduleCloneEmb ScheduleLabel.clone cloneIndexMachine scheduleMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem schedule_copy_embeds (k : StepIndex) (j : Fin 7)
    (h : scheduleInstruction k = .copy j) :
    Embeds (scheduleCopyEmb j) (ScheduleLabel.copy k) frameLoopMachine scheduleMachine := by
  intro l
  cases l
  · exact Or.inl (by simp only [scheduleMachine, h])
  · exact Or.inl (by simp only [scheduleMachine, h])
  · exact Or.inr rfl

private theorem schedule_guard_embeds (k : StepIndex) (r : Bool)
    (h : scheduleInstruction k = .guard r) :
    Embeds (scheduleGuardEmb r) (ScheduleLabel.guard k) guardMachine scheduleMachine := by
  intro l
  cases l <;> first | exact Or.inr rfl | exact Or.inl (by simp only [scheduleMachine, h])

private theorem schedule_ref_embeds (k : StepIndex) (j : Fin 3)
    (h : scheduleInstruction k = .reference j) :
    Embeds (scheduleRefEmb (decide (k.val = 1)) j) (ScheduleLabel.reference k)
      varEmitMachine scheduleMachine := by
  intro l
  cases l <;> first | exact Or.inr rfl | exact Or.inl (by simp only [scheduleMachine, h])

private def scheduleCfg (l : ScheduleLabel) (v : Option Bool) (S : ScheduleStack → List Bool) :
    TM2.Cfg (fun _ : ScheduleStack => Bool) ScheduleLabel (Option Bool) := ⟨some l, v, S⟩

private theorem schedule_tags_run (k : StepIndex) (fs : List Frame)
    (hk : scheduleInstruction k = .tags fs) (v : Option Bool) (S : ScheduleStack → List Bool) :
    Run scheduleMachine 1 (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (scheduleNext k) v
        (Function.update S scheduleOut ((bitsOf fs).reverse ++ S scheduleOut))) := by
  have h : scheduleMachine (.dispatch k) =
      emitR scheduleOut (bitsOf fs).reverse (scheduleNext k) := by
    simp only [scheduleMachine, hk]
  exact emitR_run h v S

private theorem schedule_clone_run (n : Nat) (v : Option Bool) (S : ScheduleStack → List Bool)
    (ha : Agree scheduleCloneEmb (cloneIndexStacks (cnt true n) [] []) S) :
    ∃ T, Run scheduleMachine (2 * n + 3) (scheduleCfg (.clone .fork) v S)
      (scheduleCfg (.dispatch 0) (some false) T) ∧
      Agree scheduleCloneEmb (cloneIndexStacks (cnt true n) [] (cnt true n)) T ∧
      MetaMathlibExt.TM2Embedding.Frame scheduleCloneEmb S T := by
  obtain ⟨T, h, ha', hf⟩ := run_embed ScheduleLabel.clone schedule_clone_embeds (2 * n + 2)
    (some .fork) v (cloneIndexStacks (cnt true n) [] []) .done (some false)
    (cloneIndexStacks (cnt true n) [] (cnt true n)) S (cloneIndex_run n v) ha
  have h₁ : Run scheduleMachine 1 (scheduleCfg (.clone .done) (some false) T)
      (scheduleCfg (.dispatch 0) (some false) T) := Run.single rfl
  exact ⟨T, (h.trans h₁).of_eq (by omega), ha', hf⟩

private theorem schedule_copy_run (k : StepIndex) (j : Fin 7) (hk : scheduleInstruction k = .copy j)
    (offset : Nat) (fs : List Frame) (v : Option Bool) (y : List Bool)
    (S : ScheduleStack → List Bool)
    (ha : Agree (scheduleCopyEmb j)
      (loopStacks (shiftStacks (bitsOf fs) (cnt true offset) [] y) (cnt true fs.length)) S) :
    ∃ T, Run scheduleMachine (framesCost offset fs + 2) (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (scheduleNext k) none T) ∧
      Agree (scheduleCopyEmb j) (loopStacks (shiftStacks [] (cnt true offset) []
        ((bitsOf (fs.map (Frame.shift offset))).reverse ++ y)) []) T ∧
      MetaMathlibExt.TM2Embedding.Frame (scheduleCopyEmb j) S T := by
  let A := loopStacks (shiftStacks (bitsOf fs) (cnt true offset) [] y) (cnt true fs.length)
  let B := loopStacks (shiftStacks [] (cnt true offset) []
    ((bitsOf (fs.map (Frame.shift offset))).reverse ++ y)) []
  have localRun : Run frameLoopMachine (framesCost offset fs) ⟨some .check, v, A⟩
      ⟨some .done, none, B⟩ := by
    simpa only [loopCfg, List.append_nil, A, B] using frameLoop_run offset fs v [] y
  obtain ⟨T, hr, hu, hf⟩ := run_embed (ScheduleLabel.copy k) (schedule_copy_embeds k j hk)
    (framesCost offset fs) (some .check) v A .done none B S localRun ha
  have start : Run scheduleMachine 1 (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (.copy k .check) v S) := by
    apply Run.single
    rw [scheduleMachine, hk]
    rfl
  have stop : Run scheduleMachine 1 (scheduleCfg (.copy k .done) none T)
      (scheduleCfg (scheduleNext k) none T) := Run.single rfl
  have cost : 1 + framesCost offset fs + 1 = framesCost offset fs + 2 := by omega
  exact ⟨T, ((start.trans hr).trans stop).of_eq cost, hu, hf⟩

private theorem schedule_guard_run (k : StepIndex) (r : Bool)
    (hk : scheduleInstruction k = .guard r) (offset count : Nat) (v : Option Bool)
    (i y : List Bool) (S : ScheduleStack → List Bool)
    (ha : Agree (scheduleGuardEmb r)
      (loopStacks (shiftStacks i (cnt true offset) [] y) (cnt true count)) S) :
    ∃ T, Run scheduleMachine (guardCost offset count + 2) (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (scheduleNext k) none T) ∧
      Agree (scheduleGuardEmb r) (loopStacks (shiftStacks i (cnt true (offset + count)) []
        ((bitsOf (guardFrames offset count)).reverse ++ y)) []) T ∧
      MetaMathlibExt.TM2Embedding.Frame (scheduleGuardEmb r) S T := by
  let A := loopStacks (shiftStacks i (cnt true offset) [] y) (cnt true count)
  let B := loopStacks (shiftStacks i (cnt true (offset + count)) []
    ((bitsOf (guardFrames offset count)).reverse ++ y)) []
  have localRun : Run guardMachine (guardCost offset count) ⟨some .check, v, A⟩
      ⟨some .done, none, B⟩ := guard_run offset count v i y
  obtain ⟨T, hr, hu, hf⟩ := run_embed (ScheduleLabel.guard k) (schedule_guard_embeds k r hk)
    (guardCost offset count) (some .check) v A .done none B S localRun ha
  have start : Run scheduleMachine 1 (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (.guard k .check) v S) := by
    apply Run.single
    rw [scheduleMachine, hk]
    rfl
  have stop : Run scheduleMachine 1 (scheduleCfg (.guard k .done) none T)
      (scheduleCfg (scheduleNext k) none T) := Run.single rfl
  have cost : 1 + guardCost offset count + 1 = guardCost offset count + 2 := by omega
  exact ⟨T, ((start.trans hr).trans stop).of_eq cost, hu, hf⟩

private theorem schedule_ref_run (k : StepIndex) (j : Fin 3)
    (hk : scheduleInstruction k = .reference j) (index : Nat) (v : Option Bool)
    (y : List Bool) (S : ScheduleStack → List Bool)
    (ha : Agree (scheduleRefEmb (decide (k.val = 1)) j) (varEmitStacks (cnt true index) y) S) :
    ∃ T, Run scheduleMachine (index + 5) (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (scheduleNext k) (some false) T) ∧
      Agree (scheduleRefEmb (decide (k.val = 1)) j)
        (varEmitStacks [] ((Frame.var index).bits.reverse ++ y)) T ∧
      MetaMathlibExt.TM2Embedding.Frame (scheduleRefEmb (decide (k.val = 1)) j) S T := by
  obtain ⟨T, hr, hu, hf⟩ := run_embed (ScheduleLabel.reference k) (schedule_ref_embeds k j hk)
    (index + 3) (some .tag) v (varEmitStacks (cnt true index) y) .done (some false)
    (varEmitStacks [] ((Frame.var index).bits.reverse ++ y)) S (varEmit_run index v y) ha
  have start : Run scheduleMachine 1 (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (.reference k .tag) v S) := by
    apply Run.single
    rw [scheduleMachine, hk]
    rfl
  have stop : Run scheduleMachine 1 (scheduleCfg (.reference k .done) (some false) T)
      (scheduleCfg (scheduleNext k) (some false) T) := Run.single rfl
  have cost : 1 + (index + 3) + 1 = index + 5 := by omega
  exact ⟨T, ((start.trans hr).trans stop).of_eq cost, hu, hf⟩

private def scheduleRefSlot (k : StepIndex) (j : Fin 3) : ScheduleStack :=
  scheduleRefMap (decide (k.val = 1)) j .index

private def scheduleBodySlot (j : Fin 7) : ScheduleStack := scheduleInput (some (some j))

/-- Per-instruction disposable operands. Output and restored shared scratch are
not disposable. The guard's input stack is read but its contents are preserved. -/
private def scheduleOperands (k : StepIndex) : List ScheduleStack :=
  match scheduleInstruction k with
  | .tags _ => []
  | .reference j => [scheduleRefSlot k j]
  | .copy j => [scheduleBodySlot j, scheduleNumeric (copyOffsetReg j),
      scheduleNumeric (copyCountReg j)]
  | .guard r => [scheduleNumeric (guardOffsetReg r), scheduleNumeric (guardCountReg r)]

/-- No later instruction needs an operand owned by an earlier instruction. In
particular, the two selector occurrences use different physical index stacks. -/
private theorem schedule_operands_disjoint :
    ∀ i j : StepIndex, i.val < j.val → ∀ s ∈ scheduleOperands j, s ∉ scheduleOperands i := by
  decide +kernel

private theorem schedule_operands_not_temp :
    ∀ k : StepIndex, scheduleTemp ∉ scheduleOperands k := by decide +kernel

private theorem schedule_operands_not_out :
    ∀ k : StepIndex, scheduleOut ∉ scheduleOperands k := by decide +kernel

private theorem schedule_reference_on_spare : scheduleInstruction 1 = .reference 0 := rfl
private theorem schedule_reference_on_original : scheduleInstruction 8 = .reference 0 := rfl

/-- Ready numeric slots use the prepared affine value. The extra slot holds only
the duplicate selector introduced by `cloneIndexMachine`. -/
private def scheduleReserved (a c : Nat) (bits : List Bool) : ScheduleStack → List Bool
  | .inl k => prepStacks [] (fun _ => bits) [] [] (fun j => cnt true (roundLaneValue a c j)) k
  | .inr _ => cnt true (roundLaneValue a c (varIndexReg 0))

private theorem scheduleReserved_body (a c : Nat) (bits : List Bool) (j : Fin 7) :
    scheduleReserved a c bits (scheduleBodySlot j) = bits := rfl

private theorem scheduleReserved_numeric (a c : Nat) (bits : List Bool) (j : RoundNumericLane) :
    scheduleReserved a c bits (scheduleNumeric j) = cnt true (roundLaneValue a c j) := rfl

private theorem scheduleReserved_ref (a c : Nat) (bits : List Bool) (k : StepIndex) (j : Fin 3)
    (hk : scheduleInstruction k = .reference j) :
    scheduleReserved a c bits (scheduleRefSlot k j) =
      cnt true (roundLaneValue a c (varIndexReg j)) := by
  by_cases h : k.val = 1
  · have eq : k = 1 := Fin.ext h
    subst k
    have hj : j = 0 := RoundInstr.reference.inj (hk.symm.trans schedule_reference_on_spare)
    subst j
    rfl
  · simp [scheduleRefSlot, scheduleRefMap, h, scheduleNumeric, scheduleReserved, prepStacks]

/-- The instruction still owns each operand in its original prepared representation, and the
shared temporary stack is empty. The output stack may already hold a prefix of the result. -/
private def ReadyForSchedule (k : StepIndex) (a : Nat) (fs : List Frame)
    (S : ScheduleStack → List Bool) : Prop :=
  S scheduleTemp = [] ∧ ∀ r ∈ scheduleOperands k,
    S r = scheduleReserved a fs.length (bitsOf fs) r

private theorem schedule_copy_agree (k : StepIndex) (j : Fin 7)
    (hk : scheduleInstruction k = .copy j) (a : Nat) (fs : List Frame)
    (S : ScheduleStack → List Bool) (h : ReadyForSchedule k a fs S) :
    Agree (scheduleCopyEmb j)
      (loopStacks (shiftStacks (bitsOf fs)
        (cnt true (roundLaneValue a fs.length (copyOffsetReg j))) [] (S scheduleOut))
        (cnt true fs.length)) S := by
  have hbody := h.2 (scheduleBodySlot j) (by simp [scheduleOperands, hk])
  have hoff := h.2 (scheduleNumeric (copyOffsetReg j)) (by simp [scheduleOperands, hk])
  have hcnt := h.2 (scheduleNumeric (copyCountReg j)) (by simp [scheduleOperands, hk])
  rintro (s | ⟨⟩)
  · cases s with
    | input =>
      rw [scheduleReserved_body] at hbody
      simpa [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, scheduleBodySlot,
        loopStacks, shiftStacks] using hbody
    | offset =>
      simpa [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks,
        scheduleReserved_numeric] using hoff
    | temp =>
      simpa [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks] using h.1
    | output => simp [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks]
  · simpa [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks,
      scheduleReserved_numeric, roundSchedule_copy_count] using hcnt

private theorem schedule_guard_agree (k : StepIndex) (b : Bool)
    (hk : scheduleInstruction k = .guard b) (a : Nat) (fs : List Frame)
    (S : ScheduleStack → List Bool) (h : ReadyForSchedule k a fs S) :
    Agree (scheduleGuardEmb b) (loopStacks (shiftStacks (S (scheduleInput none))
      (cnt true (roundLaneValue a fs.length (guardOffsetReg b))) [] (S scheduleOut))
      (cnt true (roundLaneValue a fs.length (guardCountReg b)))) S := by
  have hoff := h.2 (scheduleNumeric (guardOffsetReg b)) (by simp [scheduleOperands, hk])
  have hcnt := h.2 (scheduleNumeric (guardCountReg b)) (by simp [scheduleOperands, hk])
  rintro (s | ⟨⟩)
  · cases s with
    | input => simp [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks]
    | offset =>
      simpa [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks,
        scheduleReserved_numeric] using hoff
    | temp =>
      simpa [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks] using h.1
    | output => simp [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks]
  · simpa [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks,
      scheduleReserved_numeric] using hcnt

private theorem schedule_ref_agree (k : StepIndex) (j : Fin 3)
    (hk : scheduleInstruction k = .reference j) (a : Nat) (fs : List Frame)
    (S : ScheduleStack → List Bool) (h : ReadyForSchedule k a fs S) :
    Agree (scheduleRefEmb (decide (k.val = 1)) j)
      (varEmitStacks (cnt true (roundLaneValue a fs.length (varIndexReg j))) (S scheduleOut))
      S := by
  have hidx := h.2 (scheduleRefSlot k j) (by simp [scheduleOperands, hk])
  intro s
  cases s with
  | index =>
    rw [scheduleReserved_ref a fs.length (bitsOf fs) k j hk] at hidx
    simpa [scheduleRefEmb, scheduleRefSlot, varEmitStacks] using hidx
  | out => simp [scheduleRefEmb, scheduleRefMap, varEmitStacks]

/-- A scheduler instruction changes only its own operands and the accumulated output. -/
private def SchedulePreserves (k : StepIndex) (S T : ScheduleStack → List Bool) : Prop :=
  ∀ r, r ∉ scheduleOperands k → r ≠ scheduleTemp → r ≠ scheduleOut → T r = S r

private theorem schedule_copy_preserves (k : StepIndex) (j : Fin 7)
    (hk : scheduleInstruction k = .copy j) (S T : ScheduleStack → List Bool)
    (hf : MetaMathlibExt.TM2Embedding.Frame (scheduleCopyEmb j) S T) :
    SchedulePreserves k S T := by
  intro r hr ht ho
  have hb : scheduleBodySlot j ≠ r := fun h => hr (h ▸ by simp [scheduleOperands, hk])
  have h₁ : scheduleNumeric (copyOffsetReg j) ≠ r :=
    fun h => hr (h ▸ by simp [scheduleOperands, hk])
  have h₂ : scheduleNumeric (copyCountReg j) ≠ r :=
    fun h => hr (h ▸ by simp [scheduleOperands, hk])
  apply hf
  rintro (s | ⟨⟩)
  · cases s
    · exact hb
    · exact h₁
    · exact Ne.symm ht
    · exact Ne.symm ho
  · exact h₂

private theorem schedule_guard_preserves (k : StepIndex) (b : Bool)
    (hk : scheduleInstruction k = .guard b) (S T : ScheduleStack → List Bool)
    (hi : T (scheduleInput none) = S (scheduleInput none))
    (hf : MetaMathlibExt.TM2Embedding.Frame (scheduleGuardEmb b) S T) :
    SchedulePreserves k S T := by
  intro r hr ht ho
  by_cases h : r = scheduleInput none
  · exact h.symm ▸ hi
  · have h₁ : scheduleNumeric (guardOffsetReg b) ≠ r :=
      fun h' => hr (h' ▸ by simp [scheduleOperands, hk])
    have h₂ : scheduleNumeric (guardCountReg b) ≠ r :=
      fun h' => hr (h' ▸ by simp [scheduleOperands, hk])
    apply hf
    rintro (s | ⟨⟩)
    · cases s
      · exact Ne.symm h
      · exact h₁
      · exact Ne.symm ht
      · exact Ne.symm ho
    · exact h₂

private theorem schedule_ref_preserves (k : StepIndex) (j : Fin 3)
    (hk : scheduleInstruction k = .reference j) (S T : ScheduleStack → List Bool)
    (hf : MetaMathlibExt.TM2Embedding.Frame (scheduleRefEmb (decide (k.val = 1)) j) S T) :
    SchedulePreserves k S T := by
  intro r hr _ ho
  have h₁ : scheduleRefSlot k j ≠ r := fun h => hr (h ▸ by simp [scheduleOperands, hk])
  apply hf
  intro s
  cases s
  · exact h₁
  · exact Ne.symm ho

private theorem schedule_tags_preserves (k : StepIndex) (S : ScheduleStack → List Bool)
    (out : List Bool) : SchedulePreserves k S (Function.update S scheduleOut out) := by
  intro r _ _ hr
  exact Function.update_of_ne hr _ _

private def scheduleCost (a : Nat) (fs : List Frame) (k : StepIndex) : Nat :=
  match scheduleInstruction k with
  | .tags _ => 1
  | .reference j => roundLaneValue a fs.length (varIndexReg j) + 5
  | .copy j => framesCost (roundLaneValue a fs.length (copyOffsetReg j)) fs + 2
  | .guard r => guardCost (roundLaneValue a fs.length (guardOffsetReg r))
      (roundLaneValue a fs.length (guardCountReg r)) + 2

/-- Dispatch one instruction, prepend its exact reversed bit stream to the
accumulated output, and leave the shared temporary stack empty. -/
private theorem schedule_step_run (k : StepIndex) (a : Nat) (fs : List Frame) (v : Option Bool)
    (S : ScheduleStack → List Bool) (h : ReadyForSchedule k a fs S) :
    ∃ w T, Run scheduleMachine (scheduleCost a fs k) (scheduleCfg (.dispatch k) v S)
      (scheduleCfg (scheduleNext k) w T) ∧
      T scheduleOut = (bitsOf (RoundInstr.frames a fs.length fs
        (scheduleInstruction k))).reverse ++ S scheduleOut ∧
      T scheduleTemp = [] ∧ SchedulePreserves k S T := by
  cases hk : scheduleInstruction k with
  | tags gs =>
    let y := (bitsOf gs).reverse ++ S scheduleOut
    let T := Function.update S scheduleOut y
    refine ⟨v, T, ?_, ?_, ?_, schedule_tags_preserves k S y⟩
    · simpa only [scheduleCost, hk, T, y] using schedule_tags_run k gs hk v S
    · exact Function.update_self _ _ _
    · exact (Function.update_of_ne (by decide : scheduleTemp ≠ scheduleOut) _ _).trans h.1
  | reference j =>
    let index := roundLaneValue a fs.length (varIndexReg j)
    obtain ⟨T, hr, ha, hf⟩ := schedule_ref_run k j hk index v (S scheduleOut) S
      (schedule_ref_agree k j hk a fs S h)
    refine ⟨some false, T, ?_, ?_, ?_, schedule_ref_preserves k j hk S T hf⟩
    · simpa only [scheduleCost, hk, index] using hr
    · simpa [scheduleRefEmb, scheduleRefMap, varEmitStacks, RoundInstr.frames, index,
        bitsOf_cons, bitsOf_nil] using ha .out
    · have hp := hf scheduleTemp (fun i => by
        cases i <;> by_cases h' : k.val = 1 <;>
          simp [scheduleRefEmb, scheduleRefMap, scheduleTemp, scheduleOut, scheduleSpare,
            scheduleNumeric, h'])
      exact hp.trans h.1
  | copy j =>
    let offset := roundLaneValue a fs.length (copyOffsetReg j)
    obtain ⟨T, hr, ha, hf⟩ := schedule_copy_run k j hk offset fs v (S scheduleOut) S
      (schedule_copy_agree k j hk a fs S h)
    refine ⟨none, T, ?_, ?_, ?_, schedule_copy_preserves k j hk S T hf⟩
    · simpa only [scheduleCost, hk, offset] using hr
    · simpa [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks,
        RoundInstr.frames, offset] using ha (.inl .output)
    · simpa [scheduleCopyEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks]
        using ha (.inl .temp)
  | guard b =>
    let offset := roundLaneValue a fs.length (guardOffsetReg b)
    let count := roundLaneValue a fs.length (guardCountReg b)
    obtain ⟨T, hr, ha, hf⟩ := schedule_guard_run k b hk offset count v
      (S (scheduleInput none)) (S scheduleOut) S (schedule_guard_agree k b hk a fs S h)
    have hi : T (scheduleInput none) = S (scheduleInput none) := by
      simpa [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks]
        using ha (.inl .input)
    refine ⟨none, T, ?_, ?_, ?_, schedule_guard_preserves k b hk S T hi hf⟩
    · simpa only [scheduleCost, hk, offset, count] using hr
    · simpa [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks,
        RoundInstr.frames, offset, count] using ha (.inl .output)
    · simpa [scheduleGuardEmb, scheduleLoopEmb, scheduleLoopMap, loopStacks, shiftStacks]
        using ha (.inl .temp)

private theorem ReadyForSchedule.advance {k j : StepIndex} {a : Nat} {fs : List Frame}
    {S T : ScheduleStack → List Bool} (hk : k.val < j.val) (h : ReadyForSchedule j a fs S)
    (ht : T scheduleTemp = []) (hp : SchedulePreserves k S T) : ReadyForSchedule j a fs T := by
  refine ⟨ht, fun r hr => ?_⟩
  have h₁ : r ∉ scheduleOperands k := schedule_operands_disjoint k j hk r hr
  have h₂ : r ≠ scheduleTemp := fun e => schedule_operands_not_temp j (e ▸ hr)
  have h₃ : r ≠ scheduleOut := fun e => schedule_operands_not_out j (e ▸ hr)
  exact (hp r h₁ h₂ h₃).trans (h.2 r hr)

private def scheduleSuffix (k : Nat) : List StepIndex := (List.finRange 20).drop k

private def scheduleSuffixCost (a : Nat) (fs : List Frame) (k : Nat) : Nat :=
  ((scheduleSuffix k).map (scheduleCost a fs)).sum

private def scheduleSuffixFrames (a : Nat) (fs : List Frame) (k : Nat) : List Frame :=
  (scheduleSuffix k).flatMap (fun j => RoundInstr.frames a fs.length fs (scheduleInstruction j))

private theorem scheduleSuffix_cons (k : StepIndex) :
    scheduleSuffix k.val = k :: scheduleSuffix (k.val + 1) := by
  have hk : k.val < (List.finRange 20).length := by simp
  rw [scheduleSuffix, List.drop_eq_getElem_cons hk, List.getElem_finRange]
  rfl

private theorem scheduleSuffix_done (k : Nat) (hk : 20 ≤ k) : scheduleSuffix k = [] :=
  List.drop_eq_nil_iff.mpr (by simpa using hk)

/-- Execute every remaining instruction. The exact time is the sum of their
costs, and the output is the reverse of the concatenated emitted blocks. -/
private theorem schedule_suffix_run (k : StepIndex) (a : Nat) (fs : List Frame) (v : Option Bool)
    (S : ScheduleStack → List Bool)
    (h : ∀ j : StepIndex, k.val ≤ j.val → ReadyForSchedule j a fs S) :
    ∃ w T, Run scheduleMachine (scheduleSuffixCost a fs k.val) (scheduleCfg (.dispatch k) v S)
      (scheduleCfg .done w T) ∧
      T scheduleOut = (bitsOf (scheduleSuffixFrames a fs k.val)).reverse ++ S scheduleOut ∧
      T scheduleTemp = [] ∧
      ∀ r, r ≠ scheduleTemp → r ≠ scheduleOut →
        (∀ j : StepIndex, k.val ≤ j.val → r ∉ scheduleOperands j) → T r = S r := by
  obtain ⟨v', T, hr, ho, ht, hp⟩ := schedule_step_run k a fs v S (h k le_rfl)
  have hc : scheduleSuffixCost a fs k.val =
      scheduleCost a fs k + scheduleSuffixCost a fs (k.val + 1) := by
    simp only [scheduleSuffixCost, scheduleSuffix_cons k, List.map_cons, List.sum_cons]
  have hframes : scheduleSuffixFrames a fs k.val =
      RoundInstr.frames a fs.length fs (scheduleInstruction k) ++
        scheduleSuffixFrames a fs (k.val + 1) := by
    simp only [scheduleSuffixFrames, scheduleSuffix_cons k, List.flatMap_cons]
  by_cases hn : k.val + 1 < 20
  · let j : StepIndex := ⟨k.val + 1, hn⟩
    have hj : scheduleNext k = .dispatch j := by simp [scheduleNext, hn, j]
    have hl (l : StepIndex) (hle : j.val ≤ l.val) : ReadyForSchedule l a fs T := by
      have hlt : k.val < l.val := hle
      exact (h l hlt.le).advance hlt ht hp
    obtain ⟨w, U, hrun, hout, htmp, hkeep⟩ := schedule_suffix_run j a fs v' T hl
    rw [hj] at hr
    refine ⟨w, U, ?_, ?_, htmp, ?_⟩
    · rw [hc]
      exact hr.trans hrun
    · rw [hframes]
      simpa only [bitsOf, List.flatMap_append, List.reverse_append, List.append_assoc, ho, j]
        using hout
    · intro r htmp hout hlive
      have hkj : k.val ≤ j.val := Nat.le_succ _
      exact (hkeep r htmp hout (fun l hl => hlive l (hkj.trans hl))).trans
        (hp r (hlive k le_rfl) htmp hout)
  · have he := scheduleSuffix_done (k.val + 1) (Nat.le_of_not_gt hn)
    have hd : scheduleNext k = .done := by simp [scheduleNext, hn]
    rw [hd] at hr
    refine ⟨v', T, ?_, ?_, ht, ?_⟩
    · rw [hc]
      simpa only [scheduleSuffixCost, he, List.map_nil, List.sum_nil, Nat.add_zero] using hr
    · rw [hframes]
      simpa only [scheduleSuffixFrames, he, List.flatMap_nil, List.append_nil] using ho
    · exact fun r htmp hout hlive => hp r (hlive k le_rfl) htmp hout
termination_by 20 - k.val
decreasing_by omega

private theorem schedule_frames_eq (a : Nat) (fs : List Frame) :
    scheduleSuffixFrames a fs 0 = roundSchedule.flatMap (RoundInstr.frames a fs.length fs) := by
  have h : (List.finRange 20).map scheduleInstruction = roundSchedule := rfl
  rw [← h, List.flatMap_map]
  rfl

private def scheduleBeforeClone (a c : Nat) (bits : List Bool) : ScheduleStack → List Bool
  | .inl s => scheduleReserved a c bits (.inl s)
  | .inr _ => []

private theorem schedule_clone_agree (a c : Nat) (bits : List Bool) :
    Agree scheduleCloneEmb
      (cloneIndexStacks (cnt true (roundLaneValue a c (varIndexReg 0))) [] [])
      (scheduleBeforeClone a c bits) := by
  intro s
  cases s <;> simp [scheduleBeforeClone, scheduleCloneEmb, scheduleCloneMap, cloneIndexStacks,
    scheduleReserved, scheduleNumeric, scheduleTemp, scheduleSpare, prepStacks, loadStacks]

private theorem schedule_clone_post (a c : Nat) (bits : List Bool) (T : ScheduleStack → List Bool)
    (ha : Agree scheduleCloneEmb (cloneIndexStacks
      (cnt true (roundLaneValue a c (varIndexReg 0))) []
      (cnt true (roundLaneValue a c (varIndexReg 0)))) T)
    (hf : MetaMathlibExt.TM2Embedding.Frame scheduleCloneEmb (scheduleBeforeClone a c bits) T) :
    T = scheduleReserved a c bits := by
  funext s
  by_cases h : ∃ k, scheduleCloneEmb.e k = s
  · obtain ⟨k, rfl⟩ := h
    have source := ha .src
    have spill := ha .spill
    have copy := ha .copy
    cases k <;> first
    | simpa [scheduleCloneEmb, scheduleCloneMap, cloneIndexStacks, scheduleReserved,
        scheduleNumeric, prepStacks] using source
    | simpa [scheduleCloneEmb, scheduleCloneMap, cloneIndexStacks, scheduleReserved,
        scheduleTemp, prepStacks, loadStacks] using spill
    | simpa [scheduleCloneEmb, scheduleCloneMap, cloneIndexStacks, scheduleReserved,
        scheduleSpare] using copy
  · have hp := hf s (fun k hk => h ⟨k, hk⟩)
    cases s with
    | inl s => exact hp
    | inr u =>
      cases u
      exact (h ⟨.copy, rfl⟩).elim

private theorem schedule_header_regs_not_owned :
    ∀ i, scheduleNumeric 21 ∉ scheduleOperands i ∧ scheduleNumeric 22 ∉ scheduleOperands i := by
  decide +kernel

/-- Run the complete fixed body scheduler from prepared input, including the
selector duplication, preserving the original two header counters. -/
private theorem schedule_body_run (a : Nat) (fs : List Frame) (v : Option Bool) :
    ∃ u T, Run scheduleMachine
      (2 * roundLaneValue a fs.length (varIndexReg 0) + 3 + scheduleSuffixCost a fs 0)
      (scheduleCfg (.clone .fork) v (scheduleBeforeClone a fs.length (bitsOf fs)))
      (scheduleCfg .done u T) ∧
      T scheduleOut = (bitsOf ((roundOps a).flatMap (RoundOp.expand fs))).reverse ∧
      T scheduleTemp = [] ∧ T (scheduleNumeric 21) = cnt true a ∧
      T (scheduleNumeric 22) = cnt true fs.length := by
  let c := fs.length
  let b := bitsOf fs
  let n := roundLaneValue a c (varIndexReg 0)
  obtain ⟨S, hc, ha, hf⟩ := schedule_clone_run n v (scheduleBeforeClone a c b)
    (schedule_clone_agree a c b)
  have hs := schedule_clone_post a c b S ha hf
  subst S
  have hready : ∀ j : StepIndex, (0 : StepIndex).val ≤ j.val →
      ReadyForSchedule j a fs (scheduleReserved a c b) := fun _ _ => ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨u, T, hr, ho, ht, hp⟩ :=
    schedule_suffix_run 0 a fs (some false) (scheduleReserved a c b) hready
  have hout : scheduleReserved a c b scheduleOut = [] := rfl
  refine ⟨u, T, hc.trans hr, ?_, ht, ?_, ?_⟩
  · have ho' : T scheduleOut = (bitsOf (scheduleSuffixFrames a fs 0)).reverse ++
        scheduleReserved a c b scheduleOut := ho
    simpa only [schedule_frames_eq, roundSchedule_frames, hout, List.append_nil] using ho'
  · have h := hp (scheduleNumeric 21) (by decide) (by decide)
      (fun j _ => (schedule_header_regs_not_owned j).1)
    rw [h, scheduleReserved_numeric, (roundCursor_fixedRegisters a c).2.2.2.1]
  · have h := hp (scheduleNumeric 22) (by decide) (by decide)
      (fun j _ => (schedule_header_regs_not_owned j).2)
    rw [h, scheduleReserved_numeric, (roundCursor_fixedRegisters a c).2.2.2.2]

private theorem copyOffset_reg_le (a c : Nat) (j : Fin 7) :
    roundLaneValue a c (copyOffsetReg j) ≤ 7 * a + 4 := by
  have h : ∀ j : Fin 7, roundLaneCount (copyOffsetReg j) = 0 ∧
      roundLaneArity (copyOffsetReg j) ≤ 7 ∧ roundLaneBase (copyOffsetReg j) ≤ 4 := by
    decide +kernel
  obtain ⟨hcount, harity, hbase⟩ := h j
  simp only [roundLaneValue, hcount, Nat.zero_mul, Nat.zero_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right a harity) hbase

private theorem refIndex_reg_le (a c : Nat) (j : Fin 3) :
    roundLaneValue a c (varIndexReg j) ≤ 7 * a + 4 := by
  have h : ∀ j : Fin 3, roundLaneCount (varIndexReg j) = 0 ∧
      roundLaneArity (varIndexReg j) ≤ 7 ∧ roundLaneBase (varIndexReg j) ≤ 4 := by
    decide +kernel
  obtain ⟨hcount, harity, hbase⟩ := h j
  simp only [roundLaneValue, hcount, Nat.zero_mul, Nat.zero_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right a harity) hbase

private theorem guard_regs_le (a c : Nat) (r : Bool) :
    roundLaneValue a c (guardOffsetReg r) + roundLaneValue a c (guardCountReg r) ≤ 7 * a + 4 := by
  cases r <;> simp [guardOffsetReg, guardCountReg, roundLaneValue, roundLaneCount,
    roundLaneArity, roundLaneBase] <;> omega

private theorem scheduleCost_le (a : Nat) (fs : List Frame) (k : StepIndex) :
    scheduleCost a fs k ≤ 102 * (a + (bitsOf fs).length + 1) ^ 2 := by
  let w := a + (bitsOf fs).length + 1
  change scheduleCost a fs k ≤ 102 * w ^ 2
  have hw : 1 ≤ w := by dsimp [w]; omega
  have ha : a ≤ w := by dsimp [w]; omega
  have hw' : w ≤ w ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right w hw
  cases hk : scheduleInstruction k with
  | tags _ =>
    simp only [scheduleCost, hk]
    omega
  | reference j =>
    have h := refIndex_reg_le a fs.length j
    simp only [scheduleCost, hk]
    omega
  | copy j =>
    have h := copy_cost_quadratic a (roundLaneValue a fs.length (copyOffsetReg j)) fs
      (copyOffset_reg_le a fs.length j)
    change framesCost (roundLaneValue a fs.length (copyOffsetReg j)) fs ≤ 15 * w ^ 2 at h
    simp only [scheduleCost, hk]
    omega
  | guard r =>
    have h := guard_cost_quadratic a (roundLaneValue a fs.length (guardOffsetReg r))
      (roundLaneValue a fs.length (guardCountReg r)) fs (guard_regs_le a fs.length r)
    change guardCost (roundLaneValue a fs.length (guardOffsetReg r))
      (roundLaneValue a fs.length (guardCountReg r)) ≤ 100 * w ^ 2 at h
    simp only [scheduleCost, hk]
    omega

private theorem schedule_cost_list_le (a : Nat) (fs : List Frame) (steps : List StepIndex) :
    (steps.map (scheduleCost a fs)).sum ≤ steps.length *
      (102 * (a + (bitsOf fs).length + 1) ^ 2) := by
  induction steps with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (scheduleCost_le a fs k) ih).trans_eq (Nat.add_comm _ _)

/-- The actual body execution, including selector duplication and all dispatch and
return instructions, uses quadratically many transitions in the old arity and body bits. -/
private theorem schedule_with_clone_cost_le (a : Nat) (fs : List Frame) :
    2 * roundLaneValue a fs.length (varIndexReg 0) + 3 + scheduleSuffixCost a fs 0 ≤
      2054 * (a + (bitsOf fs).length + 1) ^ 2 := by
  let w := a + (bitsOf fs).length + 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have ha : a + 1 ≤ w := by dsimp [w]; omega
  have hw' : w ≤ w ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right w hw
  have hi := refIndex_reg_le a fs.length 0
  have hs : scheduleSuffixCost a fs 0 ≤ 2040 * w ^ 2 := by
    have h := schedule_cost_list_le a fs (scheduleSuffix 0)
    rw [show (scheduleSuffix 0).length = 20 by rfl] at h
    change scheduleSuffixCost a fs 0 ≤ 20 * (102 * w ^ 2) at h
    omega
  change _ ≤ 2054 * w ^ 2
  omega

private inductive RoundCoreLabel where
  | prep : RoundPrepLabel → RoundCoreLabel
  | body : ScheduleLabel → RoundCoreLabel
  deriving DecidableEq, Inhabited

private def prepCoreEmb :
    SEmb (fun _ : RoundPrepStack => Bool) (fun _ : ScheduleStack => Bool) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl Bool⟩

private def bodyCoreEmb :
    SEmb (fun _ : ScheduleStack => Bool) (fun _ : ScheduleStack => Bool) :=
  ⟨id, fun _ _ h => h, fun _ => Equiv.refl Bool⟩

private def roundCoreMachine : RoundCoreLabel →
    TM2.Stmt (fun _ : ScheduleStack => Bool) RoundCoreLabel (Option Bool)
  | .prep .ready => .goto fun _ => .body (.clone .fork)
  | .prep l => mapS prepCoreEmb RoundCoreLabel.prep (prepMachine l)
  | .body l => mapS bodyCoreEmb RoundCoreLabel.body (scheduleMachine l)

private def coreCfg (l : RoundCoreLabel) (v : Option Bool) (S : ScheduleStack → List Bool) :
    TM2.Cfg (fun _ : ScheduleStack => Bool) RoundCoreLabel (Option Bool) := ⟨some l, v, S⟩

private def coreLoadStacks (bits : List Bool) : ScheduleStack → List Bool
  | .inl s => prepStacks bits (fun _ => []) [] [] (fun _ => []) s
  | .inr _ => []

private abbrev coreEntry := RoundCoreLabel.prep (.load (.read (.header false .read)))

private theorem prep_core_embeds :
    Embeds prepCoreEmb RoundCoreLabel.prep prepMachine roundCoreMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem roundCore_prep_run (a c : Nat) (v : Option Bool) (bits : List Bool) :
    Run roundCoreMachine (2 * a + 2 * c + 2 * bits.length + 18)
      (coreCfg coreEntry v (coreLoadStacks (header a ++ header c ++ bits)))
      (coreCfg (.body (.clone .fork)) none (scheduleBeforeClone a c bits)) := by
  let raw := header a ++ header c ++ bits
  let A := prepStacks raw (fun _ => []) [] [] (fun _ => [])
  let B := prepStacks [] (fun _ => bits) [] [] (fun j => cnt true (roundLaneValue a c j))
  have hA : Agree prepCoreEmb A (coreLoadStacks raw) := by
    intro k
    simp [prepCoreEmb, A, coreLoadStacks]
  obtain ⟨U, hr, hu, hf⟩ := run_embed RoundCoreLabel.prep prep_core_embeds
    (2 * a + 2 * c + 2 * bits.length + 17) (some (.load (.read (.header false .read)))) v A
    .ready none B (coreLoadStacks raw) (prep_round_run a c v bits) hA
  have hU : U = scheduleBeforeClone a c bits := by
    funext s
    cases s with
    | inl k => simpa [B, prepCoreEmb, scheduleBeforeClone, scheduleReserved] using hu k
    | inr k => exact hf (.inr k) (fun _ => by simp [prepCoreEmb])
  rw [hU] at hr
  have h₁ : Run roundCoreMachine 1
      (coreCfg (.prep .ready) none (scheduleBeforeClone a c bits))
      (coreCfg (.body (.clone .fork)) none (scheduleBeforeClone a c bits)) := Run.single rfl
  have htime : 2 * a + 2 * c + 2 * bits.length + 17 + 1 =
      2 * a + 2 * c + 2 * bits.length + 18 := by omega
  exact (hr.trans h₁).of_eq htime

private theorem body_core_lift {n : Nat} {l₀ l₁ : ScheduleLabel} {v₀ v₁ : Option Bool}
    {A B : ScheduleStack → List Bool}
    (h : Run scheduleMachine n (scheduleCfg l₀ v₀ A) (scheduleCfg l₁ v₁ B)) :
    Run roundCoreMachine n (coreCfg (.body l₀) v₀ A) (coreCfg (.body l₁) v₁ B) := by
  exact run_embed_exact_of_agree_frame bodyCoreEmb RoundCoreLabel.body (fun _ => rfl) h
    (fun _ => by simp [bodyCoreEmb]) (fun _ => by simp [bodyCoreEmb])
    (fun r hn => (hn r rfl).elim)

private def roundCoreCost (a : Nat) (fs : List Frame) : Nat :=
  2 * a + 2 * fs.length + 2 * (bitsOf fs).length + 18 +
    (2 * roundLaneValue a fs.length (varIndexReg 0) + 3 + scheduleSuffixCost a fs 0)

/-- A counted encoded body is parsed and staged, then one full round's new
body is emitted backwards. The original arity and frame count remain available
for writing the next encoded headers. -/
private theorem roundCore_run (f : Formula) (v : Option Bool) :
    ∃ u T, Run roundCoreMachine (roundCoreCost f.arity (frames f.body))
      (coreCfg coreEntry v (coreLoadStacks
        (header f.arity ++ header (frames f.body).length ++ bitsOf (frames f.body))))
      (coreCfg (.body .done) u T) ∧ T scheduleOut = (bitsOf (frames (round f).body)).reverse ∧
      T scheduleTemp = [] ∧ T (scheduleNumeric 21) = cnt true f.arity ∧
      T (scheduleNumeric 22) = cnt true (frames f.body).length := by
  let fs := frames f.body
  have hp := roundCore_prep_run f.arity fs.length v (bitsOf fs)
  obtain ⟨u, T, hb, ho, ht, ha, hc⟩ := schedule_body_run f.arity fs none
  refine ⟨u, T, hp.trans (body_core_lift hb), ?_, ht, ha, hc⟩
  exact ho.trans (congrArg (fun gs => (bitsOf gs).reverse) (roundOps_frames f))

private theorem roundCore_cost_le (a : Nat) (fs : List Frame) :
    roundCoreCost a fs ≤ 2072 * (a + (bitsOf fs).length + 1) ^ 2 := by
  let w := a + (bitsOf fs).length + 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hw' : w ≤ w ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right w hw
  have hp : 2 * a + 2 * fs.length + 2 * (bitsOf fs).length + 18 ≤ 18 * w := by
    have hf := frames_length_le_bitsOf fs
    dsimp [w]
    omega
  have hs := schedule_with_clone_cost_le a fs
  change _ ≤ 2054 * w ^ 2 at hs
  unfold roundCoreCost
  change _ ≤ 2072 * w ^ 2
  omega

private abbrev FinishStack := HC ⊕ Unit

private inductive FinishLabel where
  | reverse : FanoutLabel → FinishLabel
  | header : HL → FinishLabel
  deriving DecidableEq, Inhabited

private def finishReverseMap : FanoutStack 1 → FinishStack
  | none => .inr ()
  | some _ => .inl .out

private def finishReverseEmb : SEmb (fun _ : FanoutStack 1 => Bool) (fun _ : FinishStack => Bool) :=
  ⟨finishReverseMap, by
    intro i j h
    cases i <;> cases j
    · rfl
    · cases h
    · cases h
    · congr
      apply Subsingleton.elim, fun _ => Equiv.refl Bool⟩

private def finishHeaderEmb : SEmb (fun _ : HC => Bool) (fun _ : FinishStack => Bool) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl Bool⟩

private def finishMachine : FinishLabel →
    TM2.Stmt (fun _ : FinishStack => Bool) FinishLabel (Option Bool)
  | .reverse .done => .goto fun _ => .header .forkArity
  | .reverse l => mapS finishReverseEmb FinishLabel.reverse (fanoutMachine 1 l)
  | .header l => mapS finishHeaderEmb FinishLabel.header (emitHeaderMachine l)

private def finishStacks (a c i y : List Bool) : FinishStack → List Bool
  | .inl k => emitHeaderStacks a c [] [] y k
  | .inr _ => i

private def finishCfg (l : FinishLabel) (v : Option Bool) (a c i y : List Bool) :
    TM2.Cfg (fun _ : FinishStack => Bool) FinishLabel (Option Bool) :=
  ⟨some l, v, finishStacks a c i y⟩

private theorem finish_reverse (v : Option Bool) (a c i : List Bool) :
    Run finishMachine (i.length + 2) (finishCfg (.reverse .copy) v a c i [])
      (finishCfg (.header .forkArity) none a c [] i.reverse) := by
  let A := fanoutStacks (p := 1) i (fun _ => [])
  let B := fanoutStacks (p := 1) [] (fun _ => i.reverse)
  let S := finishStacks a c i []
  let T := finishStacks a c [] i.reverse
  have ha : Agree finishReverseEmb A S := by
    intro k
    cases k <;> simp [A, S, finishReverseEmb, finishReverseMap, finishStacks, emitHeaderStacks,
      fanoutStacks]
  have he : Embeds finishReverseEmb FinishLabel.reverse (fanoutMachine 1) finishMachine := by
    intro l
    cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hr : Run (fanoutMachine 1) (i.length + 1) ⟨some .copy, v, A⟩ ⟨some .done, none, B⟩ := by
    simpa only [A, B, fanoutCfg, List.append_nil] using fanout_run (p := 1) i v (fun _ => [])
  obtain ⟨U, hu, hagree, hf⟩ := run_embed FinishLabel.reverse he _ _ _ _ _ _ _ S hr ha
  have hU : U = T := by
    have hi := hagree none
    have hy := hagree (some 0)
    funext k
    cases k with
    | inr u =>
      cases u
      simpa [T, finishReverseEmb, finishReverseMap, finishStacks, B, fanoutStacks] using hi
    | inl k =>
      cases k
      all_goals first
      | simpa [T, finishReverseEmb, finishReverseMap, finishStacks, emitHeaderStacks, B,
          fanoutStacks] using hy
      | exact hf _ (fun j => by cases j <;> simp [finishReverseEmb, finishReverseMap])
  rw [hU] at hu
  exact hu.trans (Run.single rfl)

private theorem finish_header (v : Option Bool) (a c : Nat) (bits : List Bool) :
    Run finishMachine (3 * a + c + 8)
      (finishCfg (.header .forkArity) v (cnt true a) (cnt true c) [] bits)
      (finishCfg (.header .done) (some false) [] [] []
        (header (7 * a + 5) ++ header (7 * c + 21 * a + 34) ++ bits)) := by
  let result := header (7 * a + 5) ++ header (7 * c + 21 * a + 34) ++ bits
  have h₁ : Agree finishHeaderEmb (emitHeaderStacks (cnt true a) (cnt true c) [] [] bits)
      (finishStacks (cnt true a) (cnt true c) [] bits) := by
    intro k
    simp [finishHeaderEmb, finishStacks]
  have h₂ : Agree finishHeaderEmb (emitHeaderStacks [] [] [] [] result)
      (finishStacks [] [] [] result) := by
    intro k
    simp [finishHeaderEmb, finishStacks]
  have hf : MetaMathlibExt.TM2Embedding.Frame finishHeaderEmb
      (finishStacks (cnt true a) (cnt true c) [] bits) (finishStacks [] [] [] result) := by
    intro k hk
    cases k with
    | inl s => exact (hk s rfl).elim
    | inr s => rfl
  exact run_embed_exact_of_agree_frame finishHeaderEmb FinishLabel.header (fun _ => rfl)
    (emitHeader_run a c v bits) h₁ h₂ hf

/-- A backward body and the old unary counts are converted to the next counted
encoding. All five work stacks are empty at the end, with no decoding of the body. -/
private theorem finish_round (a c : Nat) (bits : List Bool) (v : Option Bool) :
    Run finishMachine (bits.length + 3 * a + c + 10)
      (finishCfg (.reverse .copy) v (cnt true a) (cnt true c) bits.reverse [])
      (finishCfg (.header .done) (some false) [] [] []
        (header (7 * a + 5) ++ header (7 * c + 21 * a + 34) ++ bits)) := by
  have h := finish_reverse v (cnt true a) (cnt true c) bits.reverse
  rw [List.length_reverse, List.reverse_reverse] at h
  exact (h.trans (finish_header none a c bits)).of_eq (by omega)

private abbrev RoundPipeStack := ScheduleStack ⊕ Bool

private instance pipeStackDecEq : DecidableEq RoundPipeStack := fun x y =>
  match x, y with
  | .inl a, .inl b => decidable_of_iff (a = b) (by simp)
  | .inr a, .inr b => decidable_of_iff (a = b) (by simp)
  | .inl _, .inr _ => isFalse (by intro h; cases h)
  | .inr _, .inl _ => isFalse (by intro h; cases h)

private inductive RoundPipeLabel where
  | core : RoundCoreLabel → RoundPipeLabel
  | finish : FinishLabel → RoundPipeLabel
  deriving DecidableEq, Inhabited

private def pipeCoreEmb : SEmb (fun _ : ScheduleStack => Bool) (fun _ : RoundPipeStack => Bool) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl Bool⟩

private def pipeFinishMap : FinishStack → RoundPipeStack
  | .inr _ => .inl scheduleOut
  | .inl .arity => .inl (scheduleNumeric 21)
  | .inl .count => .inl (scheduleNumeric 22)
  | .inl .left => .inr false
  | .inl .right => .inr true
  | .inl .out => .inl scheduleTemp

private theorem pipeFinishMap_injective : Function.Injective pipeFinishMap := by
  intro i j h
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · cases i <;> cases j <;> simp_all [pipeFinishMap, scheduleNumeric, scheduleTemp]
  · cases i <;> simp_all [pipeFinishMap, scheduleNumeric, scheduleTemp, scheduleOut]
  · cases j <;> simp_all [pipeFinishMap, scheduleNumeric, scheduleTemp, scheduleOut]
  · rfl

private def pipeFinishEmb : SEmb (fun _ : FinishStack => Bool) (fun _ : RoundPipeStack => Bool) :=
  ⟨pipeFinishMap, pipeFinishMap_injective, fun _ => Equiv.refl Bool⟩

private def roundPipeMachine : RoundPipeLabel →
    TM2.Stmt (fun _ : RoundPipeStack => Bool) RoundPipeLabel (Option Bool)
  | .core (.body .done) => .goto fun _ => .finish (.reverse .copy)
  | .core l => mapS pipeCoreEmb RoundPipeLabel.core (roundCoreMachine l)
  | .finish l => mapS pipeFinishEmb RoundPipeLabel.finish (finishMachine l)

private def corePipeStacks (S : ScheduleStack → List Bool) : RoundPipeStack → List Bool
  | .inl s => S s
  | .inr _ => []

private def pipeCfg (l : RoundPipeLabel) (v : Option Bool) (S : RoundPipeStack → List Bool) :
    TM2.Cfg (fun _ : RoundPipeStack => Bool) RoundPipeLabel (Option Bool) := ⟨some l, v, S⟩

private theorem pipe_core_embeds :
    Embeds pipeCoreEmb RoundPipeLabel.core roundCoreMachine roundPipeMachine := by
  intro l
  cases l with
  | prep l => exact Or.inl rfl
  | body l =>
    cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem pipe_core_lift {n : Nat} {l₀ : RoundCoreLabel} {v₀ v₁ : Option Bool}
    {S₀ S₁ : ScheduleStack → List Bool}
    (h : Run roundCoreMachine n (coreCfg l₀ v₀ S₀) (coreCfg (.body .done) v₁ S₁)) :
    Run roundPipeMachine (n + 1) (pipeCfg (.core l₀) v₀ (corePipeStacks S₀))
      (pipeCfg (.finish (.reverse .copy)) v₁ (corePipeStacks S₁)) := by
  have ha : Agree pipeCoreEmb S₀ (corePipeStacks S₀) := by
    intro k
    simp [pipeCoreEmb, corePipeStacks]
  obtain ⟨T, hr, ht, hf⟩ := run_embed RoundPipeLabel.core pipe_core_embeds n (some l₀) v₀ S₀
    (.body .done) v₁ S₁ (corePipeStacks S₀) h ha
  have hT : T = corePipeStacks S₁ := by
    funext k
    cases k with
    | inl s => simpa [pipeCoreEmb, corePipeStacks] using ht s
    | inr s => exact hf (.inr s) (fun _ => by simp [pipeCoreEmb])
  rw [hT] at hr
  exact hr.trans (Run.single rfl)

private theorem pipe_finish_agree (S : ScheduleStack → List Bool) (a c : Nat) (bits : List Bool)
    (ho : S scheduleOut = bits.reverse) (ht : S scheduleTemp = [])
    (ha : S (scheduleNumeric 21) = cnt true a) (hc : S (scheduleNumeric 22) = cnt true c) :
    Agree pipeFinishEmb (finishStacks (cnt true a) (cnt true c) bits.reverse [])
      (corePipeStacks S) := by
  intro k
  cases k with
  | inr u => cases u; simpa [pipeFinishEmb, pipeFinishMap, corePipeStacks, finishStacks] using ho
  | inl u =>
    cases u <;> simp [pipeFinishEmb, pipeFinishMap, corePipeStacks, finishStacks,
      emitHeaderStacks, ht, ha, hc]

private def pipeRoundCost (f : Formula) : Nat :=
  roundCoreCost f.arity (frames f.body) + 1 +
    ((bitsOf (frames (round f).body)).length + 3 * f.arity + (frames f.body).length + 10)

/-- The single-round pipe reads the full counted encoding and produces the
full counted encoding of the amplified formula on the output lane. -/
private theorem pipe_round (f : Formula) (v : Option Bool) :
    ∃ T, Run roundPipeMachine (pipeRoundCost f)
      (pipeCfg (.core coreEntry) v (corePipeStacks (coreLoadStacks (encodeFramed f))))
      (pipeCfg (.finish (.header .done)) (some false) T) ∧
      T (.inl scheduleTemp) = encodeFramed (round f) := by
  let a := f.arity
  let c := (frames f.body).length
  let bits := bitsOf (frames (round f).body)
  obtain ⟨u, S, hr, ho, ht, ha, hc⟩ := roundCore_run f v
  have hinit := pipe_finish_agree S a c bits ho ht ha hc
  obtain ⟨T, hrun, hdone, _⟩ := run_embed_exact (M := finishMachine) (M' := roundPipeMachine)
    pipeFinishEmb RoundPipeLabel.finish (fun _ => rfl) (finish_round a c bits u) hinit
  refine ⟨T, ?_, ?_⟩
  · have h := (pipe_core_lift hr).trans hrun
    simpa only [pipeRoundCost, encodeFramed, bitsOf_frames, a, c, bits, pipeCfg,
      Option.map_some] using h
  · have h := hdone (.inl .out)
    simpa [pipeFinishEmb, pipeFinishMap, finishStacks, emitHeaderStacks, encodeFramed,
      bitsOf_frames, round_arity_formula, round_frame_count, a, c, bits] using h

/-- Maximum stack growth during a single transition, computed from the finite
statement syntax before any inputs or saved state are considered. -/
private def stmtGrowth {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q => stmtGrowth q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtGrowth q
  | .branch _ l r => max (stmtGrowth l) (stmtGrowth r)
  | .goto _ | .halt => 0

private theorem stepAux_stack_length_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtGrowth q := by
  induction q generalizing v S with
  | push j f q ih =>
    simp only [TM2.stepAux, stmtGrowth]
    have hn := ih v (Function.update S j (f v :: S j))
    by_cases h : k = j
    · subst k
      simp only [Function.update_self, List.length_cons] at hn
      omega
    · rw [Function.update_of_ne h] at hn
      omega
  | peek j f q ih => exact ih (f v (S j).head?) S
  | pop j f q ih =>
    simp only [TM2.stepAux, stmtGrowth]
    have hn := ih (f v (S j).head?) (Function.update S j (S j).tail)
    by_cases h : k = j
    · subst k
      simp only [Function.update_self, List.length_tail] at hn
      omega
    · rwa [Function.update_of_ne h] at hn
  | load f q ih => exact ih (f v) S
  | branch f l r ihl ihr =>
    cases h : f v
    · simpa only [TM2.stepAux, h, Bool.cond_false, stmtGrowth] using
        (ihr v S).trans (Nat.add_le_add_left (le_max_right (stmtGrowth l) (stmtGrowth r)) _)
    · simpa only [TM2.stepAux, h, Bool.cond_true, stmtGrowth] using
        (ihl v S).trans (Nat.add_le_add_left (le_max_left (stmtGrowth l) (stmtGrowth r)) _)
  | goto f => simp [stmtGrowth]
  | halt => simp [stmtGrowth]

private theorem run_stack_length_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    {M : Λ → TM2.Stmt Γ Λ σ} (B : Nat) (hB : ∀ l, stmtGrowth (M l) ≤ B)
    {n : Nat} {a b : TM2.Cfg Γ Λ σ} (h : Run M n a b) (k : K) :
    (b.stk k).length ≤ (a.stk k).length + n * B := by
  induction n generalizing a with
  | zero =>
    have hab : a = b := Option.some.inj h
    subst b
    simp
  | succ n ih =>
    rcases a with ⟨_ | l, v, S⟩
    · have hn := h
      unfold Run at hn
      rw [Function.iterate_succ_apply] at hn
      change (flip bind (TM2.step M))^[n] none = some b at hn
      rw [iter_none] at hn
      cases hn
    · have hr := h
      unfold Run at hr
      rw [Function.iterate_succ_apply] at hr
      change Run M n (TM2.stepAux (M l) v S) b at hr
      have h₁ := ih hr
      have h₂ := stepAux_stack_length_le (M l) v S k
      have hb := hB l
      simp only [Nat.succ_mul]
      omega

private def drainStmt {K L : Type} (k : K) (again next : L) :
    TM2.Stmt (fun _ : K => Bool) L (Option Bool) :=
  .pop k (fun _ x => x) (.branch Option.isSome (.goto fun _ => again) (.goto fun _ => next))

/-- Draining an arbitrary bit stack takes exactly one step per discarded bit
and one to detect exhaustion. All other stacks are untouched. -/
private theorem drain_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L (Option Bool)} {k : K} {again next : L}
    (hm : M again = drainStmt k again next) (xs : List Bool) (v : Option Bool)
    (S : K → List Bool) (hx : S k = xs) :
    Run M (xs.length + 1) ⟨some again, v, S⟩
      ⟨some next, none, Function.update S k []⟩ := by
  induction xs generalizing v S with
  | nil =>
    apply Run.single
    simp only [hm, drainStmt, TM2.stepAux, hx, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false]
  | cons b xs ih =>
    let S' := Function.update S k xs
    have hs : TM2.step M ⟨some again, v, S⟩ = some ⟨some again, some b, S'⟩ := by
      simp only [TM2.step, hm, drainStmt, TM2.stepAux, hx, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, S']
    have h := Run.head hs (ih (some b) S' (Function.update_self _ _ _))
    simpa only [List.length_cons, S', Function.update_idem] using h

private abbrev CleanupLabel {K : Type} (ks : List K) := Fin ks.length ⊕ Unit

private def cleanupNext {K : Type} (ks : List K) (i : Fin ks.length) : CleanupLabel ks :=
  if h : i.val + 1 < ks.length then .inl ⟨i.val + 1, h⟩ else .inr ()

private def cleanupMachine {K : Type} (ks : List K) : CleanupLabel ks →
    TM2.Stmt (fun _ : K => Bool) (CleanupLabel ks) (Option Bool)
  | .inl i => drainStmt ks[i] (.inl i) (cleanupNext ks i)
  | .inr _ => .halt

private def cleanupCost {K : Type} (ks : List K) (S : K → List Bool) : Nat :=
  (ks.map (fun k => (S k).length + 1)).sum

private def cleared {K : Type} [DecidableEq K] (ks : List K) (S : K → List Bool)
    (k : K) : List Bool := if k ∈ ks then [] else S k

private theorem cleanupCost_update {K : Type} [DecidableEq K]
    {ks : List K} {k : K} (h : k ∉ ks) (S : K → List Bool) :
    cleanupCost ks (Function.update S k []) = cleanupCost ks S := by
  unfold cleanupCost
  congr 1
  apply List.map_congr_left
  intro x hx
  have hk : x ≠ k := by
    intro e
    subst x
    exact h hx
  rw [Function.update_of_ne hk]

private theorem cleared_cons {K : Type} [DecidableEq K] (k : K) (ks : List K)
    (S : K → List Bool) : cleared ks (Function.update S k []) = cleared (k :: ks) S := by
  funext x
  by_cases hx : x = k
  · subst x
    simp [cleared]
  · simp [cleared, hx, Function.update_of_ne]

private theorem cleanup_suffix_run {K : Type} [DecidableEq K] (ks : List K) (hn : ks.Nodup)
    (i : Fin ks.length) (v : Option Bool) (S : K → List Bool) :
    Run (cleanupMachine ks) (cleanupCost (ks.drop i.val) S)
      ⟨some (.inl i), v, S⟩ ⟨some (.inr ()), none, cleared (ks.drop i.val) S⟩ := by
  let k := ks[i]
  let tail := ks.drop (i.val + 1)
  let S' := Function.update S k []
  have hc : ks.drop i.val = k :: tail := List.drop_eq_getElem_cons i.isLt
  have hk : k ∉ tail := by
    have hdrop := hn.sublist (List.drop_sublist i.val ks)
    rw [hc] at hdrop
    exact (List.nodup_cons.mp hdrop).1
  have hd : Run (cleanupMachine ks) ((S k).length + 1) ⟨some (.inl i), v, S⟩
      ⟨some (cleanupNext ks i), none, S'⟩ :=
    drain_run (M := cleanupMachine ks) (again := .inl i) (next := cleanupNext ks i) rfl
      (S k) v S rfl
  by_cases hi : i.val + 1 < ks.length
  · let j : Fin ks.length := ⟨i.val + 1, hi⟩
    have hj : cleanupNext ks i = .inl j := by simp [cleanupNext, hi, j]
    rw [hj] at hd
    have hr := cleanup_suffix_run ks hn j none S'
    have hh : cleanupCost (ks.drop j.val) S' = cleanupCost tail S := cleanupCost_update hk S
    have he : cleared (ks.drop j.val) S' = cleared (ks.drop i.val) S := hc ▸ cleared_cons k tail S
    rw [hh, he] at hr
    have ht : (S k).length + 1 + cleanupCost tail S = cleanupCost (ks.drop i.val) S := by
      rw [hc]
      rfl
    exact (hd.trans hr).of_eq ht
  · have he : tail = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hi)
    have hj : cleanupNext ks i = .inr () := by simp [cleanupNext, hi]
    rw [hj] at hd
    rw [hc, he]
    have hempty : cleared [] S' = S' := by
      funext x
      simp [cleared]
    have hh : cleared [k] S = S' := (cleared_cons k [] S).symm.trans hempty
    rw [hh]
    simpa [cleanupCost] using hd
termination_by ks.length - i.val
decreasing_by omega

private def pipeResult : RoundPipeStack := .inl scheduleTemp

private def pipeClearSlots : List RoundPipeStack :=
  [.inl (scheduleInput none), .inl (scheduleInput (some none))] ++
  (List.finRange 7).map (fun j => .inl (scheduleInput (some (some j)))) ++
  [.inl (.inl (.inl (.inr .arity))), .inl (.inl (.inl (.inr .count))), .inl scheduleOut] ++
  (List.finRange 23).map (fun j => .inl (scheduleNumeric j)) ++
  [.inl scheduleSpare, .inr false, .inr true]

private theorem pipeClearSlots_len : pipeClearSlots.length = 38 := rfl

private theorem pipeClearSlots_nodup : pipeClearSlots.Nodup := by decide +kernel

private theorem mem_pipeClearSlots (k : RoundPipeStack) : k ∈ pipeClearSlots ↔ k ≠ pipeResult := by
  rcases k with k | b
  · rcases k with k | ⟨⟩
    · rcases k with k | j
      · rcases k with k | r
        · rcases k with ⟨⟩ | (_ | j)
          · simp [pipeClearSlots, pipeResult, scheduleInput, scheduleTemp]
          · simp [pipeClearSlots, pipeResult, scheduleInput, scheduleTemp]
          · simp [pipeClearSlots, pipeResult, scheduleInput, scheduleTemp]
        · cases r <;> simp [pipeClearSlots, pipeResult, scheduleNumeric, scheduleInput,
            scheduleTemp, scheduleOut, scheduleSpare]
      · simp [pipeClearSlots, pipeResult, scheduleNumeric, scheduleTemp]
    · simp [pipeClearSlots, pipeResult, scheduleSpare, scheduleTemp]
  · cases b <;> simp [pipeClearSlots, pipeResult]

private def pipeClearedStacks (bits : List Bool) (k : RoundPipeStack) : List Bool :=
  if k = pipeResult then bits else []

private theorem pipeCleanup_run (v : Option Bool) (S : RoundPipeStack → List Bool) :
    Run (cleanupMachine pipeClearSlots) (cleanupCost pipeClearSlots S)
      ⟨some (.inl ⟨0, by rw [pipeClearSlots_len]; decide⟩), v, S⟩
      ⟨some (.inr ()), none, pipeClearedStacks (S pipeResult)⟩ := by
  have h := cleanup_suffix_run pipeClearSlots pipeClearSlots_nodup
    (⟨0, by rw [pipeClearSlots_len]; decide⟩ : Fin pipeClearSlots.length) v S
  have hs : cleared pipeClearSlots S = pipeClearedStacks (S pipeResult) := by
    funext k
    by_cases h : k = pipeResult
    · subst k
      simp [cleared, mem_pipeClearSlots, pipeClearedStacks]
    · simp [cleared, mem_pipeClearSlots, pipeClearedStacks, h]
  simpa only [List.drop_zero, hs] using h

private theorem cleanupCost_le {K : Type} (ks : List K) (S : K → List Bool) (B : Nat)
    (hB : ∀ k, (S k).length ≤ B) : cleanupCost ks S ≤ ks.length * (B + 1) := by
  induction ks with
  | nil => simp [cleanupCost]
  | cons k ks ih =>
    have h := Nat.succ_le_succ (hB k)
    simp only [cleanupCost, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at *
    exact (Nat.add_le_add h ih).trans_eq (Nat.add_comm _ _)

private def pipeInput : RoundPipeStack := .inl (scheduleInput none)

private def pipeTransferMap : StageStack 1 → RoundPipeStack
  | none => pipeResult
  | some none => .inl scheduleOut
  | some (some _) => pipeInput

private theorem pipeTransferMap_injective : Function.Injective pipeTransferMap := by
  rintro (⟨⟩ | (_ | i)) (⟨⟩ | (_ | j)) h
  all_goals first
  | rfl
  | exact congrArg (fun k => some (some k)) (Subsingleton.elim i j)
  | cases h

private def pipeTransferEmb : SEmb (fun _ : StageStack 1 => Bool)
    (fun _ : RoundPipeStack => Bool) :=
  ⟨pipeTransferMap, pipeTransferMap_injective, fun _ => Equiv.refl Bool⟩

private def pipeTransferMachine : StageLabel →
    TM2.Stmt (fun _ : RoundPipeStack => Bool) StageLabel (Option Bool) :=
  fun l => mapS pipeTransferEmb id (stageMachine 1 l)

private theorem pipeLoad_single (bits : List Bool) (k : RoundPipeStack) :
    corePipeStacks (coreLoadStacks bits) k = if k = pipeInput then bits else [] := by
  rcases k with k | b
  · rcases k with k | ⟨⟩
    · rcases k with k | j
      · rcases k with (⟨⟩ | (_ | j)) | r
        · rfl
        · rfl
        · rfl
        · cases r <;> rfl
      · rfl
    · rfl
  · cases b <;> rfl

/-- Transfer the result back to the input stack without reversing its word.
Two passes drain the output and the reversal buffer. -/
private theorem pipeTransfer_run (bits : List Bool) (v : Option Bool) :
    Run pipeTransferMachine (2 * bits.length + 4)
      ⟨some (.first .copy), v, pipeClearedStacks bits⟩
      ⟨some .done, none, corePipeStacks (coreLoadStacks bits)⟩ := by
  let A := stageStacks (p := 1) bits [] (fun _ => [])
  let B := stageStacks (p := 1) [] [] (fun _ => bits)
  let S := pipeClearedStacks bits
  let T := corePipeStacks (coreLoadStacks bits)
  have ha : Agree pipeTransferEmb A S := by
    intro k
    rcases k with ⟨⟩ | (_ | j)
    · simp [A, S, pipeTransferEmb, pipeTransferMap, pipeClearedStacks, stageStacks]
    · rfl
    · rfl
  have hb : Agree pipeTransferEmb B T := by
    intro k
    rcases k with ⟨⟩ | (_ | j)
    · rfl
    · rfl
    · simp [B, T, pipeTransferEmb, pipeTransferMap, pipeLoad_single, stageStacks, fanoutStacks]
  have hf : MetaMathlibExt.TM2Embedding.Frame pipeTransferEmb S T := by
    intro k hk
    have hp : k ≠ pipeResult := fun e => hk none e.symm
    have hi : k ≠ pipeInput := fun e => hk (some (some 0)) e.symm
    simp [S, T, pipeLoad_single, pipeClearedStacks, hi, hp]
  have h : Run (stageMachine 1) (2 * bits.length + 4)
      ⟨some (.first .copy), v, A⟩ ⟨some .done, none, B⟩ := by
    simpa only [stageCfg, A, B, List.append_nil] using stage_run (p := 1) bits v (fun _ => [])
  have hm := run_embed_exact_of_agree_frame (M' := pipeTransferMachine) pipeTransferEmb id
    (fun _ => rfl) h ha hb hf
  simpa only [Option.map_some, id_eq, S, T] using hm

private inductive RoundUnitLabel where
  | core : RoundPipeLabel → RoundUnitLabel
  | clean : CleanupLabel pipeClearSlots → RoundUnitLabel
  | transfer : StageLabel → RoundUnitLabel
  deriving DecidableEq, Inhabited

private def pipeIdentityEmb :
    SEmb (fun _ : RoundPipeStack => Bool) (fun _ : RoundPipeStack => Bool) :=
  ⟨id, fun _ _ h => h, fun _ => Equiv.refl Bool⟩

private abbrev cleanupEntry : CleanupLabel pipeClearSlots := .inl ⟨0, by decide +kernel⟩

private def roundUnitMachine : RoundUnitLabel →
    TM2.Stmt (fun _ : RoundPipeStack => Bool) RoundUnitLabel (Option Bool)
  | .core (.finish (.header .done)) => .goto fun _ => .clean cleanupEntry
  | .core l => mapS pipeIdentityEmb RoundUnitLabel.core (roundPipeMachine l)
  | .clean (.inr _) => .goto fun _ => .transfer (.first .copy)
  | .clean l => mapS pipeIdentityEmb RoundUnitLabel.clean (cleanupMachine pipeClearSlots l)
  | .transfer l => mapS pipeIdentityEmb RoundUnitLabel.transfer (pipeTransferMachine l)

private def unitCfg (l : RoundUnitLabel) (v : Option Bool) (S : RoundPipeStack → List Bool) :
    TM2.Cfg (fun _ : RoundPipeStack => Bool) RoundUnitLabel (Option Bool) := ⟨some l, v, S⟩

private abbrev unitEntry := RoundUnitLabel.core (.core coreEntry)
private abbrev unitExit := RoundUnitLabel.transfer .done

private theorem pipeIdentity_agree (S : RoundPipeStack → List Bool) :
    Agree pipeIdentityEmb S S := by
  intro k
  simp [pipeIdentityEmb]

private theorem unit_lift {L : Type}
    {M : L → TM2.Stmt (fun _ : RoundPipeStack => Bool) L (Option Bool)} (tag : L → RoundUnitLabel)
    (hM : Embeds pipeIdentityEmb tag M roundUnitMachine) {n : Nat} {i j : L} {v w : Option Bool}
    {A B : RoundPipeStack → List Bool} (h : Run M n ⟨some i, v, A⟩ ⟨some j, w, B⟩) :
    Run roundUnitMachine n (unitCfg (tag i) v A) (unitCfg (tag j) w B) := by
  obtain ⟨T, hr, ha, _⟩ := run_embed tag hM n (some i) v A j w B A h (pipeIdentity_agree A)
  have hT : T = B := by
    funext k
    simpa [pipeIdentityEmb] using ha k
  simpa [unitCfg, hT] using hr

private theorem roundUnit_core_embeds :
    Embeds pipeIdentityEmb RoundUnitLabel.core roundPipeMachine roundUnitMachine := by
  intro l
  cases l with
  | core l => exact Or.inl rfl
  | finish l =>
    cases l with
    | reverse l => exact Or.inl rfl
    | header l => cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem roundUnit_cleanup_embeds :
    Embeds pipeIdentityEmb RoundUnitLabel.clean (cleanupMachine pipeClearSlots)
      roundUnitMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- One complete round including workspace normalization. Its only live register
again contains the forward counted input, so the next round can start unchanged. -/
private theorem roundUnit_run (f : Formula) (v : Option Bool) :
    ∃ S, Run roundPipeMachine (pipeRoundCost f)
      (pipeCfg (.core coreEntry) v (corePipeStacks (coreLoadStacks (encodeFramed f))))
      (pipeCfg (.finish (.header .done)) (some false) S) ∧
      Run roundUnitMachine (pipeRoundCost f + 1 + cleanupCost pipeClearSlots S + 1 +
        (2 * (encodeFramed (round f)).length + 4))
      (unitCfg unitEntry v (corePipeStacks (coreLoadStacks (encodeFramed f))))
      (unitCfg unitExit none (corePipeStacks (coreLoadStacks (encodeFramed (round f))))) := by
  obtain ⟨S, hp, ho⟩ := pipe_round f v
  let bits := encodeFramed (round f)
  have hc := unit_lift RoundUnitLabel.core roundUnit_core_embeds hp
  have h₁ : Run roundUnitMachine 1 (unitCfg (.core (.finish (.header .done))) (some false) S)
      (unitCfg (.clean cleanupEntry) (some false) S) := Run.single rfl
  have hw := unit_lift RoundUnitLabel.clean roundUnit_cleanup_embeds
    (pipeCleanup_run (some false) S)
  have hout : S pipeResult = bits := ho
  rw [hout] at hw
  have h₂ : Run roundUnitMachine 1 (unitCfg (.clean (.inr ())) none (pipeClearedStacks bits))
      (unitCfg (.transfer (.first .copy)) none (pipeClearedStacks bits)) := Run.single rfl
  have ht := unit_lift RoundUnitLabel.transfer (fun _ => Or.inl rfl) (pipeTransfer_run bits none)
  exact ⟨S, hp, (((hc.trans h₁).trans hw).trans h₂).trans ht⟩

private instance : Fintype HeaderLabel := derive_fintype% _
private instance : Fintype ShiftLabel := derive_fintype% _
private instance : Fintype FrameCopyLabel := derive_fintype% _
private instance : Fintype FrameLoopLabel := derive_fintype% _
private instance : Fintype GuardLabel := derive_fintype% _
private instance : Fintype LayoutLabel := derive_fintype% _
private instance : Fintype FanoutLabel := derive_fintype% _
private instance : Fintype EmitHeaderLabel := derive_fintype% _
private instance : Fintype StageLabel := derive_fintype% _
private instance : Fintype LoadLabel := derive_fintype% _
private instance : Fintype CursorLabel := derive_fintype% _
private instance : Fintype RoundPrepLabel := derive_fintype% _
private instance : Fintype VarEmitLabel := derive_fintype% _
private instance : Fintype CloneIndexLabel := derive_fintype% _
private instance : Fintype ScheduleLabel := derive_fintype% _
private instance : Fintype RoundCoreLabel := derive_fintype% _
private instance : Fintype FinishLabel := derive_fintype% _
private instance : Fintype RoundPipeLabel := derive_fintype% _
private instance : Fintype RoundUnitLabel := derive_fintype% _

private def pipeGrowthCap : Nat := Finset.univ.sup (stmtGrowth ∘ roundPipeMachine)

private theorem pipeGrowthCap_ge (l : RoundPipeLabel) :
    stmtGrowth (roundPipeMachine l) ≤ pipeGrowthCap :=
  Finset.le_sup (f := stmtGrowth ∘ roundPipeMachine) (Finset.mem_univ l)

private def roundUnitBound (f : Formula) : Nat :=
  pipeRoundCost f + 38 * ((encodeFramed f).length + pipeRoundCost f * pipeGrowthCap + 1) +
    2 * (encodeFramed (round f)).length + 6

/-- The exact round runs within the counted core cost plus the maximum possible
cleanup cost and the actual cost of moving the encoded output to the input. -/
private theorem roundUnit_bounded_run (f : Formula) (v : Option Bool) :
    RunLe roundUnitMachine (roundUnitBound f)
      (unitCfg unitEntry v (corePipeStacks (coreLoadStacks (encodeFramed f))))
      (unitCfg unitExit none (corePipeStacks (coreLoadStacks (encodeFramed (round f))))) := by
  obtain ⟨S, hcore, hround⟩ := roundUnit_run f v
  have hslot (k : RoundPipeStack) : (S k).length ≤
      (encodeFramed f).length + pipeRoundCost f * pipeGrowthCap := by
    have h := run_stack_length_le pipeGrowthCap pipeGrowthCap_ge hcore k
    have hi : (corePipeStacks (coreLoadStacks (encodeFramed f)) k).length ≤
        (encodeFramed f).length := by
      rw [pipeLoad_single]
      split <;> simp
    exact h.trans (Nat.add_le_add_right hi _)
  have hclean := cleanupCost_le pipeClearSlots S _ hslot
  rw [pipeClearSlots_len] at hclean
  refine ⟨_, ?_, hround⟩
  unfold roundUnitBound
  omega

private theorem frames_length_bounds {n : Nat} (g : BooleanFormula n) :
    g.size + 1 ≤ (frames g).length ∧ (frames g).length ≤ 2 * g.size + 1 := by
  induction g with
  | input i => simp [frames, BooleanFormula.size]
  | const b => simp [frames, BooleanFormula.size]
  | not g ih =>
    simp only [frames, BooleanFormula.size, List.length_cons]
    omega
  | and g h ig ih =>
    simp only [frames, BooleanFormula.size, List.length_cons, List.length_append]
    omega
  | or g h ig ih =>
    simp only [frames, BooleanFormula.size, List.length_cons, List.length_append]
    omega

private theorem runtime_weight_round (f : Formula) : weight (round f) ≤ 64 * weight f := by
  have hx := (frames_length_bounds f.body).2
  have hnew := (frames_length_bounds (round f).body).1
  rw [round_frame_count] at hnew
  have ha := round_arity_formula f
  unfold weight
  omega

private theorem bits_le_framed (f : Formula) :
    (bitsOf (frames f.body)).length ≤ (encodeFramed f).length := by
  simp only [encodeFramed, List.length_append]
  omega

private theorem pipeRoundCost_polynomial (f : Formula) :
    pipeRoundCost f ≤ 70000 * (weight f + 4) ^ 4 := by
  let w := weight f + 4
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hw₂ : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w hw
  have hw₂₄ : w ^ 2 ≤ w ^ 4 := Nat.pow_le_pow_right hw (by decide)
  have ha : f.arity ≤ w ^ 2 := by
    have h := Nat.pow_le_pow_right hw (show 1 ≤ (2 : Nat) by decide)
    simp only [pow_one] at h
    exact (by unfold w weight; omega : f.arity ≤ w).trans h
  have hc := (frames_length_bounds f.body).2
  have hc' : (frames f.body).length ≤ 2 * w ^ 2 := by
    have hs : f.body.size + 1 ≤ w := by dsimp [w, weight]; omega
    have h : w ^ 1 ≤ w ^ 2 := Nat.pow_le_pow_right hw (by decide)
    rw [pow_one] at h
    omega
  have hb : f.arity + (bitsOf (frames f.body)).length + 1 ≤ 5 * w ^ 2 := by
    have h := length_encodeFramed_le_polynomial f
    change (encodeFramed f).length ≤ 4 * w ^ 2 + 1 at h
    have he : f.arity + (bitsOf (frames f.body)).length + 1 ≤ (encodeFramed f).length := by
      simp only [encodeFramed, List.length_append, header, List.length_replicate,
        List.length_singleton]
      omega
    omega
  have hcore := (roundCore_cost_le f.arity (frames f.body)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
  have hcore' : roundCoreCost f.arity (frames f.body) ≤ 51800 * w ^ 4 := by
    convert hcore using 1; ring
  have hwr : weight (round f) + 4 ≤ 64 * w := by
    have h := runtime_weight_round f
    dsimp [w]
    omega
  have hr := (length_encodeFramed_le_polynomial (round f)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hwr 2)) 1)
  have hr' : (encodeFramed (round f)).length ≤ 16384 * w ^ 2 + 1 := by
    convert hr using 1; ring
  have hbo := (bits_le_framed (round f)).trans hr'
  unfold pipeRoundCost
  change _ ≤ 70000 * w ^ 4
  omega

private def unitPolynomialFactor : Nat := 2700000 * (pipeGrowthCap + 1)

/-- The normalized round, including cleanup, is bounded by a fixed quartic in
formula weight. The constant depends only on the finite instruction table. -/
private theorem roundUnitBound_polynomial (f : Formula) :
    roundUnitBound f ≤ unitPolynomialFactor * (weight f + 4) ^ 4 := by
  let w := weight f + 4
  let C := pipeGrowthCap
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hw₂ : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w hw
  have hw₂₄ : w ^ 2 ≤ w ^ 4 := Nat.pow_le_pow_right hw (by decide)
  have hw₄ := hw₂.trans hw₂₄
  have hp := pipeRoundCost_polynomial f
  have hpc := Nat.mul_le_mul_right C hp
  change _ ≤ 70000 * w ^ 4 * C at hpc
  have hf := length_encodeFramed_le_polynomial f
  change _ ≤ 4 * w ^ 2 + 1 at hf
  have hwr : weight (round f) + 4 ≤ 64 * w := by
    have h := runtime_weight_round f
    dsimp [w]
    omega
  have hr := (length_encodeFramed_le_polynomial (round f)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hwr 2)) 1)
  have hr' : (encodeFramed (round f)).length ≤ 16384 * w ^ 2 + 1 := by
    convert hr using 1; ring
  let X := w ^ 4 * C
  have hout : 2700000 * (C + 1) * w ^ 4 = 2700000 * X + 2700000 * w ^ 4 := by
    dsimp [X]
    ring
  unfold roundUnitBound unitPolynomialFactor
  change pipeRoundCost f + 38 * ((encodeFramed f).length + pipeRoundCost f * C + 1) +
    2 * (encodeFramed (round f)).length + 6 ≤ 2700000 * (C + 1) * w ^ 4
  rw [hout]
  change _ ≤ 70000 * w ^ 4 at hp
  have hm : 70000 * w ^ 4 * C = 70000 * X := by
    dsimp [X]
    ring
  rw [hm] at hpc
  simp only [Nat.mul_add]
  omega

private abbrev IterStack := Option RoundPipeStack

private inductive IterLabel where
  | check
  | roundStep : RoundUnitLabel → IterLabel
  | done
  deriving DecidableEq, Inhabited

private instance : Fintype IterLabel := derive_fintype% _

private def iterEmb : SEmb (fun _ : RoundPipeStack => Bool) (fun _ : IterStack => Bool) :=
  ⟨some, fun _ _ => Option.some.inj, fun _ => Equiv.refl Bool⟩

private def iterMachine : IterLabel → TM2.Stmt (fun _ : IterStack => Bool) IterLabel (Option Bool)
  | .check => decr none .done (.roundStep unitEntry)
  | .roundStep (.transfer .done) => .goto fun _ => .check
  | .roundStep l => mapS iterEmb IterLabel.roundStep (roundUnitMachine l)
  | .done => .halt

private def iterStacks (bits : List Bool) (r : Nat) : IterStack → List Bool
  | none => cnt true r
  | some k => corePipeStacks (coreLoadStacks bits) k

private def iterCfg (l : IterLabel) (v : Option Bool) (bits : List Bool) (r : Nat) :
    TM2.Cfg (fun _ : IterStack => Bool) IterLabel (Option Bool) := ⟨some l, v, iterStacks bits r⟩

private theorem iter_step_embeds :
    Embeds iterEmb IterLabel.roundStep roundUnitMachine iterMachine := by
  intro l
  cases l with
  | core l => exact Or.inl rfl
  | clean l => exact Or.inl rfl
  | transfer l => cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem iterLift (f : Formula) (v : Option Bool) (r : Nat) :
    RunLe iterMachine (roundUnitBound f)
      (iterCfg (.roundStep unitEntry) v (encodeFramed f) r)
      (iterCfg (.roundStep unitExit) none (encodeFramed (round f)) r) := by
  let A := corePipeStacks (coreLoadStacks (encodeFramed f))
  let B := corePipeStacks (coreLoadStacks (encodeFramed (round f)))
  let H := iterStacks (encodeFramed f) r
  have ha : Agree iterEmb A H := by intro k; simp [A, H, iterEmb, iterStacks]
  obtain ⟨t, hle, hrun⟩ := roundUnit_bounded_run f v
  obtain ⟨U, hu, he, hf⟩ := run_embed IterLabel.roundStep iter_step_embeds t (some unitEntry) v
    A unitExit none B H hrun ha
  have eq : U = iterStacks (encodeFramed (round f)) r := by
    funext k
    cases k with
    | none => exact hf none (fun k => Option.some_ne_none k)
    | some k => simpa [B, iterStacks, iterEmb] using he k
  exact ⟨t, hle, by simpa only [iterCfg, Option.map_some, H, eq] using hu⟩

private def iterationBound : Nat → Formula → Nat
  | 0, _ => 1
  | r + 1, f => (1 + roundUnitBound f + 1) + iterationBound r (round f)

private theorem iterate_restart (r : Nat) (f : Formula) :
    iterate r (round f) = iterate (r + 1) f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change round (iterate r (round f)) = round (iterate (r + 1) f)
    rw [ih]

/-- A unary round counter drives a fixed finite-control loop. The counter is
separate from the round workspace and is empty once the loop finishes. -/
private theorem iteration_run (r : Nat) (f : Formula) (v : Option Bool) :
    RunLe iterMachine (iterationBound r f)
      (iterCfg .check v (encodeFramed f) r) (iterCfg .done (some false)
        (encodeFramed (iterate r f)) 0) := by
  induction r generalizing f v with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    exact decr_run_zero (M := iterMachine) (self := .check) (k := none) rfl v rfl
  | succ r ih =>
    let bits := encodeFramed f
    have hd : Run iterMachine 1 (iterCfg .check v bits (r + 1))
        (iterCfg (.roundStep unitEntry) (some true) bits r) := by
      have hh := decr_run_cnt (M := iterMachine) (self := .check) (k := none) (u := true)
        rfl v (S := iterStacks bits (r + 1)) rfl
      have hs : Function.update (iterStacks bits (r + 1)) none (cnt true r) =
          iterStacks bits r := by
        funext k
        cases k <;> rfl
      rw [hs] at hh
      exact hh
    have hrun := iterLift f (some true) r
    have hr : Run iterMachine 1 (iterCfg (.roundStep unitExit) none (encodeFramed (round f)) r)
        (iterCfg .check none (encodeFramed (round f)) r) := Run.single rfl
    have htail := ih (round f) none
    rw [iterate_restart] at htail
    have hd' : RunLe iterMachine 1 _ _ := ⟨1, le_rfl, hd⟩
    have hr' : RunLe iterMachine 1 _ _ := ⟨1, le_rfl, hr⟩
    exact ((hd'.trans hrun).trans hr').trans htail

private theorem iterationBound_le (r : Nat) (f : Formula) :
    iterationBound r f ≤ (r + 1) * (unitPolynomialFactor + 3) *
      (64 ^ r * (weight f + 4)) ^ 4 := by
  induction r generalizing f with
  | zero =>
    have hw : 1 ≤ weight f + 4 := by omega
    have hp := Nat.one_le_pow 4 (weight f + 4) hw
    simp only [iterationBound, zero_add, pow_zero, one_mul]
    calc
      1 ≤ (unitPolynomialFactor + 3) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  | succ r ih =>
    let w := weight f + 4
    let w' := weight (round f) + 4
    let u := 64 ^ (r + 1) * w
    let c := unitPolynomialFactor
    have hw : 1 ≤ w := by dsimp [w]; omega
    have hp : 1 ≤ 64 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    have huw : w ≤ u := by
      calc
        w = 1 * w := (one_mul w).symm
        _ ≤ u := Nat.mul_le_mul_right w hp
    have hu : 1 ≤ u ^ 4 := Nat.one_le_pow _ _ (hw.trans huw)
    have h' : w' ≤ 64 * w := by
      have h := runtime_weight_round f
      dsimp [w', w]
      omega
    have hscale : 64 ^ r * w' ≤ u := by
      calc
        _ ≤ 64 ^ r * (64 * w) := Nat.mul_le_mul_left _ h'
        _ = u := by simp only [u, pow_succ, mul_assoc]
    have ht := (ih (round f)).trans
      (Nat.mul_le_mul_left ((r + 1) * (c + 3)) (Nat.pow_le_pow_left hscale 4))
    have hround := (roundUnitBound_polynomial f).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left huw 4))
    change iterationBound r (round f) ≤ (r + 1) * (c + 3) * u ^ 4 at ht
    change roundUnitBound f ≤ c * u ^ 4 at hround
    have hs : 1 + roundUnitBound f + 1 ≤ (c + 3) * u ^ 4 := by
      rw [Nat.add_mul]
      omega
    calc
      iterationBound (r + 1) f ≤ (c + 3) * u ^ 4 + (r + 1) * (c + 3) * u ^ 4 :=
        Nat.add_le_add hs ht
      _ = (r + 1 + 1) * (c + 3) * u ^ 4 := by ring

private theorem roundCount_succ (m : Nat) (hm : 0 < m) :
    Nat.clog 2 (m + 1) = Nat.clog 2 (m / 2 + 1) + 1 := by
  have h := Nat.clog_of_one_lt (b := 2) (n := m + 1) (by decide) (by omega)
  have e : (m + 1 + 2 - 1) / 2 = m / 2 + 1 := by omega
  simpa only [e] using h

private theorem roundCount_le (m : Nat) : Nat.clog 2 (m + 1) ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m; decide
    · have hd : m / 2 < m := by omega
      rw [roundCount_succ m (by omega)]
      exact (Nat.add_le_add_right (ih _ hd) 1).trans (by omega)

private theorem amplification_scale_le (m : Nat) :
    64 ^ Nat.clog 2 (m + 1) ≤ (2 * (m + 1)) ^ 6 := by
  have hp : 2 ^ Nat.clog 2 (m + 1) ≤ 2 * (m + 1) := by
    by_cases hm : m = 0
    · subst m; decide
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < m + 1 by omega)
    have h := Nat.pow_pred_clog_lt_self 2 (show 1 < m + 1 by omega)
    calc
      2 ^ Nat.clog 2 (m + 1) = 2 ^ (Nat.clog 2 (m + 1)).pred * 2 := by
        nth_rw 1 [← Nat.succ_pred_eq_of_pos hpos]
        rw [pow_succ]
      _ ≤ 2 * (m + 1) := by omega
  calc
    64 ^ Nat.clog 2 (m + 1) = (2 ^ Nat.clog 2 (m + 1)) ^ 6 := by
      change (2 ^ 6 : Nat) ^ Nat.clog 2 (m + 1) = _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 6]
    _ ≤ _ := Nat.pow_le_pow_left hp 6

/-- All the amplification rounds are bounded by a fixed polynomial in the total
number of bits of the unary parameter prefix and the counted formula stream. -/
private theorem amplification_iterations_le (f : Formula) (m L : Nat)
    (hm : m + 1 ≤ L) (hf : (encodeFramed f).length ≤ L) :
    iterationBound (Nat.clog 2 (m + 1)) f ≤
      (L + 1) * (unitPolynomialFactor + 3) * (((2 * (L + 1)) ^ 6) * (L + 4)) ^ 4 := by
  have hweight : weight f + 4 ≤ L + 4 :=
    Nat.add_le_add_right ((weight_le_length_encodeFramed f).trans hf) 4
  have hscale := (amplification_scale_le m).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (show m + 1 ≤ L + 1 by omega)) 6)
  apply (iterationBound_le _ _).trans
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul hscale hweight) 4)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((roundCount_le m).trans (by omega)) 1)

private inductive HalveStack where
  | work : Bool → HalveStack
  | out
  deriving DecidableEq, Inhabited

private inductive HalveLabel where
  | beginRound : Bool → HalveLabel
  | scanPairs : Bool → HalveLabel
  | done
  deriving DecidableEq, Inhabited

private def halveMachine : HalveLabel → TM2.Stmt (fun _ : HalveStack => Bool) HalveLabel
    (Option Bool)
  | .beginRound side => .peek (.work side) (fun _ x => x) (.branch Option.isSome
      (.push .out (fun _ => true) (.goto fun _ => .scanPairs side)) (.goto fun _ => .done))
  | .scanPairs side => .pop (.work side) (fun _ x => x) (.branch Option.isSome
      (.pop (.work side) (fun _ x => x) (.branch Option.isSome
        (.push (.work (!side)) (fun _ => true) (.goto fun _ => .scanPairs side))
        (.goto fun _ => .beginRound (!side))))
      (.goto fun _ => .beginRound (!side)))
  | .done => .halt

private def halveStacks (side : Bool) (n a r : Nat) : HalveStack → List Bool
  | .work b => cnt true (if b = side then n else a)
  | .out => cnt true r

private def halveCfg (l : HalveLabel) (v : Option Bool) (side : Bool) (n a r : Nat) :
    TM2.Cfg (fun _ : HalveStack => Bool) HalveLabel (Option Bool) :=
  ⟨some l, v, halveStacks side n a r⟩

private theorem cfg_eq {K L : Type} {c d : TM2.Cfg (fun _ : K => Bool) L (Option Bool)}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : ∀ k, c.stk k = d.stk k) : c = d := by
  cases c
  cases d
  cases hl
  cases hv
  congr 1
  exact funext hs

private theorem halve_pair (side : Bool) (n a r : Nat) (v : Option Bool) :
    Run halveMachine 1 (halveCfg (.scanPairs side) v side (n + 2) a r)
      (halveCfg (.scanPairs side) (some true) side n (a + 1) r) := by
  cases side <;> apply Run.single <;> refine cfg_eq rfl rfl ?_ <;>
    rintro (b | _) <;> first | cases b <;> rfl | rfl

private theorem halve_empty (side : Bool) (a r : Nat) (v : Option Bool) :
    Run halveMachine 1 (halveCfg (.scanPairs side) v side 0 a r)
      (halveCfg (.beginRound (!side)) none (!side) a 0 r) := by
  cases side <;> apply Run.single <;> refine cfg_eq rfl rfl ?_ <;>
    rintro (b | _) <;> first | cases b <;> rfl | rfl

private theorem halve_last (side : Bool) (a r : Nat) (v : Option Bool) :
    Run halveMachine 1 (halveCfg (.scanPairs side) v side 1 a r)
      (halveCfg (.beginRound (!side)) none (!side) a 0 r) := by
  cases side <;> apply Run.single <;> refine cfg_eq rfl rfl ?_ <;>
    rintro (b | _) <;> first | cases b <;> rfl | rfl

private theorem halve_scan (side : Bool) (n a r : Nat) (v : Option Bool) :
    Run halveMachine (n / 2 + 1) (halveCfg (.scanPairs side) v side n a r)
      (halveCfg (.beginRound (!side)) none (!side) (a + n / 2) 0 r) := by
  induction n using Nat.strong_induction_on generalizing a v with
  | ind n ih =>
    match n with
    | 0 => exact halve_empty side a r v
    | 1 => exact halve_last side a r v
    | n + 2 =>
      have h := (halve_pair side n a r v).trans (ih n (by omega) (a + 1) (some true))
      have e : a + 1 + n / 2 = a + (n + 2) / 2 := by omega
      rw [e] at h
      exact h.of_eq (by omega)

private theorem halve_enter (side : Bool) (n a r : Nat) (v : Option Bool) :
    Run halveMachine 1 (halveCfg (.beginRound side) v side (n + 1) a r)
      (halveCfg (.scanPairs side) (some true) side (n + 1) a (r + 1)) := by
  cases side <;> apply Run.single <;> refine cfg_eq rfl rfl ?_ <;>
    rintro (b | _) <;> first | cases b <;> rfl | rfl

private theorem halve_done (side : Bool) (r : Nat) (v : Option Bool) :
    Run halveMachine 1 (halveCfg (.beginRound side) v side 0 0 r)
      (halveCfg .done none false 0 0 r) := by
  cases side <;> apply Run.single <;> refine cfg_eq rfl rfl ?_ <;>
    rintro (b | _) <;> first | cases b <;> rfl | rfl

/-- Each nonempty unary counter is consumed in pairs into the other stack, adding
one to the output count. Once both temporary stacks are empty the output is the
number of actual halvings plus the incoming accumulator. -/
private theorem halve_loop (side : Bool) (m r : Nat) (v : Option Bool) :
    RunLe halveMachine ((m + 1) * (m + 2)) (halveCfg (.beginRound side) v side m 0 r)
      (halveCfg .done none false 0 0 (r + Nat.clog 2 (m + 1))) := by
  induction m using Nat.strong_induction_on generalizing side r v with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨1, by decide, ?_⟩
      simpa only [Nat.zero_add, Nat.clog_one_right, Nat.add_zero] using halve_done side r v
    | succ n =>
      let m := n + 1
      let h := m / 2
      have hlt : h < m := by dsimp [h, m]; omega
      have ha := halve_enter side n 0 r v
      have hb := halve_scan side m 0 (r + 1) (some true)
      have hab := ha.trans hb
      obtain ⟨t, ht, hc⟩ := ih h hlt (!side) (r + 1) none
      have he : r + 1 + Nat.clog 2 (h + 1) = r + Nat.clog 2 (m + 1) := by
        rw [roundCount_succ m (by dsimp [m]; omega)]
        change r + 1 + Nat.clog 2 (h + 1) = r + (Nat.clog 2 (h + 1) + 1)
        omega
      rw [he] at hc
      have hrun := (by simpa only [Nat.zero_add] using hab :
        Run halveMachine (1 + (h + 1)) (halveCfg (.beginRound side) v side m 0 r)
          (halveCfg (.beginRound (!side)) none (!side) h 0 (r + 1))).trans hc
      refine ⟨1 + (h + 1) + t, ?_, hrun⟩
      change 1 + (h + 1) + t ≤ (m + 1) * (m + 2)
      have hsmall : (h + 1) * (h + 2) ≤ m * (m + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hident : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      omega

/-- Encode the amplification input by the delimited unary value of its modulus
parameter, then the counted preorder formula word. The round count itself is
not supplied as part of the encoding. -/
def encodeAmplificationInput (fm : Formula × Nat) : List Bool :=
  header fm.2 ++ encodeFramed fm.1

/-- Parse a unary modulus parameter and a complete counted formula word. -/
def decodeAmplificationInput (bits : List Bool) : Option (Formula × Nat) := do
  let (m, body) ← takeHeader bits
  let f ← decodeFramed body
  pure (f, m)

/-- The unary parameter prefix and counted formula payload recover the exact input. -/
@[simp] theorem decodeAmplificationInput_encodeAmplificationInput (fm : Formula × Nat) :
    decodeAmplificationInput (encodeAmplificationInput fm) = some fm := by
  obtain ⟨f, m⟩ := fm
  simp [decodeAmplificationInput, encodeAmplificationInput, takeHeader_header]

/-- Encode a formula and natural parameter by the parameter's delimited unary header
followed by the formula's counted preorder encoding. -/
@[instance_reducible] def amplificationInputEncoding :
    MetaMathlibExt.BitstringEncoding (Formula × Nat) where
  encode := encodeAmplificationInput
  decode := decodeAmplificationInput
  decode_encode := decodeAmplificationInput_encodeAmplificationInput

private abbrev AmplifyStack := Bool ⊕ IterStack

private inductive AmplifyLabel where
  | read : HeaderLabel → AmplifyLabel
  | halve : HalveLabel → AmplifyLabel
  | iterateRounds : IterLabel → AmplifyLabel
  deriving DecidableEq, Inhabited

private instance : Fintype HalveLabel := derive_fintype% _
private instance : Fintype AmplifyLabel := derive_fintype% _

private abbrev ampInput : AmplifyStack := .inr (some pipeInput)

private def ampHeaderMap : HeaderStack → AmplifyStack
  | .input => ampInput
  | .count => .inl false

private def ampHalveMap : HalveStack → AmplifyStack
  | .work b => .inl b
  | .out => .inr none

private theorem ampHeaderMap_injective : Function.Injective ampHeaderMap := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private theorem ampHalveMap_injective : Function.Injective ampHalveMap := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private def ampHeaderEmb : SEmb (fun _ : HeaderStack => Bool) (fun _ : AmplifyStack => Bool) :=
  ⟨ampHeaderMap, ampHeaderMap_injective, fun _ => Equiv.refl Bool⟩

private def ampHalveEmb : SEmb (fun _ : HalveStack => Bool) (fun _ : AmplifyStack => Bool) :=
  ⟨ampHalveMap, ampHalveMap_injective, fun _ => Equiv.refl Bool⟩

private def ampIterEmb : SEmb (fun _ : IterStack => Bool) (fun _ : AmplifyStack => Bool) :=
  ⟨Sum.inr, Sum.inr_injective, fun _ => Equiv.refl Bool⟩

private def amplifyMachine : AmplifyLabel →
    TM2.Stmt (fun _ : AmplifyStack => Bool) AmplifyLabel (Option Bool)
  | .read .done => .goto fun _ => .halve (.beginRound false)
  | .read l => mapS ampHeaderEmb AmplifyLabel.read (headerMachine l)
  | .halve .done => .goto fun _ => .iterateRounds .check
  | .halve l => mapS ampHalveEmb AmplifyLabel.halve (halveMachine l)
  | .iterateRounds .done => .load (fun _ => none) .halt
  | .iterateRounds l => mapS ampIterEmb AmplifyLabel.iterateRounds (iterMachine l)

private def ampStacks (bits : List Bool) (a b r : Nat) : AmplifyStack → List Bool
  | .inl false => cnt true a
  | .inl true => cnt true b
  | .inr k => iterStacks bits r k

private def ampCfg (l : AmplifyLabel) (v : Option Bool) (bits : List Bool) (a b r : Nat) :
    TM2.Cfg (fun _ : AmplifyStack => Bool) AmplifyLabel (Option Bool) :=
  ⟨some l, v, ampStacks bits a b r⟩

private theorem amp_header_embeds :
    Embeds ampHeaderEmb AmplifyLabel.read headerMachine amplifyMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem amp_halve_embeds :
    Embeds ampHalveEmb AmplifyLabel.halve halveMachine amplifyMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem amp_iter_embeds :
    Embeds ampIterEmb AmplifyLabel.iterateRounds iterMachine amplifyMachine := by
  intro l
  cases l
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem amp_read_run (m : Nat) (bits : List Bool) :
    Run amplifyMachine (m + 1) (ampCfg (.read .read) none (header m ++ bits) 0 0 0)
      (ampCfg (.read .done) (some false) bits m 0 0) := by
  let raw := header m ++ bits
  let A := headerStacks raw []
  let B := headerStacks bits (cnt true m)
  let S := ampStacks raw 0 0 0
  have hs : Agree ampHeaderEmb A S := by
    intro k
    cases k <;> simp [A, S, headerStacks, ampHeaderEmb, ampHeaderMap, ampInput, ampStacks,
      iterStacks, pipeLoad_single]
  have h := headerMachine_run m none bits []
  obtain ⟨T, ht, he, hf⟩ := run_embed AmplifyLabel.read amp_header_embeds (m + 1)
    (some .read) none A .done (some false) B S (by simpa [headerCfg, raw, A, B] using h) hs
  have e : T = ampStacks bits m 0 0 := by
    funext k
    rcases k with (a | _ | k)
    · cases a
      · simpa [ampHeaderEmb, ampHeaderMap, ampStacks, B, headerStacks] using he .count
      · exact hf _ (by intro j; cases j <;> decide)
    · exact hf _ (by intro j; cases j <;> decide)
    · by_cases hk : k = pipeInput
      · subst k
        simpa [ampHeaderEmb, ampHeaderMap, ampStacks, ampInput, iterStacks, B, headerStacks,
          pipeLoad_single] using he .input
      · have hne : ∀ j, ampHeaderEmb.e j ≠ .inr (some k) := by
          intro j h
          cases j
          · exact hk ((Option.some.inj (Sum.inr.inj h)).symm)
          · cases h
        simpa [ampStacks, S, iterStacks, pipeLoad_single, hk] using hf _ hne
  simpa only [ampCfg, S, raw, e, Option.map_some] using ht

private theorem amp_halve_run (m : Nat) (bits : List Bool) :
    RunLe amplifyMachine ((m + 1) * (m + 2))
      (ampCfg (.halve (.beginRound false)) (some false) bits m 0 0)
      (ampCfg (.halve .done) none bits 0 0 (Nat.clog 2 (m + 1))) := by
  let A := halveStacks false m 0 0
  let B := halveStacks false 0 0 (Nat.clog 2 (m + 1))
  let S := ampStacks bits m 0 0
  have hs : Agree ampHalveEmb A S := by
    rintro (b | _)
    · cases b <;> simp [A, S, ampHalveEmb, ampHalveMap, ampStacks, halveStacks]
    · rfl
  obtain ⟨n, hn, h⟩ := halve_loop false m 0 (some false)
  obtain ⟨T, ht, he, hf⟩ := run_embed AmplifyLabel.halve amp_halve_embeds n
    (some (.beginRound false)) (some false) A .done none B S
    (by simpa only [halveCfg, Nat.zero_add, A, B] using h) hs
  have e : T = ampStacks bits 0 0 (Nat.clog 2 (m + 1)) := by
    funext k
    rcases k with (b | _ | k)
    · cases b
      · simpa [B, ampHalveEmb, ampHalveMap, ampStacks, halveStacks] using he (.work false)
      · simpa [B, ampHalveEmb, ampHalveMap, ampStacks, halveStacks] using he (.work true)
    · simpa [B, ampHalveEmb, ampHalveMap, ampStacks, halveStacks, iterStacks] using he .out
    · exact hf _ (by intro j; cases j <;> simp [ampHalveEmb, ampHalveMap])
  exact ⟨n, hn, by simpa only [ampCfg, S, e, Option.map_some] using ht⟩

private theorem amp_iter_run (r : Nat) (f : Formula) :
    RunLe amplifyMachine (iterationBound r f)
      (ampCfg (.iterateRounds .check) none (encodeFramed f) 0 0 r)
      (ampCfg (.iterateRounds .done) (some false) (encodeFramed (iterate r f)) 0 0 0) := by
  let A := iterStacks (encodeFramed f) r
  let B := iterStacks (encodeFramed (iterate r f)) 0
  let S := ampStacks (encodeFramed f) 0 0 r
  have hs : Agree ampIterEmb A S := by intro k; simp [ampIterEmb, A, S, ampStacks]
  obtain ⟨n, hn, h⟩ := iteration_run r f none
  obtain ⟨T, ht, he, hf⟩ := run_embed AmplifyLabel.iterateRounds amp_iter_embeds n
    (some .check) none A .done (some false) B S h hs
  have e : T = ampStacks (encodeFramed (iterate r f)) 0 0 0 := by
    funext k
    rcases k with (b | k)
    · have hh := hf (.inl b) (by intro j; simp [ampIterEmb])
      cases b <;> exact hh
    · simpa [B, ampIterEmb, ampStacks] using he k
  exact ⟨n, hn, by simpa only [ampCfg, S, e, Option.map_some] using ht⟩

private def ampHaltCfg (bits : List Bool) :
    TM2.Cfg (fun _ : AmplifyStack => Bool) AmplifyLabel (Option Bool) :=
  ⟨none, none, ampStacks bits 0 0 0⟩

private theorem amp_run (f : Formula) (m : Nat) :
    RunLe amplifyMachine (m + 1 + 1 + (m + 1) * (m + 2) + 1 +
      iterationBound (Nat.clog 2 (m + 1)) f + 1)
      (ampCfg (.read .read) none (encodeAmplificationInput (f, m)) 0 0 0)
      (ampHaltCfg (encodeFramed (amplify f m))) := by
  let bits := encodeFramed f
  let s := Nat.clog 2 (m + 1)
  have hread : RunLe amplifyMachine (m + 1) _ _ := ⟨m + 1, le_rfl, amp_read_run m bits⟩
  have hgo₁ : Run amplifyMachine 1 (ampCfg (.read .done) (some false) bits m 0 0)
      (ampCfg (.halve (.beginRound false)) (some false) bits m 0 0) := Run.single rfl
  have hgo₁' : RunLe amplifyMachine 1 _ _ := ⟨1, le_rfl, hgo₁⟩
  have hgo₂ : Run amplifyMachine 1 (ampCfg (.halve .done) none bits 0 0 s)
      (ampCfg (.iterateRounds .check) none bits 0 0 s) := Run.single rfl
  have hgo₂' : RunLe amplifyMachine 1 _ _ := ⟨1, le_rfl, hgo₂⟩
  have hhalt : Run amplifyMachine 1
      (ampCfg (.iterateRounds .done) (some false) (encodeFramed (iterate s f)) 0 0 0)
      (ampHaltCfg (encodeFramed (iterate s f))) := Run.single rfl
  have hhalt' : RunLe amplifyMachine 1 _ _ := ⟨1, le_rfl, hhalt⟩
  exact (((((hread.trans hgo₁').trans (amp_halve_run m bits)).trans hgo₂').trans
    (amp_iter_run s f)).trans hhalt')

private instance : Fintype LoadRegister := derive_fintype% _

private abbrev amplificationTM : Turing.FinTM2 where
  K := AmplifyStack
  k₀ := ampInput
  k₁ := ampInput
  Γ := fun _ => Bool
  Λ := AmplifyLabel
  main := .read .read
  σ := Option Bool
  initialState := none
  m := amplifyMachine

private theorem ampStacks_single (bits : List Bool) (k : AmplifyStack) :
    ampStacks bits 0 0 0 k = if k = ampInput then bits else [] := by
  rcases k with b | (_ | k)
  · cases b <;> rfl
  · rfl
  · simp [ampStacks, iterStacks, pipeLoad_single, ampInput]

private theorem ampInit_eq (bits : List Bool) :
    Turing.initList amplificationTM bits = ampCfg (.read .read) none bits 0 0 0 := by
  have hs : (Turing.initList amplificationTM bits).stk = ampStacks bits 0 0 0 := by
    funext k
    rw [ampStacks_single]
    by_cases hk : k = ampInput
    · subst k; rfl
    · simp [Turing.initList, amplificationTM, hk]
  exact cfg_eq rfl rfl (fun k => congrFun hs k)

private theorem ampHalt_eq (bits : List Bool) :
    Turing.haltList amplificationTM bits = ampHaltCfg bits := by
  have hs : (Turing.haltList amplificationTM bits).stk = ampStacks bits 0 0 0 := by
    funext k
    rw [ampStacks_single]
    by_cases hk : k = ampInput
    · subst k; rfl
    · simp [Turing.haltList, amplificationTM, hk]
  exact cfg_eq rfl rfl (fun k => congrFun hs k)

private noncomputable def ampTime : Polynomial Nat :=
  let X := Polynomial.X
  X + (X + 1) * (X + 2) + (X + 1) * Polynomial.C (unitPolynomialFactor + 3) *
    ((2 * (X + 1)) ^ 6 * (X + 4)) ^ 4 + 3

private theorem amp_time_bound (f : Formula) (m : Nat) :
    m + 1 + 1 + (m + 1) * (m + 2) + 1 + iterationBound (Nat.clog 2 (m + 1)) f + 1 ≤
      ampTime.eval (encodeAmplificationInput (f, m)).length := by
  let L := (encodeAmplificationInput (f, m)).length
  have hL : L = m + 1 + (encodeFramed f).length := by
    simp only [L, encodeAmplificationInput, List.length_append, header, List.length_replicate,
      List.length_cons, List.length_nil]
  have h₁ : m + 1 ≤ L := by omega
  have h₂ : (encodeFramed f).length ≤ L := by omega
  have hi := amplification_iterations_le f m L h₁ h₂
  have hsmall : (m + 1) * (m + 2) ≤ (L + 1) * (L + 2) := Nat.mul_le_mul (by omega) (by omega)
  change _ ≤ ampTime.eval L
  simp only [ampTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

private noncomputable def amplificationWitness :
    Turing.TM2ComputableInPolyTime encodeAmplificationInput encodeFramed
      (fun fm : Formula × Nat => amplify fm.1 fm.2) where
  tm := amplificationTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := ampTime
  outputsFun := by
    rintro ⟨f, m⟩
    let run := (amp_run f m).mono (amp_time_bound f m)
    let steps := Classical.choose run
    have hs := Classical.choose_spec run
    let input := encodeAmplificationInput (f, m)
    let output := encodeFramed (amplify f m)
    change Turing.TM2OutputsInTime amplificationTM (List.map id input)
      (some (List.map id output)) (ampTime.eval input.length)
    rw [List.map_id, List.map_id]
    change StateTransition.EvalsToInTime amplificationTM.step
      (Turing.initList amplificationTM input) (some (Turing.haltList amplificationTM output)) _
    rw [ampInit_eq, ampHalt_eq]
    exact ⟨⟨steps, hs.2⟩, hs.1⟩

/-- Amplifying a Boolean formula runs in deterministic polynomial time in the
bit length of its counted preorder formula word and unary modulus parameter.
The finite machine parses the parameter and computes the exact round count. -/
theorem isPolyTime_amplify :
    @MetaMathlibExt.ComplexityTheory.IsPolyTime (Formula × Nat) Formula amplificationInputEncoding
      framedEncoding (fun fm => amplify fm.1 fm.2) :=
  ⟨amplificationWitness⟩

/-- There is a deterministic polynomial-time transformation of a Boolean formula
and a unary parameter `m` whose output has model count congruent to `-1` for an
odd input count and `0` for an even one, modulo `2^(m+1)`. The input encoding
is `amplificationInputEncoding` and the output encoding is `framedEncoding`. -/
theorem exists_amplification_isPolyTime :
    ∃ transform : Formula × Nat → Formula,
      @MetaMathlibExt.ComplexityTheory.IsPolyTime (Formula × Nat) Formula
        amplificationInputEncoding framedEncoding transform ∧
      ∀ (f : Formula) (m : Nat),
        (modelCount (transform (f, m)) : Int) ≡ parityResidue (modelCount f)
          [ZMOD (2 : Int) ^ (m + 1)] :=
  ⟨fun fm => amplify fm.1 fm.2, isPolyTime_amplify, modelCount_amplify_modEq⟩

end Cslib.Complexity.ParityModulusAmplification.Runtime
