/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostHardness.Internal.Construction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# The flower instance from a token stream with unary numbers

This internal module shows that the canonical encoding of the flower instance can be computed in
polynomial time from a token stream that writes the vertex count, the edges and the turning costs
of the instance with numbers in unary: repeated halving scans convert the numbers to binary, and
a last scan frames the canonical encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace SatReduction

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Tokens -/

/- **Tokens of the stream.** A natural number, the end of an item, or the end of a section. -/
inductive Tok
  | num (k : ℕ)
  | itm
  | sec

/- **The code of a unary digit.** -/
def cU : List Bool := [true, true, true]

/- **The code of the end of a number.** -/
def cN : List Bool := [true, false, false]

/- **The code of the end of an item.** -/
def cI : List Bool := [false, true]

/- **The code of the end of a section.** -/
def cS : List Bool := [false, false]

/- **The token stream with unary numbers.** A number `k` is `k` unary digits followed by the end
of the number. -/
def renderU : List Tok → List Bool
  | [] => []
  | .num k :: ts => (List.replicate k cU).flatten ++ cN ++ renderU ts
  | .itm :: ts => cI ++ renderU ts
  | .sec :: ts => cS ++ renderU ts

/- **The token stream of the flower instance.** The vertex count; each edge `(u, v)` as `u`, `v`
and the end of an item; the end of a section; each turning-cost entry `(x, e, f, p, q)` as `x`,
`e`, `f` and the end of an item; the end of a section. -/
def toks (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) : List Tok :=
  .num (inst φ W).1 :: ((edges φ W).flatMap fun e => [.num e.1, .num e.2, .itm]) ++
    .sec :: ((costs φ W).flatMap fun c => [.num c.1, .num c.2.1, .num c.2.2.1, .itm]) ++
      [.sec]

/-! ### Scans -/

/- The code of a binary digit. -/
private def cD (d : Bool) : List Bool := if d then [true, true, false] else [true, false, true]

/- Tokens with a number written as unary digits followed by binary digits. -/
private inductive TokW
  | num (u : ℕ) (ds : List Bool)
  | itm
  | sec

private def renderW : List TokW → List Bool
  | [] => []
  | .num u ds :: ts => (List.replicate u cU).flatten ++ ds.flatMap cD ++ cN ++ renderW ts
  | .itm :: ts => cI ++ renderW ts
  | .sec :: ts => cS ++ renderW ts

/- One step of the halving scan. A state is the part of the code of a symbol read so far (none,
`0`, `1`, `11` or `10`), the parity of the unary digits read so far in the current number and
whether there was one. -/
private def hStep : Option (Bool × Option Bool) × Bool × Bool → Bool →
    (Option (Bool × Option Bool) × Bool × Bool) × List Bool
  | (none, p, s), b => ((some (b, none), p, s), [])
  | (some (false, _), p, s), true => ((none, p, s), cI)
  | (some (false, _), p, s), false => ((none, p, s), cS)
  | (some (true, none), p, s), b => ((some (true, some b), p, s), [])
  | (some (true, some true), p, _), true => ((none, !p, true), if p then cU else [])
  | (some (true, some true), p, s), false => ((none, p, s), cD true)
  | (some (true, some false), p, s), true => ((none, p, s), cD false)
  | (some (true, some false), p, s), false =>
    ((none, false, false), (if s then cD p else []) ++ cN)

/- The halving scan: every number loses half of its unary digits, rounded up, and gains the
parity of their count as a binary digit when it had one. -/
private def halve : List Bool → List Bool := scan hStep (fun _ => []) (none, false, false)

private theorem scan_cU (p s : Bool) (l : List Bool) :
    scan hStep (fun _ => []) (none, p, s) (cU ++ l) =
      (if p then cU else []) ++ scan hStep (fun _ => []) (none, !p, true) l := by
  simp [cU, scan, hStep]

private theorem mod_two_succ (u : ℕ) : ((u + 1) % 2 == 1) = !(u % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · rw [show (u + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (u + 1) % 2 = 0 by omega, h]; rfl

private theorem scan_rep (u : ℕ) (p s : Bool) (l : List Bool) :
    scan hStep (fun _ => []) (none, p, s) ((List.replicate u cU).flatten ++ l) =
      (List.replicate ((u + if p then 1 else 0) / 2) cU).flatten ++
        scan hStep (fun _ => []) (none, p ^^ (u % 2 == 1), s || decide (0 < u)) l := by
  induction u generalizing p s with
  | zero => cases p <;> cases s <;> rfl
  | succ u ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, scan_cU, ih, mod_two_succ]
    cases p
    · rw [show (u + 1 + if false = true then 1 else 0) / 2 = (u + if true = true then 1 else 0) / 2
        by simp]
      simp
    · rw [show (u + 1 + if true = true then 1 else 0) / 2 =
          (u + if false = true then 1 else 0) / 2 + 1 by simp; omega,
        List.replicate_succ, List.flatten_cons]
      simp

private theorem scan_digits (ds : List Bool) (p s : Bool) (l : List Bool) :
    scan hStep (fun _ => []) (none, p, s) (ds.flatMap cD ++ l) =
      ds.flatMap cD ++ scan hStep (fun _ => []) (none, p, s) l := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc, ← ih]
    cases d <;> simp [cD, scan, hStep]

private theorem scan_cN (p s : Bool) (l : List Bool) :
    scan hStep (fun _ => []) (none, p, s) (cN ++ l) =
      (if s then cD p else []) ++ cN ++ scan hStep (fun _ => []) (none, false, false) l := by
  simp [cN, scan, hStep]

/- One halving of a token. -/
private def hTok : TokW → TokW
  | .num u ds => .num (u / 2) (ds ++ if 0 < u then [decide (u % 2 = 1)] else [])
  | t => t

private theorem halve_renderW (ts : List TokW) :
    scan hStep (fun _ => []) (none, false, false) (renderW ts) = renderW (ts.map hTok) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | num u ds =>
      simp only [renderW, List.append_assoc, List.map_cons, hTok]
      rw [scan_rep, scan_digits, scan_cN, ih]
      simp only [Bool.false_xor, Bool.false_or, List.flatMap_append, List.append_assoc]
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp
      · simp only [hu, decide_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h]
    | itm =>
      simp only [renderW, List.map_cons, hTok]
      rw [show cI ++ renderW ts = false :: true :: renderW ts from rfl]
      simp [scan, hStep, ih, cI]
    | sec =>
      simp only [renderW, List.map_cons, hTok]
      rw [show cS ++ renderW ts = false :: false :: renderW ts from rfl]
      simp [scan, hStep, ih, cS]

private theorem iterate_halve (t : ℕ) (ts : List TokW) :
    (halve^[t]) (renderW ts) = renderW (ts.map (hTok^[t])) := by
  induction t generalizing ts with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, halve, halve_renderW, ← halve, ih, List.map_map]
    rfl

private theorem iterate_hTok_num (t u : ℕ) (ds : List Bool) (h : u ≤ t) :
    (hTok^[t]) (.num u ds) = .num 0 (ds ++ Computability.encodeNat u) := by
  induction t generalizing u ds with
  | zero =>
    obtain rfl : u = 0 := by omega
    rw [Function.iterate_zero, id, show Computability.encodeNat 0 = [] from rfl, List.append_nil]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [hTok, Nat.zero_div, lt_self_iff_false, ↓reduceIte, List.append_nil]
      rw [ih 0 ds (Nat.zero_le _)]
    · simp only [hTok, hu, ↓reduceIte]
      rw [ih (u / 2) _ (by omega), List.append_assoc,
        MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := u) (by omega)]
      rfl

private theorem iterate_hTok_itm (t : ℕ) : (hTok^[t]) .itm = .itm := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

private theorem iterate_hTok_sec (t : ℕ) : (hTok^[t]) .sec = .sec := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

/- The unary tokens as tokens without binary digits. -/
private def toW : Tok → TokW
  | .num k => .num k []
  | .itm => .itm
  | .sec => .sec

/- The binary tokens. -/
private def toB : Tok → TokW
  | .num k => .num 0 (Computability.encodeNat k)
  | .itm => .itm
  | .sec => .sec

private theorem renderU_eq (ts : List Tok) : renderU ts = renderW (ts.map toW) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [renderU, renderW, toW, ih]

private theorem le_length_renderU (ts : List Tok) (k : ℕ) (h : Tok.num k ∈ ts) :
    k ≤ (renderU ts).length := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp [renderU, cU, cN]
      omega
    · have := ih h
      cases t <;> simp [renderU] <;> omega

/- Enough halvings write every number in binary. -/
private theorem iterate_halve_renderU (ts : List Tok) (t : ℕ) (ht : (renderU ts).length ≤ t) :
    (halve^[t]) (renderU ts) = renderW (ts.map toB) := by
  rw [renderU_eq, iterate_halve, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  cases x with
  | num k =>
    have := le_length_renderU ts k hx
    simp only [Function.comp_apply, toW, toB]
    rw [iterate_hTok_num t k [] (by omega)]
    rfl
  | itm => exact iterate_hTok_itm t
  | sec => exact iterate_hTok_sec t

/- The credit of a state of the halving scan: three bits when the current number has a unary
digit, and one bit for each bit of a symbol read so far. -/
private def credit : Option (Bool × Option Bool) × Bool × Bool → ℕ
  | (b, _, s) => (if s then 3 else 0) + match b with
    | none => 0
    | some (_, none) => 1
    | some (_, some _) => 2

private theorem length_scan_halve :
    ∀ (l : List Bool) (q : Option (Bool × Option Bool) × Bool × Bool), (q.2.1 → q.2.2) →
      (scan hStep (fun _ => []) q l).length ≤ l.length + credit q := by
  intro l
  induction l with
  | nil => intro q _; simp [scan]
  | cons b l ih =>
    intro q hq
    obtain ⟨buf, p, s⟩ := q
    have key : ((hStep (buf, p, s) b).1.2.1 → (hStep (buf, p, s) b).1.2.2) ∧
        (hStep (buf, p, s) b).2.length + credit (hStep (buf, p, s) b).1 ≤
          1 + credit (buf, p, s) := by
      simp only at hq
      rcases buf with _ | ⟨_ | _, _ | _ | _⟩ <;> cases b <;> cases p <;> cases s <;>
        simp_all [hStep, credit, cU, cN, cI, cS, cD]
    have := ih _ key.1
    simp only [scan, List.length_append, List.length_cons]
    omega

private theorem length_halve (l : List Bool) : (halve l).length ≤ l.length := by
  have := length_scan_halve l (none, false, false) (by simp)
  unfold halve
  simpa [credit] using this

private theorem length_bitEncode_bits (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have : bitEncode (b :: l) = delimit (bitEncode b) ++ bitEncode l := rfl
    have hb : (bitEncode b).length = 1 := rfl
    rw [this, List.length_append, length_delimit, ih, hb, List.length_cons]
    omega

private theorem isPolyTime_halve : IsPolyTime halve := polyScan _ _ _

private theorem isPolyTime_iterate_halve :
    IsPolyTime (fun b : List Bool => (halve^[(bitEncode b).length + 1]) b) :=
  IsPolyTime.iterate isPolyTime_halve 0 fun b => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_halve b
    omega

/-! ### Framing -/

/- Where the framing scan is in the token stream: in the vertex count, at the first or second
number of an edge or after it, at the first, second or third number of a turning-cost entry or
after it, or after the stream. -/
private inductive Pos
  | top | e0 | e1 | eEnd | c0 | c1 | c2 | cEnd | fin
  deriving DecidableEq

private def Pos.toFin : Pos → Fin 9
  | .top => 0 | .e0 => 1 | .e1 => 2 | .eEnd => 3 | .c0 => 4 | .c1 => 5 | .c2 => 6
  | .cEnd => 7 | .fin => 8

private instance : Finite Pos :=
  Finite.of_injective Pos.toFin fun a b h => by cases a <;> cases b <;> simp_all [Pos.toFin]

/- The doubling of a bit string. -/
private def dbl (l : List Bool) : List Bool := l.flatMap fun c => [true, c]

private theorem dbl_append (l l' : List Bool) : dbl (l ++ l') = dbl l ++ dbl l' := by
  simp [dbl, List.flatMap_append]

private theorem delimit_eq_dbl (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [show delimit (b :: l) = true :: b :: delimit l from rfl, ih]
    rfl

/- The output of the framing scan for a binary digit. -/
private def fDigit : Pos → Bool → List Bool
  | .top, d => [true, d]
  | .e0, d | .c0, d | .c1, d | .c2, d => [true, true, true, true, true, true, true, d]
  | .e1, d => [true, true, true, d]
  | _, _ => []

/- The framing scan at the end of a number. -/
private def fNum : Pos → Pos × List Bool
  | .top => (.e0, [false])
  | .e0 => (.e1, [true, true, true, false])
  | .e1 => (.eEnd, [])
  | .c0 => (.c1, [true, true, true, false])
  | .c1 => (.c2, [true, true, true, false])
  | .c2 => (.cEnd, [true, true, true, false])
  | p => (p, [])

/- The tail of a turning-cost entry, `1` and `1`, doubled twice. -/
private def cTail : List Bool := dbl (dbl ([true, true, false] ++ [true]))

/- The framing scan at the end of an item. -/
private def fItm : Pos → Pos × List Bool
  | .eEnd => (.e0, [true, false])
  | .cEnd => (.c0, cTail ++ [true, false])
  | p => (p, [])

/- The framing scan at the end of a section. -/
private def fSec : Pos → Pos × List Bool
  | .e0 => (.c0, [false])
  | .c0 => (.fin, [false, false, true])
  | p => (p, [])

/- One step of the framing scan. -/
private def fStep : Option (Bool × Option Bool) × Pos → Bool →
    (Option (Bool × Option Bool) × Pos) × List Bool
  | (none, p), b => ((some (b, none), p), [])
  | (some (false, _), p), true => ((none, (fItm p).1), (fItm p).2)
  | (some (false, _), p), false => ((none, (fSec p).1), (fSec p).2)
  | (some (true, none), p), b => ((some (true, some b), p), [])
  | (some (true, some true), p), true => ((none, p), [])
  | (some (true, some true), p), false => ((none, p), fDigit p true)
  | (some (true, some false), p), true => ((none, p), fDigit p false)
  | (some (true, some false), p), false => ((none, (fNum p).1), (fNum p).2)

/- The framing scan. -/
private def frame : List Bool → List Bool := scan fStep (fun _ => []) (none, .top)

private theorem frame_digits (ds : List Bool) (p : Pos) (l : List Bool) :
    scan fStep (fun _ => []) (none, p) (ds.flatMap cD ++ l) =
      ds.flatMap (fDigit p) ++ scan fStep (fun _ => []) (none, p) l := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc, ← ih]
    cases d <;> simp [cD, scan, fStep]

private theorem frame_num (ds : List Bool) (p : Pos) (l : List Bool) :
    scan fStep (fun _ => []) (none, p) (renderW [.num 0 ds] ++ l) =
      ds.flatMap (fDigit p) ++ (fNum p).2 ++ scan fStep (fun _ => []) (none, (fNum p).1) l := by
  simp only [renderW, List.replicate_zero, List.flatten_nil, List.nil_append, List.append_nil,
    List.append_assoc]
  rw [frame_digits]
  simp [cN, scan, fStep]

private theorem frame_itm (p : Pos) (l : List Bool) :
    scan fStep (fun _ => []) (none, p) (cI ++ l) =
      (fItm p).2 ++ scan fStep (fun _ => []) (none, (fItm p).1) l := by
  simp [cI, scan, fStep]

private theorem frame_sec (p : Pos) (l : List Bool) :
    scan fStep (fun _ => []) (none, p) (cS ++ l) =
      (fSec p).2 ++ scan fStep (fun _ => []) (none, (fSec p).1) l := by
  simp [cS, scan, fStep]

private theorem fDigit_e0 (ds : List Bool) : ds.flatMap (fDigit .e0) = dbl (dbl (dbl ds)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.flatMap_cons, ih]; rfl

private theorem fDigit_c (p : Pos) (hp : p = .c0 ∨ p = .c1 ∨ p = .c2) (ds : List Bool) :
    ds.flatMap (fDigit p) = dbl (dbl (dbl ds)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, ih]
    rcases hp with rfl | rfl | rfl <;> rfl

private theorem fDigit_e1 (ds : List Bool) : ds.flatMap (fDigit .e1) = dbl (dbl ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.flatMap_cons, ih]; rfl

private theorem fDigit_top (ds : List Bool) : ds.flatMap (fDigit .top) = dbl ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.flatMap_cons, ih]; rfl

/- The tokens of the edges, in binary. -/
private def eToks (E : List (ℕ × ℕ)) : List TokW :=
  E.flatMap fun e => [.num 0 (Computability.encodeNat e.1), .num 0 (Computability.encodeNat e.2),
    .itm]

/- The tokens of the turning-cost entries, in binary. -/
private def cToks (C : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List TokW :=
  C.flatMap fun c => [.num 0 (Computability.encodeNat c.1),
    .num 0 (Computability.encodeNat c.2.1), .num 0 (Computability.encodeNat c.2.2.1), .itm]

private theorem renderW_append (ts ts' : List TokW) :
    renderW (ts ++ ts') = renderW ts ++ renderW ts' := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [renderW, ih]

private theorem frame_eToks (E : List (ℕ × ℕ)) (l : List Bool) :
    scan fStep (fun _ => []) (none, .e0) (renderW (eToks E) ++ l) =
      dbl (bitEncode E) ++ scan fStep (fun _ => []) (none, .e0) l := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have h1 : eToks (e :: E) = [.num 0 (Computability.encodeNat e.1)] ++
        ([.num 0 (Computability.encodeNat e.2)] ++ ([.itm] ++ eToks E)) := by
      simp [eToks]
    have h2 : bitEncode (e :: E) = delimit (delimit (Computability.encodeNat e.1) ++
        Computability.encodeNat e.2) ++ bitEncode E := rfl
    rw [h1, renderW_append, renderW_append, renderW_append, List.append_assoc,
      List.append_assoc, List.append_assoc, frame_num, frame_num]
    simp only [fNum]
    rw [show renderW [.itm] = cI from rfl, frame_itm]
    simp only [fItm]
    rw [ih]
    simp only [h2, delimit_eq_dbl, dbl_append, fDigit_e0, fDigit_e1, List.append_assoc]
    rfl

private theorem frame_cToks (C : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hC : ∀ c ∈ C, c.2.2.2 = (1, 1))
    (l : List Bool) :
    scan fStep (fun _ => []) (none, .c0) (renderW (cToks C) ++ l) =
      dbl (bitEncode C) ++ scan fStep (fun _ => []) (none, .c0) l := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    obtain ⟨a, b, f, p, q⟩ := c
    have hpq : (p, q) = (1, 1) := hC (a, b, f, p, q) (by simp)
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    have h1 : cToks ((a, b, f, 1, 1) :: C) = [.num 0 (Computability.encodeNat a)] ++
        ([.num 0 (Computability.encodeNat b)] ++ ([.num 0 (Computability.encodeNat f)] ++
          ([.itm] ++ cToks C))) := by
      simp [cToks]
    have h2 : bitEncode ((a, b, f, 1, 1) :: C) = delimit (delimit (Computability.encodeNat a) ++
        delimit (Computability.encodeNat b) ++ delimit (Computability.encodeNat f) ++
          delimit [true] ++ [true]) ++ bitEncode C := by
      change delimit (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode f) ++
        (delimit (bitEncode 1) ++ bitEncode 1)))) ++ bitEncode C = _
      simp only [BinaryNatEncoding.bitEncode_nat, List.append_assoc]
      rfl
    rw [h1, renderW_append, renderW_append, renderW_append, renderW_append, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc, frame_num, frame_num, frame_num]
    simp only [fNum]
    rw [show renderW [.itm] = cI from rfl, frame_itm]
    simp only [fItm]
    rw [ih fun c hc => hC c (List.mem_cons_of_mem _ hc)]
    simp only [h2, delimit_eq_dbl, dbl_append, fDigit_c .c0 (by simp),
      fDigit_c .c1 (by simp), fDigit_c .c2 (by simp), cTail, List.append_assoc]
    rfl

private theorem costs_tail {φ : Cslib.Complexity.DenseSAT.CNF} {W : ℕ} :
    ∀ c ∈ costs φ W, c.2.2.2 = (1, 1) := by
  intro c hc
  simp only [costs, costsOf, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hc
  rfl

private theorem frame_toks (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    frame (renderW ((toks φ W).map toB)) = bitEncode (inst φ W) := by
  have hmap : (toks φ W).map toB = [.num 0 (Computability.encodeNat (inst φ W).1)] ++
      (eToks (edges φ W) ++ ([.sec] ++ (cToks (costs φ W) ++ [.sec]))) := by
    simp [toks, toB, eToks, cToks, List.map_flatMap]
  rw [hmap, renderW_append, renderW_append, renderW_append, renderW_append, frame, frame_num]
  simp only [fNum]
  rw [frame_eToks, show renderW [.sec] = cS from rfl, frame_sec]
  simp only [fSec]
  rw [frame_cToks _ costs_tail, ← List.append_nil cS, frame_sec]
  simp only [fSec, fDigit_top]
  have hb : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β),
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := fun _ _ => rfl
  rw [show inst φ W = (W + 1 + φ.length, edges φ W, costs φ W, 0, 1) from rfl, hb, hb, hb, hb]
  simp only [BinaryNatEncoding.bitEncode_nat, delimit_eq_dbl, List.append_assoc]
  rfl

/- **From a token stream to the flower instance.** Let `M` be a polynomial-time function on bit
strings that sends every `x` to the token stream with unary numbers of the flower instance
`inst (Φ x) (Wf x)`. Then the map sending `x` to the canonical encoding of that instance is
polynomial-time: the numbers are converted to binary by repeated halving scans, and a last scan
frames the encoding. -/
theorem isPolyTime_bitEncode_inst {M : List Bool → List Bool} (hM : IsPolyTime M)
    (Φ : List Bool → Cslib.Complexity.DenseSAT.CNF) (Wf : List Bool → ℕ)
    (hMx : ∀ x, M x = renderU (toks (Φ x) (Wf x))) :
    IsPolyTime (fun x => bitEncode (inst (Φ x) (Wf x))) := by
  have h := (hM.comp isPolyTime_iterate_halve).comp (polyScan fStep (fun _ => []) (none, .top))
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  rw [hMx, iterate_halve_renderU _ _ (by rw [length_bitEncode_bits]; omega)]
  exact (frame_toks _ _).symm

end SatReduction

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
