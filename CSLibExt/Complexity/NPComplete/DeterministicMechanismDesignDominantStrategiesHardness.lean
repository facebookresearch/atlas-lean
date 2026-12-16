/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesDefs

import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.DeriveFintype

/-!
# SAT reduces to deterministic mechanism design with dominant strategies

This module proves that SAT has a polynomial-time many-one reduction to DETERMINISTIC MECHANISM
DESIGN WITH DOMINANT STRATEGIES with two agents
(`satDec_polyManyOneRed_deterministicMechanismDesignDominantStrategies`).

The reduction first applies the library's map from SAT to CLIQUE
(`Cslib.Complexity.Karp.reduceClique`), whose output encodes a graph on vertices
`0, ..., N - 1` by its pair bits, and a clique size `k`. It then builds the following instance;
this construction is derived here.

* Agent 1 has a type `t_v` for each vertex `v`, of probability `2^(-(N - v))`, and one more type
  `z`, of probability `2^(-N)`. There are `N + 1` outcomes: `ω` and one outcome `o_v` for each
  vertex `v`.
* Agent 1's utility is `2` for type `t_v` and outcome `o_v`, `3` for type `t_v` and outcome `o_w`
  when `v < w` and the vertices `v` and `w` are not adjacent, and `0` otherwise.
* Agent 2 has one type, of probability `1`, and utility `0` for every outcome.
* The objective is `2^(N - v)` for type `t_v` and outcome `o_v`, and `0` otherwise. The goal is
  `k`.

The expected objective of a mechanism is the number of vertices `v` whose type `t_v` it maps to
`o_v`. In a mechanism that implements its outcome function in dominant strategies these vertices
form a clique: if `v < w` were two of them and not adjacent, type `t_v` would report `t_w` and
get utility `3` instead of `2`. Conversely, a clique `C` with `k` vertices gives the mechanism
that maps `t_v` to `o_v` when `v` is in `C`, else to `o_w` for some `w` in `C` with `v < w` not
adjacent to `v`, and to `ω` when there is no such `w` (and for `z`).

Each table of the instance is written by a walker: a queue of symbols that encodes the row
structure of the tables, rotated by one symbol per pass while each pass appends a fixed word to
the output. One pass is a finite-state scan (`Cslib.Complexity.PolynomialEncoding.StreamScan`),
and a linear number of passes runs in polynomial time
(`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`). The binary numbers of the instance come
from a counter scan in the same way.

Conitzer and Sandholm prove the problem NP-complete even with two agents and the social welfare
as the objective (Theorem 1), by a reduction from INDEPENDENT-SET; the construction above is not
theirs.

## References

* [V. Conitzer and T. Sandholm, *Complexity of Mechanism Design* (Theorem 1)][conitzer2002mechanism]
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp (pairs adjBits)

/-! ### Iterated finite-state scans -/

private theorem scan_length_le {Q : Type} (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (φ : Q → ℕ)
    (hstep : ∀ q b, (step q b).2.length + φ (step q b).1 ≤ φ q + 1)
    (hfin : ∀ q, (finish q).length ≤ φ q) (q : Q) (l : List Bool) :
    (scan step finish q l).length ≤ l.length + φ q := by
  induction l generalizing q with
  | nil => simpa [scan] using hfin q
  | cons b l ih =>
    have h1 := ih (step q b).1
    have h2 := hstep q b
    simp only [scan, List.length_append, List.length_cons]
    omega

private theorem length_bitEncode_bits (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
    Cslib.Complexity.DenseSAT.Converter.encSnd, List.length_flatMap]
  simp [Nat.mul_comm]

/-- A scan iterated as often as three times the length of its start, between two
polynomial-time maps, is polynomial-time, if one pass adds at most a constant to the length. -/
private theorem isPolyTime_iter {init ex : List Bool → List Bool} (hi : IsPolyTime init)
    (he : IsPolyTime ex) {Q : Type} [Finite Q] (st : Q → Bool → Q × List Bool)
    (fi : Q → List Bool) (q : Q) (c : ℕ)
    (hc : ∀ l, (scan st fi q l).length ≤ l.length + c) :
    IsPolyTime (fun x => ex ((scan st fi q)^[3 * (init x).length + 1] (init x))) := by
  have hit := (polyScan st fi q).iterate (3 * c) (fun l => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hc l
    omega)
  have h := (hi.comp hit).comp he
  simpa [Function.comp_def, length_bitEncode_bits] using h

/-! ### The walker

The walker keeps a queue of symbols, the pair bits still to read and its output. One pass moves
the front symbol of the queue to its back and appends a fixed word, chosen by a table `ch` from
the event of the pass. -/

/-- Queue symbols. -/
inductive Sym | a | b | d | w | m1 | m2 | mz
  deriving DecidableEq

instance Sym.instFintype : Fintype Sym where
  elems := ⟨↑[Sym.a, .b, .d, .w, .m1, .m2, .mz], by decide⟩
  complete := fun x => by cases x <;> decide

/-- The three-bit code of a symbol; `[true, true, true]` ends the queue. -/
private def Sym.code : Sym → List Bool
  | .a => [false, false, false]
  | .b => [false, false, true]
  | .d => [false, true, false]
  | .w => [false, true, true]
  | .m1 => [true, false, false]
  | .m2 => [true, false, true]
  | .mz => [true, true, false]

private def Sym.ofBits : Bool → Bool → Bool → Option Sym
  | false, false, false => some .a
  | false, false, true => some .b
  | false, true, false => some .d
  | false, true, true => some .w
  | true, false, false => some .m1
  | true, false, true => some .m2
  | true, true, false => some .mz
  | true, true, true => none

private def Sym.isMark : Sym → Bool
  | .m1 | .m2 | .mz => true
  | _ => false

/-- Events of a pass. -/
inductive Ev
  | r1a (c : Bool) | r1d | r1b | r1w | r1m
  | r2a | r2d | r2b | r2w | r2m (last : Bool)
  | zd | zb | zw | zend
  deriving DecidableEq, Fintype

/-- The first marker of a queue. -/
private def mark : List Sym → Option Sym
  | [] => none
  | s :: q => if s.isMark then some s else mark q

/-- The event of moving a cell symbol, given the marker of the queue. -/
private def cellEv (s : Sym) : Option Sym → Option Ev
  | some .m1 => match s with
    | .d => some .r1d | .b => some .r1b | .w => some .r1w | _ => none
  | some .m2 => match s with
    | .a => some .r2a | .d => some .r2d | .b => some .r2b | .w => some .r2w | _ => none
  | some .mz => match s with
    | .d => some .zd | .b => some .zb | .w => some .zw | _ => none
  | _ => none

private def emit (ch : Ev → List Bool) : Option Ev → List Bool
  | none => []
  | some e => ch e

private abbrev St := List Sym × List Bool × List Bool

/-- One pass of the walker. -/
private def wstep (ch : Ev → List Bool) : St → St
  | ([], bs, o) => ([], bs, o)
  | (.m1 :: q, bs, o) => (q ++ [.m2], bs, o ++ ch .r1m)
  | (.m2 :: q, bs, o) =>
    match q with
    | .w :: .a :: q' => (.w :: q' ++ [.b, .m1], bs, o ++ ch (.r2m false))
    | _ => (q ++ [.mz], bs, o ++ ch (.r2m true))
  | (.mz :: q, bs, o) => (q, bs, o ++ ch .zend)
  | (.a :: q, bs, o) =>
    if mark q = some .m1 then
      match bs with
      | [] => (q ++ [.a], [], o)
      | c :: bs' => (q ++ [.a], bs', o ++ ch (.r1a c))
    else (q ++ [.a], bs, o ++ emit ch (cellEv .a (mark q)))
  | (.b :: q, bs, o) => (q ++ [.b], bs, o ++ emit ch (cellEv .b (mark q)))
  | (.d :: q, bs, o) => (q ++ [.d], bs, o ++ emit ch (cellEv .d (mark q)))
  | (.w :: q, bs, o) => (q ++ [.w], bs, o ++ emit ch (cellEv .w (mark q)))

private def esc (bs : List Bool) : List Bool := bs.flatMap fun c => [true, c]

/-- The walker state as a bit string. -/
private def flat : St → List Bool
  | (q, bs, o) => q.flatMap Sym.code ++ [true, true, true] ++ esc bs ++ false :: o

/-! The pass as a finite-state scan of `flat`. -/

inductive Act | idle | pop | ev (e : Ev)
  deriving Fintype

private def Act.ofOpt : Option Ev → Act
  | some e => .ev e
  | none => .idle

inductive Buf | e0 | e1 (x : Bool) | e2 (x y : Bool)
  deriving Fintype

inductive WQ
  | fr (buf : Buf)
  | u (s : Sym) (mo : Option Sym) (look : Fin 3) (drop : Bool) (buf : Buf)
  | bt (a : Act)
  | bh (a : Act)
  | ot (o : Option Ev)
  | cp
  deriving Fintype

/-- The symbols pushed at the back for front symbol `s`. -/
private def pushes (s : Sym) (drop : Bool) : List Bool :=
  match s with
  | .m1 => Sym.m2.code
  | .m2 => if drop then Sym.b.code ++ Sym.m1.code else Sym.mz.code
  | .mz => []
  | s => s.code

private def act (s : Sym) (mo : Option Sym) (drop : Bool) : Act :=
  match s with
  | .a => if mo = some .m1 then .pop else Act.ofOpt (cellEv .a mo)
  | .m1 => .ev .r1m
  | .m2 => .ev (.r2m (!drop))
  | .mz => .ev .zend
  | s => Act.ofOpt (cellEv s mo)

/-- The event a pass emits once the bits are read. -/
private def Act.out : Act → Option Ev
  | .ev e => some e
  | _ => none

/-- The step on the last bit of a queue code `x, y, z` after the front. -/
private def uCode (s : Sym) (mo : Option Sym) (look : Fin 3) (drop : Bool) (x y z : Bool) :
    WQ × List Bool :=
  match Sym.ofBits x y z with
  | none => (.bt (act s mo drop), pushes s drop ++ [true, true, true])
  | some t =>
    if look = 0 then (.u s mo (if t = .w then 1 else 2) drop .e0, t.code)
    else if look = 1 then
      (if t = .a then (.u s mo 2 true .e0, []) else (.u s mo 2 drop .e0, t.code))
    else (.u s (mo.or (if t.isMark then some t else none)) 2 drop .e0, t.code)

private def wraw : WQ → Bool → WQ × List Bool
  | .fr .e0, x => (.fr (.e1 x), [])
  | .fr (.e1 x), y => (.fr (.e2 x y), [])
  | .fr (.e2 x y), z =>
    match Sym.ofBits x y z with
    | none => (.cp, [true, true, true])
    | some s => (.u s (if s.isMark then some s else none) (if s = .m2 then 0 else 2) false .e0, [])
  | .u s mo look drop .e0, x => (.u s mo look drop (.e1 x), [])
  | .u s mo look drop (.e1 x), y => (.u s mo look drop (.e2 x y), [])
  | .u s mo look drop (.e2 x y), z => uCode s mo look drop x y z
  | .bt a, true => (.bh a, [])
  | .bt a, false => (.ot a.out, [false])
  | .bh .pop, c => (.bt (.ev (.r1a c)), [])
  | .bh a, c => (.bt a, [true, c])
  | .ot o, x => (.ot o, [x])
  | .cp, x => (.cp, [x])

private def wfin (ch : Ev → List Bool) : WQ → List Bool
  | .ot o => emit ch o
  | _ => []

/-! The scan computes the pass. -/

private theorem scan_ot (ch : Ev → List Bool) (o : Option Ev) (l : List Bool) :
    scan wraw (wfin ch) (.ot o) l = l ++ emit ch o := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [scan, wraw, ih]

private theorem scan_cp (ch : Ev → List Bool) (l : List Bool) :
    scan wraw (wfin ch) .cp l = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [scan, wraw, ih]

private theorem wraw_bt_true (a : Act) : wraw (.bt a) true = (.bh a, []) := rfl

private theorem wraw_bt_false (a : Act) : wraw (.bt a) false = (.ot a.out, [false]) := rfl

private theorem scan_bt (ch : Ev → List Bool) (a : Act)
    (hna : ∀ c, wraw (.bh a) c = (.bt a, [true, c])) (bs rest : List Bool) :
    scan wraw (wfin ch) (.bt a) (esc bs ++ false :: rest) =
      esc bs ++ false :: (rest ++ emit ch a.out) := by
  induction bs with
  | nil => simp [esc, scan, wraw_bt_false, scan_ot]
  | cons c bs ih =>
    simp only [esc, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp only [scan, wraw_bt_true, hna, List.nil_append, List.cons_append, ih]

private theorem scan_bt_ofOpt (ch : Ev → List Bool) (x : Option Ev) (bs rest : List Bool) :
    scan wraw (wfin ch) (.bt (Act.ofOpt x)) (esc bs ++ false :: rest) =
      esc bs ++ false :: (rest ++ emit ch x) := by
  have h : (Act.ofOpt x).out = x := by cases x <;> rfl
  rw [scan_bt ch _ (fun c => by cases x <;> rfl), h]

private theorem scan_bt_pop_nil (ch : Ev → List Bool) (rest : List Bool) :
    scan wraw (wfin ch) (.bt .pop) (esc [] ++ false :: rest) = false :: rest := by
  simp [esc, scan, wraw, Act.out, scan_ot, emit]

private theorem scan_bt_pop_cons (ch : Ev → List Bool) (c : Bool) (bs rest : List Bool) :
    scan wraw (wfin ch) (.bt .pop) (esc (c :: bs) ++ false :: rest) =
      esc bs ++ false :: (rest ++ ch (.r1a c)) := by
  have h := scan_bt ch (.ev (.r1a c)) (fun _ => rfl) bs rest
  simp only [esc, List.flatMap_cons, List.cons_append, List.nil_append] at h ⊢
  simp only [scan, wraw, List.nil_append]
  exact h

private theorem scan_u2 (ch : Ev → List Bool) (s : Sym) (mo : Option Sym) (drop : Bool)
    (ts : List Sym) (rest : List Bool) :
    scan wraw (wfin ch) (.u s mo 2 drop .e0) (ts.flatMap Sym.code ++ true :: true :: true :: rest) =
      ts.flatMap Sym.code ++ (pushes s drop ++ true :: true :: true ::
        scan wraw (wfin ch) (.bt (act s (mo.or (mark ts)) drop)) rest) := by
  induction ts generalizing mo with
  | nil => simp [scan, wraw, uCode, Sym.ofBits, mark]
  | cons t ts ih =>
    cases t <;> cases mo <;> simp [scan, wraw, uCode, Sym.ofBits, Sym.code, mark, Sym.isMark, ih]

private theorem scan_front (ch : Ev → List Bool) (s : Sym) (l : List Bool) :
    scan wraw (wfin ch) (.fr .e0) (s.code ++ l) =
      scan wraw (wfin ch)
        (.u s (if s.isMark then some s else none) (if s = .m2 then 0 else 2) false .e0) l := by
  cases s <;> rfl

private theorem flat_eq (q : List Sym) (bs : List Bool) (o : List Bool) :
    flat (q, bs, o) = q.flatMap Sym.code ++ true :: true :: true :: (esc bs ++ false :: o) := by
  simp [flat]

private theorem scan_cell (ch : Ev → List Bool) (s : Sym) (hs : s ≠ .a) (hm : s.isMark = false)
    (q : List Sym) (bs : List Bool) (o : List Bool) :
    scan wraw (wfin ch) (.fr .e0) (flat (s :: q, bs, o)) =
      flat (q ++ [s], bs, o ++ emit ch (cellEv s (mark q))) := by
  have hm2 : s ≠ .m2 := by rintro rfl; simp [Sym.isMark] at hm
  have hact : act s (mark q) false = Act.ofOpt (cellEv s (mark q)) := by
    cases s <;> simp_all [act, Sym.isMark]
  have hpush : pushes s false = s.code := by cases s <;> simp_all [pushes, Sym.isMark]
  rw [flat_eq, List.flatMap_cons, List.append_assoc, scan_front]
  simp only [hm2, hm, ↓reduceIte, Bool.false_eq_true]
  have h := scan_u2 ch s none false q (esc bs ++ false :: o)
  simp only [Option.none_or] at h
  rw [h, hact, hpush, scan_bt_ofOpt, flat_eq]
  simp

private theorem scan_m2rest (ch : Ev → List Bool) (drop : Bool) (ts : List Sym) (bs : List Bool)
    (o : List Bool) :
    scan wraw (wfin ch) (.u .m2 (some .m2) 2 drop .e0)
        (ts.flatMap Sym.code ++ true :: true :: true :: (esc bs ++ false :: o)) =
      ts.flatMap Sym.code ++ (pushes .m2 drop ++ true :: true :: true ::
        (esc bs ++ false :: (o ++ ch (.r2m (!drop))))) := by
  rw [scan_u2]
  have h2 : act .m2 ((some Sym.m2).or (mark ts)) drop = Act.ofOpt (some (.r2m (!drop))) := rfl
  rw [h2, scan_bt_ofOpt]
  rfl

private theorem scan_flat (ch : Ev → List Bool) (st : St) :
    scan wraw (wfin ch) (.fr .e0) (flat st) = flat (wstep ch st) := by
  obtain ⟨q, bs, o⟩ := st
  cases q with
  | nil => simp [flat, wstep, scan, wraw, Sym.ofBits, scan_cp]
  | cons s q =>
    cases s with
    | b => rw [scan_cell ch .b (by decide) rfl]; rfl
    | d => rw [scan_cell ch .d (by decide) rfl]; rfl
    | w => rw [scan_cell ch .w (by decide) rfl]; rfl
    | a =>
      rw [flat_eq, List.flatMap_cons, List.append_assoc, scan_front]
      have h := scan_u2 ch .a none false q (esc bs ++ false :: o)
      simp only [Option.none_or] at h
      simp only [Sym.isMark, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h ⊢
      rw [h]
      by_cases hm : mark q = some .m1
      · simp only [act, hm, ↓reduceIte, wstep]
        cases bs with
        | nil =>
          rw [scan_bt_pop_nil]
          simp [flat_eq, pushes, esc]
        | cons c bs =>
          rw [scan_bt_pop_cons]
          simp [flat_eq, pushes]
      · simp only [act, hm, ↓reduceIte, wstep, scan_bt_ofOpt, pushes]
        simp [flat_eq]
    | m1 =>
      rw [flat_eq, List.flatMap_cons, List.append_assoc, scan_front]
      have h := scan_u2 ch .m1 (some .m1) false q (esc bs ++ false :: o)
      simp only [Option.some_or] at h
      simp only [Sym.isMark, ↓reduceIte, reduceCtorEq] at h ⊢
      rw [h]
      have h2 : act .m1 (some .m1) false = Act.ofOpt (some .r1m) := rfl
      rw [h2, scan_bt_ofOpt]
      simp [wstep, flat_eq, pushes, emit]
    | mz =>
      rw [flat_eq, List.flatMap_cons, List.append_assoc, scan_front]
      have h := scan_u2 ch .mz (some .mz) false q (esc bs ++ false :: o)
      simp only [Option.some_or] at h
      simp only [Sym.isMark, ↓reduceIte, reduceCtorEq] at h ⊢
      rw [h]
      have h2 : act .mz (some .mz) false = Act.ofOpt (some .zend) := rfl
      rw [h2, scan_bt_ofOpt]
      simp [wstep, flat_eq, pushes, emit]
    | m2 =>
      rw [flat_eq, List.flatMap_cons, List.append_assoc, scan_front]
      simp only [Sym.isMark, ↓reduceIte]
      have lend : ∀ (look : Fin 3) (dr : Bool) (r : List Bool),
          scan wraw (wfin ch) (.u .m2 (some .m2) look dr .e0) (true :: true :: true :: r) =
            scan wraw (wfin ch) (.u .m2 (some .m2) 2 dr .e0) (true :: true :: true :: r) :=
        fun _ _ _ => rfl
      have l0 : ∀ (t : Sym) (r : List Bool),
          scan wraw (wfin ch) (.u .m2 (some .m2) 0 false .e0) (t.code ++ r) =
            t.code ++ scan wraw (wfin ch)
              (.u .m2 (some .m2) (if t = .w then 1 else 2) false .e0) r := by
        intro t r; cases t <;> rfl
      have l1 : ∀ (t : Sym) (r : List Bool),
          scan wraw (wfin ch) (.u .m2 (some .m2) 1 false .e0) (t.code ++ r) =
            if t = .a then scan wraw (wfin ch) (.u .m2 (some .m2) 2 true .e0) r
            else t.code ++ scan wraw (wfin ch) (.u .m2 (some .m2) 2 false .e0) r := by
        intro t r; cases t <;> rfl
      cases q with
      | nil =>
        rw [List.flatMap_nil, List.nil_append, lend]
        have h := scan_m2rest ch false [] bs o
        rw [List.flatMap_nil, List.nil_append] at h
        rw [h]
        simp [wstep, flat_eq, pushes]
      | cons t q =>
        rw [List.flatMap_cons, List.append_assoc, l0]
        by_cases ht : t = .w
        · subst ht
          simp only [↓reduceIte]
          cases q with
          | nil =>
            rw [List.flatMap_nil, List.nil_append, lend]
            have h := scan_m2rest ch false [] bs o
            rw [List.flatMap_nil, List.nil_append] at h
            rw [h]
            simp [wstep, flat_eq, pushes]
          | cons t2 q2 =>
            rw [List.flatMap_cons, List.append_assoc, l1]
            by_cases ht2 : t2 = .a
            · subst ht2
              simp only [↓reduceIte]
              rw [scan_m2rest]
              simp [wstep, flat_eq, pushes]
            · simp only [ht2, ↓reduceIte]
              rw [scan_m2rest]
              cases t2 <;> simp_all [wstep, flat_eq, pushes]
        · simp only [ht, ↓reduceIte]
          rw [scan_m2rest]
          cases t <;> cases q <;> simp_all [wstep, flat_eq, pushes]

/-! One pass lengthens the state by a bounded amount. -/

private def wpot (C : ℕ) : WQ → ℕ
  | .fr .e0 => C + 6
  | .fr (.e1 _) => C + 7
  | .fr (.e2 _ _) => C + 8
  | .u _ _ _ _ .e0 => C + 6
  | .u _ _ _ _ (.e1 _) => C + 7
  | .u _ _ _ _ (.e2 _ _) => C + 8
  | .bt _ => C
  | .bh _ => C + 1
  | .ot _ => C
  | .cp => 0

private theorem pushes_length (s : Sym) (drop : Bool) : (pushes s drop).length ≤ 6 := by
  cases s <;> cases drop <;> simp [pushes, Sym.code]

private theorem wscan_length (ch : Ev → List Bool) (C : ℕ) (hC : ∀ e, (ch e).length ≤ C)
    (l : List Bool) : (scan wraw (wfin ch) (.fr .e0) l).length ≤ l.length + (C + 6) := by
  apply scan_length_le wraw (wfin ch) (wpot C) _ _ (.fr .e0) l
  · intro q b
    rcases q with buf | ⟨s, mo, look, drop, buf⟩ | a | a | o | _
    · rcases buf with _ | x | ⟨x, y⟩
      · simp [wraw, wpot]
      · simp [wraw, wpot]
      · cases h : Sym.ofBits x y b <;> simp [wraw, wpot, h]
    · rcases buf with _ | x | ⟨x, y⟩
      · simp [wraw, wpot]
      · simp [wraw, wpot]
      · simp only [wraw, uCode]
        cases h : Sym.ofBits x y b with
        | none =>
          have := pushes_length s drop
          simp [wpot]
          omega
        | some t => split_ifs <;> (cases t <;> simp [wpot, Sym.code] <;> omega)
    · cases b <;> simp [wraw, wpot]; omega
    · cases a <;> simp [wraw, wpot] <;> omega
    · simp [wraw, wpot]
      omega
    · simp [wraw, wpot]
  · intro q
    cases q with
    | ot o =>
      cases o with
      | none => simp [wfin, emit]
      | some e => exact hC e
    | _ => simp [wfin]

/-! ### A binary counter

The state `delimit us ++ c` holds unary units `us` and a binary counter `c`, least significant bit
first; one pass removes a unit and adds one to the counter. -/

inductive CQ | s0 | s1 | p0 (i : Bool) | p1 (i : Bool) | k (carry : Bool)
  deriving Fintype

private def craw : CQ → Bool → CQ × List Bool
  | .s0, true => (.s1, [])
  | .s0, false => (.k false, [false])
  | .s1, _ => (.p0 true, [])
  | .p0 i, true => (.p1 i, [true])
  | .p0 i, false => (.k i, [false])
  | .p1 i, x => (.p0 i, [x])
  | .k true, true => (.k true, [false])
  | .k true, false => (.k false, [true])
  | .k false, x => (.k false, [x])

private def cfin : CQ → List Bool
  | .k true => [true]
  | _ => []

private theorem scan_k (c : List Bool) :
    scan craw cfin (.k true) c = Cslib.Complexity.ClosestBinarySucc.incBits c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    cases x <;> simp [scan, craw, Cslib.Complexity.ClosestBinarySucc.incBits, ih, scan_k_false]
where
  scan_k_false (c : List Bool) : scan craw cfin (.k false) c = c := by
    induction c with
    | nil => rfl
    | cons x c ih => simp [scan, craw, ih]

private theorem scan_p (i : Bool) (us c : List Bool) :
    scan craw cfin (.p0 i) (delimit us ++ c) = delimit us ++ scan craw cfin (.k i) c := by
  induction us with
  | nil => simp [delimit, scan, craw]
  | cons x us ih => simp [delimit, scan, craw, ih]

private theorem cscan_cons (u : Bool) (us c : List Bool) :
    scan craw cfin .s0 (delimit (u :: us) ++ c) =
      delimit us ++ Cslib.Complexity.ClosestBinarySucc.incBits c := by
  simp [delimit, scan, craw, scan_p, scan_k]

private theorem cscan_nil (c : List Bool) :
    scan craw cfin .s0 (delimit [] ++ c) = delimit [] ++ c := by
  simp [delimit, scan, craw, scan_k.scan_k_false]

private theorem cscan_length (l : List Bool) :
    (scan craw cfin .s0 l).length ≤ l.length + 1 := by
  apply scan_length_le craw cfin (fun _ => 1) _ _ .s0 l
  · intro q b
    rcases q with _ | _ | i | i | i <;> cases b <;> (try cases i) <;> simp [craw]
  · intro q
    rcases q with _ | _ | i | i | i <;> (try cases i) <;> simp [cfin]

private theorem cscan_iter (n m : ℕ) (us : List Bool) (hus : us.length = n) (t : ℕ) (ht : n ≤ t) :
    (scan craw cfin .s0)^[t] (delimit us ++ Computability.encodeNat m) =
      delimit [] ++ Computability.encodeNat (m + n) := by
  induction n generalizing us m t with
  | zero =>
    rw [List.length_eq_zero_iff] at hus
    subst hus
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih (Nat.zero_le _), cscan_nil]
  | succ n ih =>
    obtain ⟨u, us, rfl⟩ : ∃ u us', us = u :: us' := by
      cases us with
      | nil => simp at hus
      | cons u us' => exact ⟨u, us', rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply, cscan_cons,
      Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat,
      ih (m + 1) us (by simpa using hus) t (by omega)]
    congr 2
    omega

/-! ### Runs of the walker -/

private theorem mark_append {T : List Sym} (U : List Sym) (h : mark T ≠ none) :
    mark (T ++ U) = mark T := by
  induction T with
  | nil => simp [mark] at h
  | cons s T ih =>
    simp only [List.cons_append, mark]
    split_ifs with hs
    · rfl
    · exact ih (by simpa [mark, hs] using h)

private theorem mark_replicate {s : Sym} (hs : s.isMark = false) (n : ℕ) (T : List Sym) :
    mark (List.replicate n s ++ T) = mark T := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, mark, hs, ih]

/-- Moving `n` copies of a cell symbol. -/
private theorem wcells (ch : Ev → List Bool) (s : Sym) (hs : s.isMark = false) (mo : Option Sym)
    (hstep : ∀ q bs o, mark q = mo →
      wstep ch (s :: q, bs, o) = (q ++ [s], bs, o ++ emit ch (cellEv s mo)))
    (n : ℕ) (T : List Sym) (hT : mark T = mo) (hmo : mo ≠ none) (bs : List Bool)
    (o : List Bool) :
    (wstep ch)^[n] (List.replicate n s ++ T, bs, o) =
      (T ++ List.replicate n s, bs, o ++ (List.replicate n (emit ch (cellEv s mo))).flatten) := by
  induction n generalizing T o with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, List.cons_append,
      hstep _ _ _ (by rw [mark_replicate hs, hT]), List.append_assoc,
      ih (T ++ [s]) (by rw [mark_append _ (by rw [hT]; exact hmo), hT])]
    simp [List.replicate_succ]

/-- Popping one bit for each of `cs.length` copies of `a`, in the first rotation. -/
private theorem wpops (ch : Ev → List Bool) (T : List Sym) (hT : mark T = some .m1)
    (cs rest : List Bool) (o : List Bool) :
    (wstep ch)^[cs.length] (List.replicate cs.length .a ++ T, cs ++ rest, o) =
      (T ++ List.replicate cs.length .a, rest, o ++ cs.flatMap fun c => ch (.r1a c)) := by
  induction cs generalizing T o with
  | nil => simp
  | cons c cs ih =>
    have hm : mark (List.replicate cs.length Sym.a ++ T) = some .m1 := by
      rw [mark_replicate rfl, hT]
    rw [List.length_cons, Function.iterate_succ_apply, List.replicate_succ, List.cons_append,
      List.cons_append]
    simp only [wstep, hm, ↓reduceIte]
    rw [List.append_assoc, ih (T ++ [Sym.a]) (by rw [mark_append _ (by simp [hT]), hT])]
    simp

@[simp] private theorem mark_ra (n : ℕ) (T : List Sym) :
    mark (List.replicate n Sym.a ++ T) = mark T := mark_replicate rfl n T

@[simp] private theorem mark_rb (n : ℕ) (T : List Sym) :
    mark (List.replicate n Sym.b ++ T) = mark T := mark_replicate rfl n T

@[simp] private theorem mark_rb' (n : ℕ) : mark (List.replicate n Sym.b) = none := by
  have h := mark_rb n []
  rwa [List.append_nil] at h

private theorem mark_append_none {T : List Sym} (U : List Sym) (h : mark T = none) :
    mark (T ++ U) = mark U := by
  induction T with
  | nil => rfl
  | cons s T ih =>
    simp only [List.cons_append, mark] at h ⊢
    split_ifs at h ⊢ with hs
    exact ih h

@[simp] private theorem mark_cons_a (q : List Sym) : mark (Sym.a :: q) = mark q := rfl
@[simp] private theorem mark_cons_b (q : List Sym) : mark (Sym.b :: q) = mark q := rfl
@[simp] private theorem mark_cons_d (q : List Sym) : mark (Sym.d :: q) = mark q := rfl
@[simp] private theorem mark_cons_w (q : List Sym) : mark (Sym.w :: q) = mark q := rfl
@[simp] private theorem mark_cons_m1 (q : List Sym) : mark (Sym.m1 :: q) = some .m1 := rfl
@[simp] private theorem mark_cons_m2 (q : List Sym) : mark (Sym.m2 :: q) = some .m2 := rfl
@[simp] private theorem mark_cons_mz (q : List Sym) : mark (Sym.mz :: q) = some .mz := rfl

/-- The queue `w a^x d b^y m` of a row. -/
private def rowQ (x y : ℕ) (m : Sym) : List Sym :=
  Sym.w :: (List.replicate x Sym.a ++ Sym.d :: List.replicate y Sym.b ++ [m])

private def reps (n : ℕ) (l : List Bool) : List Bool := (List.replicate n l).flatten

private def rot1Out (ch : Ev → List Bool) (y : ℕ) (cs : List Bool) : List Bool :=
  ch .r1w ++ cs.flatMap (fun c => ch (.r1a c)) ++ ch .r1d ++ reps y (ch .r1b) ++ ch .r1m

private def rot2Out (ch : Ev → List Bool) (x y : ℕ) (last : Bool) : List Bool :=
  ch .r2w ++ reps x (ch .r2a) ++ ch .r2d ++ reps y (ch .r2b) ++ ch (.r2m last)

private def zOut (ch : Ev → List Bool) (y : ℕ) : List Bool :=
  ch .zw ++ ch .zd ++ reps y (ch .zb) ++ ch .zend

private theorem wrot1 (ch : Ev → List Bool) (y : ℕ) (cs rest : List Bool) (o : List Bool) :
    (wstep ch)^[cs.length + y + 3] (rowQ cs.length y .m1, cs ++ rest, o) =
      (rowQ cs.length y .m2, rest, o ++ rot1Out ch y cs) := by
  rw [show cs.length + y + 3 = 1 + (y + (1 + (cs.length + 1))) by omega]
  simp only [Function.iterate_add_apply, Function.iterate_one]
  have h1 : wstep ch (rowQ cs.length y .m1, cs ++ rest, o) =
      (List.replicate cs.length Sym.a ++ (Sym.d :: List.replicate y Sym.b ++ [Sym.m1, Sym.w]),
        cs ++ rest, o ++ ch .r1w) := by
    have hm : mark (List.replicate cs.length Sym.a ++ Sym.d :: List.replicate y Sym.b ++ [Sym.m1])
        = some .m1 := by
      simp
    simp [rowQ, wstep, emit, cellEv]
  rw [h1, wpops ch _ (by simp)]
  have h3 : wstep ch (Sym.d :: List.replicate y Sym.b ++ [Sym.m1, Sym.w] ++
        List.replicate cs.length Sym.a, rest,
        o ++ ch .r1w ++ cs.flatMap fun c => ch (.r1a c)) =
      (List.replicate y Sym.b ++ ([Sym.m1, Sym.w] ++ List.replicate cs.length Sym.a ++ [Sym.d]),
        rest, o ++ ch .r1w ++ (cs.flatMap fun c => ch (.r1a c)) ++ ch .r1d) := by
    have hm : mark (List.replicate y Sym.b ++ [Sym.m1, Sym.w] ++ List.replicate cs.length Sym.a)
        = some .m1 := by
      simp
    simp [wstep, emit, cellEv]
  rw [h3, wcells ch .b rfl (some .m1) (fun q bs o h => by simp [wstep, h]) y _
    (by simp) (by simp)]
  simp [wstep, rowQ, rot1Out, reps, emit, cellEv]

private theorem wcellsA (ch : Ev → List Bool) (n : ℕ) (T : List Sym) (hT : mark T = some .m2)
    (bs : List Bool) (o : List Bool) :
    (wstep ch)^[n] (List.replicate n Sym.a ++ T, bs, o) =
      (T ++ List.replicate n Sym.a, bs, o ++ reps n (ch .r2a)) := by
  rw [wcells ch .a rfl (some .m2) (fun q bs o h => by simp [wstep, h]) n T hT (by simp)]
  rfl

private theorem wrot2_mid (ch : Ev → List Bool) (x y : ℕ) (bs : List Bool)
    (o : List Bool) :
    (wstep ch)^[x + y + 2] (rowQ x y .m2, bs, o) =
      (Sym.m2 :: Sym.w :: (List.replicate x Sym.a ++ Sym.d :: List.replicate y Sym.b), bs,
        o ++ ch .r2w ++ reps x (ch .r2a) ++ ch .r2d ++ reps y (ch .r2b)) := by
  rw [show x + y + 2 = y + (1 + (x + 1)) by omega]
  simp only [Function.iterate_add_apply, Function.iterate_one]
  have h1 : wstep ch (rowQ x y .m2, bs, o) =
      (List.replicate x Sym.a ++ (Sym.d :: List.replicate y Sym.b ++ [Sym.m2, Sym.w]),
        bs, o ++ ch .r2w) := by
    have hm : mark (List.replicate x Sym.a ++ Sym.d :: List.replicate y Sym.b ++ [Sym.m2])
        = some .m2 := by
      simp
    simp [rowQ, wstep, emit, cellEv]
  rw [h1, wcellsA ch x _ (by simp)]
  have h3 : wstep ch (Sym.d :: List.replicate y Sym.b ++ [Sym.m2, Sym.w] ++
        List.replicate x Sym.a, bs, o ++ ch .r2w ++ reps x (ch .r2a)) =
      (List.replicate y Sym.b ++ ([Sym.m2, Sym.w] ++ List.replicate x Sym.a ++ [Sym.d]),
        bs, o ++ ch .r2w ++ reps x (ch .r2a) ++ ch .r2d) := by
    have hm : mark (List.replicate y Sym.b ++ [Sym.m2, Sym.w] ++ List.replicate x Sym.a)
        = some .m2 := by
      simp
    simp [wstep, emit, cellEv]
  rw [h3, wcells ch .b rfl (some .m2) (fun q bs o h => by simp [wstep, h]) y _
    (by simp) (by simp)]
  simp [reps, emit, cellEv]

private theorem wrot2_succ (ch : Ev → List Bool) (x y : ℕ) (bs : List Bool)
    (o : List Bool) :
    (wstep ch)^[x + 1 + y + 3] (rowQ (x + 1) y .m2, bs, o) =
      (rowQ x (y + 1) .m1, bs, o ++ rot2Out ch (x + 1) y false) := by
  rw [show x + 1 + y + 3 = 1 + (x + 1 + y + 2) by omega, Function.iterate_add_apply,
    wrot2_mid, List.replicate_succ]
  simp only [List.cons_append, Function.iterate_one, wstep]
  simp [rowQ, rot2Out, List.replicate_succ']

private theorem wrot2_zero (ch : Ev → List Bool) (y : ℕ) (bs : List Bool)
    (o : List Bool) :
    (wstep ch)^[0 + y + 3] (rowQ 0 y .m2, bs, o) =
      (Sym.w :: Sym.d :: List.replicate y Sym.b ++ [Sym.mz], bs,
        o ++ rot2Out ch 0 y true) := by
  rw [show 0 + y + 3 = 1 + (0 + y + 2) by omega, Function.iterate_add_apply, wrot2_mid]
  simp [wstep, rot2Out]

private theorem wrotz (ch : Ev → List Bool) (y : ℕ) (o : List Bool) :
    (wstep ch)^[y + 3] (Sym.w :: Sym.d :: List.replicate y Sym.b ++ [Sym.mz], [], o) =
      (Sym.w :: Sym.d :: List.replicate y Sym.b, [], o ++ zOut ch y) := by
  rw [show y + 3 = 1 + (y + 2) by omega]
  simp only [Function.iterate_add_apply,
    show y + 2 = y + 1 + 1 by omega, Function.iterate_succ_apply]
  have h1 : wstep ch (Sym.w :: Sym.d :: List.replicate y Sym.b ++ [Sym.mz], [], o) =
      (Sym.d :: List.replicate y Sym.b ++ [Sym.mz, Sym.w], [], o ++ ch .zw) := by
    simp [wstep, emit, cellEv]
  have h2 : wstep ch (Sym.d :: List.replicate y Sym.b ++ [Sym.mz, Sym.w], [],
        o ++ ch .zw) =
      (List.replicate y Sym.b ++ [Sym.mz, Sym.w, Sym.d], [], o ++ ch .zw ++ ch .zd) := by
    simp [wstep, emit, cellEv]
  rw [h1, h2, wcells ch .b rfl (some .mz) (fun q bs o h => by simp [wstep, h]) y _
    (by simp) (by simp)]
  simp [wstep, zOut, reps, emit, cellEv]

/-- Without a marker, passes only rotate the queue. -/
private theorem witer_free (ch : Ev → List Bool) (n : ℕ) (q : List Sym) (hq : mark q = none)
    (bs : List Bool) (o : List Bool) :
    ∃ q', (wstep ch)^[n] (q, bs, o) = (q', bs, o) := by
  induction n generalizing q with
  | zero => exact ⟨q, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases q with
    | nil => exact ih [] rfl
    | cons s q =>
      have hq' : mark (q ++ [s]) = none := by
        cases s <;> simp_all [mark, Sym.isMark, mark_append_none]
      cases s <;> simp_all [mark, Sym.isMark, wstep, emit, cellEv]

private def need : ℕ → ℕ
  | 0 => 0
  | x + 1 => x + 1 + need x

private def rowsOut (ch : Ev → List Bool) : ℕ → ℕ → List Bool → List Bool
  | 0, y, _ => rot1Out ch y [] ++ rot2Out ch 0 y true ++ zOut ch y
  | x + 1, y, bs => rot1Out ch y (bs.take (x + 1)) ++ rot2Out ch (x + 1) y false ++
      rowsOut ch x (y + 1) (bs.drop (x + 1))

private def rowsPasses : ℕ → ℕ → ℕ
  | 0, y => (y + 3) + ((0 + y + 3) + (0 + y + 3))
  | x + 1, y => rowsPasses x (y + 1) + ((x + 1 + y + 3) + (x + 1 + y + 3))

private theorem wrun (ch : Ev → List Bool) (x y : ℕ) (bs : List Bool) (hbs : bs.length = need x)
    (o : List Bool) :
    ∃ q, mark q = none ∧ (wstep ch)^[rowsPasses x y] (rowQ x y .m1, bs, o) =
      (q, [], o ++ rowsOut ch x y bs) := by
  induction x generalizing y bs o with
  | zero =>
    rw [need, List.length_eq_zero_iff] at hbs
    subst hbs
    have h1 := wrot1 ch y [] [] o
    simp only [List.length_nil, List.nil_append] at h1
    refine ⟨Sym.w :: Sym.d :: List.replicate y Sym.b, by simp, ?_⟩
    rw [rowsPasses, Function.iterate_add_apply (f := wstep ch) (m := y + 3),
      Function.iterate_add_apply (f := wstep ch) (m := 0 + y + 3), h1, wrot2_zero,
      wrotz, rowsOut]
    simp
  | succ x ih =>
    have hlen : (bs.take (x + 1)).length = x + 1 := by
      rw [List.length_take, hbs, need]; omega
    have h1 := wrot1 ch y (bs.take (x + 1)) (bs.drop (x + 1)) o
    rw [List.take_append_drop, hlen] at h1
    obtain ⟨q, hq, h⟩ := ih (y + 1) (bs.drop (x + 1)) (by rw [List.length_drop, hbs, need]; omega)
      (o ++ rot1Out ch y (bs.take (x + 1)) ++ rot2Out ch (x + 1) y false)
    refine ⟨q, hq, ?_⟩
    rw [rowsPasses, Function.iterate_add_apply (f := wstep ch) (m := rowsPasses x (y + 1)),
      Function.iterate_add_apply (f := wstep ch) (m := x + 1 + y + 3), h1, wrot2_succ, h, rowsOut]
    simp

/-! ### Starting and reading the machines on a graph instance

A graph instance is `1^k 0 1^N 0 bits` (`Cslib.Complexity.Karp.encodeKG`). -/

/-- The first queue: `w a^(N-1) d m1` when `N ≥ 1`, and `w mz` when `N = 0`. -/
private def q0 : ℕ → List Sym
  | 0 => [Sym.w, Sym.mz]
  | n + 1 => rowQ n 0 .m1

inductive IQ | k | ns | np | bt
  deriving DecidableEq

instance IQ.instFintype : Fintype IQ where
  elems := ⟨↑[IQ.k, .ns, .np, .bt], by decide⟩
  complete := fun x => by cases x <;> decide

private def iraw : IQ → Bool → IQ × List Bool
  | .k, true => (.k, [])
  | .k, false => (.ns, Sym.w.code)
  | .ns, true => (.np, [])
  | .ns, false => (.bt, Sym.mz.code ++ [true, true, true])
  | .np, true => (.np, Sym.a.code)
  | .np, false => (.bt, Sym.d.code ++ Sym.m1.code ++ [true, true, true])
  | .bt, c => (.bt, [true, c])

private def ifin (o : List Bool) : IQ → List Bool
  | .bt => false :: o
  | _ => []

private theorem iscan_bits (o bs : List Bool) :
    scan iraw (ifin o) .bt bs = esc bs ++ false :: o := by
  induction bs with
  | nil => rfl
  | cons c bs ih => simp [scan, iraw, ih, esc]

private theorem iscan_np (o : List Bool) (n : ℕ) (bs : List Bool) :
    scan iraw (ifin o) .np (List.replicate n true ++ false :: bs) =
      (List.replicate n Sym.a).flatMap Sym.code ++ Sym.d.code ++ Sym.m1.code ++
        [true, true, true] ++ esc bs ++ false :: o := by
  induction n with
  | zero => simp [scan, iraw, iscan_bits]
  | succ n ih => simp [List.replicate_succ, scan, iraw, ih]

private theorem iscan_encodeKG (o : List Bool) (k n : ℕ) (bs : List Bool) :
    scan iraw (ifin o) .k (Cslib.Complexity.Karp.encodeKG k n bs) = flat (q0 n, bs, o) := by
  have hk : ∀ k (r : List Bool), scan iraw (ifin o) .k (List.replicate k true ++ r) =
      scan iraw (ifin o) .k r := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, iraw, ih]
  rw [Cslib.Complexity.Karp.encodeKG, hk]
  cases n with
  | zero => simp [scan, iraw, iscan_bits, flat, q0]
  | succ n =>
    simp only [scan, iraw, List.replicate_succ, List.cons_append, List.nil_append]
    rw [iscan_np]
    simp [flat, q0, rowQ]

inductive XQ | c0 | c1 (x : Bool) | c2 (x y : Bool) | b0 | b1 | o
  deriving Fintype

private def xraw : XQ → Bool → XQ × List Bool
  | .c0, x => (.c1 x, [])
  | .c1 x, y => (.c2 x y, [])
  | .c2 x y, z => (if x && y && z then .b0 else .c0, [])
  | .b0, true => (.b1, [])
  | .b0, false => (.o, [])
  | .b1, _ => (.b0, [])
  | .o, x => (.o, [x])

private theorem xscan_flat (q : List Sym) (bs : List Bool) (o : List Bool) :
    scan xraw (fun _ => []) .c0 (flat (q, bs, o)) = o := by
  have ho : ∀ l, scan xraw (fun _ => []) .o l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [scan, xraw, ih]
  have hb : scan xraw (fun _ => []) .b0 (esc bs ++ false :: o) = o := by
    induction bs with
    | nil => simp [esc, scan, xraw, ho]
    | cons c bs ih => simpa [esc, scan, xraw] using ih
  have hq : ∀ q : List Sym, scan xraw (fun _ => []) .c0
      (q.flatMap Sym.code ++ true :: true :: true :: (esc bs ++ false :: o)) = o := by
    intro q
    induction q with
    | nil => simpa [scan, xraw] using hb
    | cons s q ih => cases s <;> simpa [scan, xraw, Sym.code] using ih
  simpa [flat] using hq q

/-- States of the scan that starts the counter: it copies the first (`left`) or the second unary
number of a graph instance as units, with the counter value `0` or `1`. -/
inductive KQ | skip | run | stop
  deriving DecidableEq

instance KQ.instFintype : Fintype KQ where
  elems := ⟨↑[KQ.skip, .run, .stop], by decide⟩
  complete := fun x => by cases x <;> decide

private def kraw (left : Bool) : KQ → Bool → KQ × List Bool
  | .skip, true => (.skip, [])
  | .skip, false => (.run, [])
  | .run, true => (.run, [true, true])
  | .run, false => (.stop, if left then [false] else [false, true])
  | .stop, _ => (.stop, [])

private theorem kscan_run (left : Bool) (n : ℕ) (r : List Bool) :
    scan (kraw left) (fun _ => []) .run (List.replicate n true ++ false :: r) =
      delimit (List.replicate n true) ++ (if left then [] else [true]) := by
  have hs : ∀ r, scan (kraw left) (fun _ => []) .stop r = [] := by
    intro r
    induction r with
    | nil => rfl
    | cons x r ih => simp [scan, kraw, ih]
  induction n with
  | zero => cases left <;> simp [scan, kraw, hs, delimit]
  | succ n ih => simp [List.replicate_succ, scan, kraw, ih, delimit]

private theorem kscan_left (k n : ℕ) (bs : List Bool) :
    scan (kraw true) (fun _ => []) .run (Cslib.Complexity.Karp.encodeKG k n bs) =
      delimit (List.replicate k true) ++ Computability.encodeNat 0 := by
  rw [Cslib.Complexity.Karp.encodeKG, kscan_run]
  rfl

private theorem kscan_right (k n : ℕ) (bs : List Bool) :
    scan (kraw false) (fun _ => []) .skip (Cslib.Complexity.Karp.encodeKG k n bs) =
      delimit (List.replicate n true) ++ Computability.encodeNat 1 := by
  have hk : ∀ k (r : List Bool), scan (kraw false) (fun _ => []) .skip
      (List.replicate k true ++ false :: r) = scan (kraw false) (fun _ => []) .run r := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, kraw, ih]
  rw [Cslib.Complexity.Karp.encodeKG, hk, kscan_run]
  rfl

/-- The step of the scan that turns the code `c` of `k` into `delimit (delimit c) ++ [true]`, the
code of the goal `((k, 0), 1)`. -/
private def graw (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, true, true, b])

private theorem gscan (c : List Bool) :
    scan graw (fun _ => [true, false, false, true]) () c = delimit (delimit c) ++ [true] := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [scan, graw, ih, delimit]

/-! ### The pieces of the output -/

private theorem witer_flat (ch : Ev → List Bool) (t : ℕ) (st : St) :
    (scan wraw (wfin ch) (.fr .e0))^[t] (flat st) = flat ((wstep ch)^[t] st) := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, scan_flat, ih, Function.iterate_succ_apply]

/-- The output of a walker run with table `ch` and initial output `o0` on a bit string. -/
private def walkPiece (ch : Ev → List Bool) (o0 x : List Bool) : List Bool :=
  scan xraw (fun _ => []) .c0 ((scan wraw (wfin ch) (.fr .e0))^[3 *
    (scan iraw (ifin o0) .k x).length + 1] (scan iraw (ifin o0) .k x))

private theorem isPolyTime_walkPiece (ch : Ev → List Bool) (o0 : List Bool) (C : ℕ)
    (hC : ∀ e, (ch e).length ≤ C) : IsPolyTime (walkPiece ch o0) :=
  isPolyTime_iter (polyScan iraw (ifin o0) .k) (polyScan xraw _ .c0) wraw (wfin ch) (.fr .e0)
    (C + 6) (wscan_length ch C hC)

private theorem two_mul_need (x : ℕ) : 2 * need x = x * (x + 1) := by
  induction x with
  | zero => rfl
  | succ x ih => rw [need, Nat.mul_add, ih]; ring

private theorem need_eq (x : ℕ) : need x = (Cslib.Complexity.Karp.pairs (x + 1)).length := by
  have h1 := two_mul_need x
  have h2 := Cslib.Complexity.Karp.two_mul_length_pairs (x + 1)
  simp only [Nat.add_sub_cancel] at h2
  rw [Nat.mul_comm (x + 1) x] at h2
  omega

private theorem rowsPasses_le (x y : ℕ) :
    rowsPasses x y ≤ (x + 1) * (2 * (x + y) + 8) + 3 * (x + y) + 9 := by
  induction x generalizing y with
  | zero => simp [rowsPasses]; omega
  | succ x ih =>
    have := ih (y + 1)
    simp only [rowsPasses]
    nlinarith

private theorem length_flat (q : List Sym) (bs : List Bool) (o : List Bool) :
    (flat (q, bs, o)).length = 3 * q.length + 3 + 2 * bs.length + 1 + o.length := by
  have hq : (q.flatMap Sym.code).length = 3 * q.length := by
    induction q with
    | nil => rfl
    | cons s q ih => cases s <;> simp [Sym.code, ih] <;> omega
  have hb : (esc bs).length = 2 * bs.length := by
    induction bs with
    | nil => rfl
    | cons c bs ih => simp [esc] at ih ⊢; omega
  simp [flat, hq, hb]
  omega

private theorem walkPiece_succ (ch : Ev → List Bool) (o0 : List Bool) (k m : ℕ)
    (bs : List Bool) (hbs : bs.length = need m) :
    walkPiece ch o0 (Cslib.Complexity.Karp.encodeKG k (m + 1) bs) = o0 ++ rowsOut ch m 0 bs := by
  unfold walkPiece
  rw [iscan_encodeKG, witer_flat]
  obtain ⟨q, hq, hrun⟩ := wrun ch m 0 bs hbs o0
  have hle : rowsPasses m 0 ≤ 3 * (flat (q0 (m + 1), bs, o0)).length + 1 := by
    have h1 := rowsPasses_le m 0
    have h2 := two_mul_need m
    rw [length_flat]
    simp only [q0, rowQ, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil] at *
    nlinarith
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  rw [ht, Nat.add_comm, Function.iterate_add_apply]
  simp only [q0] at hrun ⊢
  rw [hrun]
  obtain ⟨q', hq'⟩ := witer_free ch t q hq [] (o0 ++ rowsOut ch m 0 bs)
  rw [hq', xscan_flat]

private theorem walkPiece_zero (ch : Ev → List Bool) (o0 : List Bool) (k : ℕ) :
    walkPiece ch o0 (Cslib.Complexity.Karp.encodeKG k 0 []) = o0 ++ ch .zw ++ ch .zend := by
  unfold walkPiece
  rw [iscan_encodeKG, witer_flat]
  have h2 : (wstep ch)^[2] (q0 0, [], o0) = ([Sym.w], [], o0 ++ ch .zw ++ ch .zend) := by
    simp [q0, wstep, emit, cellEv]
  have hle : 2 ≤ 3 * (flat (q0 0, [], o0)).length + 1 := by
    rw [length_flat]; simp [q0]; omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  rw [ht, Nat.add_comm, Function.iterate_add_apply, h2]
  obtain ⟨q', hq'⟩ := witer_free ch t [Sym.w] rfl [] (o0 ++ ch .zw ++ ch .zend)
  rw [hq', xscan_flat]

/-- The binary code of the first (`left`) or of the second unary number of a graph instance,
plus one for the second. -/
private def cntPiece (left : Bool) (x : List Bool) : List Bool :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.field false true
    ((scan craw cfin .s0)^[3 * (scan (kraw left) (fun _ => []) (if left then .run else .skip)
      x).length + 1] (scan (kraw left) (fun _ => []) (if left then .run else .skip) x))

private theorem isPolyTime_cntPiece (left : Bool) : IsPolyTime (cntPiece left) :=
  isPolyTime_iter (polyScan _ _ _) (Cslib.Complexity.PolynomialEncoding.StreamScan.polyField _ _)
    craw cfin .s0 1 cscan_length

private theorem cntPiece_left (k n : ℕ) (bs : List Bool) :
    cntPiece true (Cslib.Complexity.Karp.encodeKG k n bs) = Computability.encodeNat k := by
  unfold cntPiece
  simp only [↓reduceIte]
  rw [kscan_left, cscan_iter k 0 _ (List.length_replicate) _ (by
    simp only [List.length_append, length_delimit, List.length_replicate]; omega),
    Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit]
  simp

private theorem cntPiece_right (k n : ℕ) (bs : List Bool) :
    cntPiece false (Cslib.Complexity.Karp.encodeKG k n bs) = Computability.encodeNat (n + 1) := by
  unfold cntPiece
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [kscan_right, cscan_iter n 1 _ (List.length_replicate) _ (by
    simp only [List.length_append, length_delimit, List.length_replicate]; omega),
    Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit]
  simp [Nat.add_comm]

/-! ### The instance and its code -/

open QuadraticProgramming (RatCode ratVal)
open Cslib.Complexity.DenseSAT.Converter (delimit_eq)

private def zeroR : RatCode := ((0, 0), 1)

private def natR (a : ℕ) : RatCode := ((a, 0), 1)

private def val (c : Bool) : RatCode := if c then zeroR else natR 3

/-- A utility row of agent 1: `0` for `ω`, one cell for each bit of `cs` (`0` for an edge, `3`
otherwise), `2` for the type's own outcome, and `y` zeros. -/
private def uRow (y : ℕ) (cs : List Bool) : List RatCode :=
  zeroR :: (cs.map val ++ natR 2 :: List.replicate y zeroR)

/-- Agent 1's utility rows for the vertices `y, ..., x + y` of a graph on `x + y + 1` vertices,
read from the pair bits `bs` of these rows, followed by the row of the extra type. -/
private def uRows : ℕ → ℕ → List Bool → List (List RatCode)
  | 0, y, _ => [uRow y [], List.replicate (y + 2) zeroR]
  | x + 1, y, bs => uRow y (bs.take (x + 1)) :: uRows x (y + 1) (bs.drop (x + 1))

/-- The objective row of vertex `y` of a graph on `x + y + 1` vertices: `2^(x + 1)` at its own
outcome and `0` elsewhere. -/
private def oRow (x y : ℕ) : List (List RatCode) :=
  [zeroR :: (List.replicate x zeroR ++ natR (2 ^ (x + 1)) :: List.replicate y zeroR)]

/-- The objective rows, in the order of `uRows`. -/
private def oRows : ℕ → ℕ → List (List (List RatCode))
  | 0, y => [oRow 0 y, [List.replicate (y + 2) zeroR]]
  | x + 1, y => oRow (x + 1) y :: oRows x (y + 1)

/-- Agent 1's prior, in the order of `uRows`. -/
private def pRows : ℕ → ℕ → List (ℕ × ℕ)
  | 0, y => [(1, 2 ^ 1), (1, 2 ^ (y + 1))]
  | x + 1, y => (1, 2 ^ (x + 2)) :: pRows x (y + 1)

/-- The instance of a graph on `n` vertices with pair bits `bs` and clique size `k`. -/
private def inst (k : ℕ) : ℕ → List Bool → DeterministicMechanismDesignDominantStrategiesInstance
  | 0, _ => (1, ([(1, 1)], [[zeroR]]), ([(1, 1)], [[zeroR]]), [[[zeroR]]], ((k, 0), 1))
  | m + 1, bs => (m + 2, (pRows m 0, uRows m 0 bs), ([(1, 1)], [List.replicate (m + 2) zeroR]),
      oRows m 0, ((k, 0), 1))

private def cellU (r : RatCode) : List Bool := (delimit (bitEncode r)).flatMap fun b => [true, b]

private def cellO (r : RatCode) : List Bool :=
  (delimit (bitEncode r)).flatMap fun b => [true, true, true, b]

private def dO : List Bool :=
  [true, true, true, true, true, true, true, false].flatMap fun b => [true, true, true, b]

private def sO : List Bool :=
  (([true, true, true, true, true, false, false, true].flatMap fun b => [true, b]) ++
    [false]).flatMap fun b => [true, true, true, b]

private def chU : Ev → List Bool
  | .r1w | .r1b | .zw | .zd | .zb => cellU zeroR
  | .r1a c => cellU (val c)
  | .r1d => cellU (natR 2)
  | .r1m | .zend => [false]
  | _ => []

private def chO : Ev → List Bool
  | .r1w | .r1a _ | .r2b | .zw | .zd | .zb => cellO zeroR
  | .r2a => dO
  | .r2d => dO ++ sO
  | .r2m _ | .zend => [true, false, false]
  | _ => []

private def chP : Ev → List Bool
  | .r1w | .zw => [true, true, true, true, true, false]
  | .r1a _ | .r1d | .zd | .zb => [true, false]
  | .r2m _ | .zend => [true, true, false]
  | _ => []

private def chA : Ev → List Bool
  | .zw | .zd | .zb => cellU zeroR
  | .zend => [false]
  | _ => []

private theorem flatMap_replicate {α : Type} (n : ℕ) (a : α) (f : α → List Bool) :
    (List.replicate n a).flatMap f = reps n (f a) :=
  List.flatMap_replicate

private theorem reps_succ (n : ℕ) (l : List Bool) : reps (n + 1) l = l ++ reps n l := by
  simp [reps, List.replicate_succ]

private theorem reps_nil (n : ℕ) : reps n [] = [] :=
  List.flatten_replicate_nil

private theorem bitEncode_cells (cells : List RatCode) :
    bitEncode cells = cells.flatMap fun r => delimit (bitEncode r) := go cells
where
  go {α : Type} [BitstringEncoding α] (l : List α) :
      bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
    change ((l.map bitEncode).map delimit).flatten = _
    simp [List.flatMap_def, Function.comp_def]

private theorem bitEncode_row (row : List RatCode) :
    delimit (bitEncode row) = row.flatMap cellU ++ [false] := by
  rw [delimit_eq, bitEncode_cells, List.flatMap_assoc]
  rfl

private theorem bitEncode_rows (rows : List (List RatCode)) :
    bitEncode rows = rows.flatMap fun row => row.flatMap cellU ++ [false] := by
  rw [bitEncode_cells.go]
  induction rows with
  | nil => rfl
  | cons row rows ih => rw [List.flatMap_cons, List.flatMap_cons, bitEncode_row, ih]

private theorem bitEncode_oRow (cells : List RatCode) :
    delimit (bitEncode [cells]) = cells.flatMap cellO ++ [true, false, false] := by
  change delimit (delimit (bitEncode cells) ++ []) = _
  rw [List.append_nil, delimit_eq, delimit_eq, bitEncode_cells]
  have d2 : ∀ l : List Bool, (l.flatMap fun b => [true, b]).flatMap (fun b => [true, b]) =
      l.flatMap fun b => [true, true, true, b] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih]
  have h : ∀ l : List RatCode, ((l.flatMap fun a => delimit (bitEncode a)).flatMap
      fun b => [true, b]).flatMap (fun b => [true, b]) = l.flatMap cellO := by
    intro l
    rw [d2, List.flatMap_assoc]
    rfl
  simp only [List.flatMap_append, h]
  simp

private theorem rowsOut_chU (x y : ℕ) (bs : List Bool) :
    rowsOut chU x y bs = bitEncode (uRows x y bs) := by
  induction x generalizing y bs with
  | zero =>
    simp [rowsOut, uRows, bitEncode_rows, rot1Out, rot2Out, zOut, chU, uRow,
      flatMap_replicate, reps, List.replicate_succ]
  | succ x ih =>
    rw [rowsOut, uRows, ih]
    have h : ∀ l : List Bool, List.flatMap (fun c => cellU (val c)) l =
        List.flatMap cellU (l.map val) := by
      intro l; rw [List.flatMap_map]
    simp [bitEncode_rows, rot1Out, rot2Out, chU, uRow, reps_nil, flatMap_replicate, h]

private theorem bitEncode_natR (a : ℕ) :
    bitEncode (natR a) = delimit (delimit (Computability.encodeNat a)) ++ [true] := by
  change delimit (delimit (bitEncode a) ++ bitEncode (0 : ℕ)) ++ bitEncode (1 : ℕ) = _
  have h0 : Computability.encodeNat 0 = [] := by decide
  have h1 : Computability.encodeNat 1 = [true] := by decide
  simp only [BinaryNatEncoding.bitEncode_nat, h0, h1, List.append_nil]

private theorem cellO_pow (j : ℕ) : cellO (natR (2 ^ j)) = reps j dO ++ sO := by
  rw [cellO, bitEncode_natR, Cslib.Complexity.Karp.Emit3.encodeNat_two_pow]
  simp only [delimit_eq, List.flatMap_append, flatMap_replicate]
  have hr : ∀ (n : ℕ) (l : List Bool) (f : Bool → List Bool),
      (reps n l).flatMap f = reps n (l.flatMap f) := by
    intro n l f
    induction n with
    | zero => rfl
    | succ n ih => rw [reps_succ, List.flatMap_append, ih, reps_succ]
  simp only [hr]
  simp [dO, sO]

private theorem flatMap_const {α : Type} (l : List α) (c : List Bool) :
    l.flatMap (fun _ => c) = reps l.length c := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [reps, List.replicate_succ, ih]

private theorem reps_succ' (n : ℕ) (l : List Bool) : reps (n + 1) l = reps n l ++ l := by
  simp [reps, List.replicate_succ']

private theorem bitEncode_oRows_cons (r : List (List RatCode)) (rs : List (List (List RatCode))) :
    bitEncode (r :: rs) = delimit (bitEncode r) ++ bitEncode rs := rfl

private theorem rowsOut_chO (x y : ℕ) (bs : List Bool) (hbs : bs.length = need x) :
    rowsOut chO x y bs = bitEncode (oRows x y) := by
  induction x generalizing y bs with
  | zero =>
    have h := cellO_pow 1
    simp only [reps, List.replicate_one, List.flatten_singleton, pow_one] at h
    have hnil : bitEncode ([] : List (List (List RatCode))) = [] := rfl
    simp [rowsOut, oRows, oRow, rot1Out, rot2Out, zOut, chO, bitEncode_oRows_cons, bitEncode_oRow,
      flatMap_replicate, h, reps, List.replicate_succ, hnil]
  | succ x ih =>
    have hlen : (bs.take (x + 1)).length = x + 1 := by
      rw [List.length_take, hbs, need]; omega
    rw [rowsOut, oRows, bitEncode_oRows_cons, ← ih (y + 1) (bs.drop (x + 1))
      (by rw [List.length_drop, hbs, need]; omega)]
    simp only [rot1Out, rot2Out, chO, flatMap_const, hlen, reps_nil, oRow, bitEncode_oRow,
      List.flatMap_cons, List.flatMap_append, flatMap_replicate, cellO_pow,
      show x + 1 + 1 = x + 2 by omega, reps_succ' (x + 1) dO]
    simp

private theorem priorCode (j : ℕ) :
    delimit (bitEncode ((1, 2 ^ j) : ℕ × ℕ)) =
      [true, true, true, true, true, false] ++ reps j [true, false] ++ [true, true, false] := by
  change delimit (delimit (bitEncode (1 : ℕ)) ++ bitEncode (2 ^ j)) = _
  have h1 : Computability.encodeNat 1 = [true] := by decide
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat, h1,
    Cslib.Complexity.Karp.Emit3.encodeNat_two_pow]
  simp [delimit_eq, flatMap_replicate]

private theorem bitEncode_pRows_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    bitEncode (p :: ps) = delimit (bitEncode p) ++ bitEncode ps := rfl

private theorem rowsOut_chP (x y : ℕ) (bs : List Bool) (hbs : bs.length = need x) :
    rowsOut chP x y bs = bitEncode (pRows x y) := by
  induction x generalizing y bs with
  | zero =>
    simp [rowsOut, pRows, rot1Out, rot2Out, zOut, chP, bitEncode_pRows_cons, priorCode,
      reps, List.replicate_succ]
    rfl
  | succ x ih =>
    have hlen : (bs.take (x + 1)).length = x + 1 := by
      rw [List.length_take, hbs, need]; omega
    rw [rowsOut, pRows, bitEncode_pRows_cons, ← ih (y + 1) (bs.drop (x + 1))
      (by rw [List.length_drop, hbs, need]; omega), priorCode]
    simp only [rot1Out, rot2Out, chP, flatMap_const, hlen, reps_nil,
      show x + 2 = x + 1 + 1 by omega, reps_succ' (x + 1)]
    simp

private theorem rowsOut_chA (x y : ℕ) (bs : List Bool) :
    rowsOut chA x y bs = bitEncode [List.replicate (x + y + 2) zeroR] := by
  induction x generalizing y bs with
  | zero =>
    rw [bitEncode_rows]
    simp [rowsOut, rot1Out, rot2Out, zOut, chA, flatMap_replicate,
      reps, List.replicate_succ]
  | succ x ih =>
    rw [rowsOut, ih]
    simp [rot1Out, rot2Out, chA, reps_nil, flatMap_const, show x + (y + 1) = x + 1 + y by omega]

/-! ### The reduction from CLIQUE -/

private def a2pre : List Bool := delimit (bitEncode ([(1, 1)] : List (ℕ × ℕ)))

/-- The map from graph instances to codes of mechanism design instances. -/
private def reduceKG (x : List Bool) : List Bool :=
  delimit (cntPiece false x) ++
    (delimit (delimit (walkPiece chP [] x) ++ walkPiece chU [] x) ++
      (delimit (walkPiece chA a2pre x) ++
        (delimit (walkPiece chO [] x) ++
          scan graw (fun _ => [true, false, false, true]) () (cntPiece true x))))

private theorem isPolyTime_walk (ch : Ev → List Bool) (o0 : List Bool) :
    IsPolyTime (walkPiece ch o0) :=
  isPolyTime_walkPiece ch o0 (Finset.univ.sup fun e => (ch e).length)
    (fun e => Finset.le_sup (f := fun e => (ch e).length) (Finset.mem_univ e))

private theorem isPolyTime_reduceKG : IsPolyTime reduceKG := by
  have hd {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime (fun x => delimit (f x)) := hf.comp
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hG : IsPolyTime (fun x => scan graw (fun _ => [true, false, false, true]) ()
      (cntPiece true x)) := (isPolyTime_cntPiece true).comp (polyScan _ _ _)
  open Cslib.Complexity.PolynomialEncoding.StreamScan in
  exact polyAppend (hd (isPolyTime_cntPiece false))
    (polyAppend (hd (polyAppend (hd (isPolyTime_walk chP [])) (isPolyTime_walk chU [])))
      (polyAppend (hd (isPolyTime_walk chA a2pre))
        (polyAppend (hd (isPolyTime_walk chO [])) hG)))

private theorem goal_code (k : ℕ) :
    scan graw (fun _ => [true, false, false, true]) () (Computability.encodeNat k) =
      bitEncode ((((k, 0), 1)) : RatCode) := by
  rw [gscan]
  change _ = delimit (delimit (bitEncode k) ++ bitEncode (0 : ℕ)) ++ bitEncode (1 : ℕ)
  have h0 : Computability.encodeNat 0 = [] := by decide
  have h1 : Computability.encodeNat 1 = [true] := by decide
  simp only [BinaryNatEncoding.bitEncode_nat, h0, h1, List.append_nil]

private theorem reduceKG_eq (k n : ℕ) (bs : List Bool)
    (hbs : bs.length = (Cslib.Complexity.Karp.pairs n).length) :
    reduceKG (Cslib.Complexity.Karp.encodeKG k n bs) = bitEncode (inst k n bs) := by
  unfold reduceKG
  rw [cntPiece_left, cntPiece_right, goal_code]
  cases n with
  | zero =>
    have hbs0 : bs = [] := by simpa [Cslib.Complexity.Karp.pairs] using hbs
    subst hbs0
    rw [walkPiece_zero, walkPiece_zero, walkPiece_zero, walkPiece_zero]
    have hP : ([] ++ chP .zw ++ chP .zend) = bitEncode ([(1, 1)] : List (ℕ × ℕ)) := by
      have h := priorCode 0
      simp only [pow_zero, reps, List.replicate_zero, List.flatten_nil, List.append_nil] at h
      change _ = delimit (bitEncode ((1, 1) : ℕ × ℕ)) ++ []
      rw [h]
      rfl
    have hU : ([] ++ chU .zw ++ chU .zend) = bitEncode ([[zeroR]] : List (List RatCode)) := by
      rw [bitEncode_rows]; simp [chU]
    have hA : (a2pre ++ chA .zw ++ chA .zend) =
        bitEncode ((([(1, 1)], [[zeroR]]) : AgentData)) := by
      change _ = delimit (bitEncode ([(1, 1)] : List (ℕ × ℕ))) ++
        bitEncode ([[zeroR]] : List (List RatCode))
      rw [bitEncode_rows]; simp [chA, a2pre]
    have hO : ([] ++ chO .zw ++ chO .zend) =
        bitEncode ([[[zeroR]]] : List (List (List RatCode))) := by
      rw [bitEncode_oRows_cons, bitEncode_oRow]; simp [chO]; rfl
    rw [hP, hU, hA, hO, Nat.zero_add, ← BinaryNatEncoding.bitEncode_nat]
    rfl
  | succ m =>
    have hbs' : bs.length = need m := by rw [hbs, need_eq]
    rw [walkPiece_succ _ _ _ _ _ hbs', walkPiece_succ _ _ _ _ _ hbs', walkPiece_succ _ _ _ _ _ hbs',
      walkPiece_succ _ _ _ _ _ hbs', rowsOut_chP _ _ _ hbs', rowsOut_chU, rowsOut_chA,
      rowsOut_chO _ _ _ hbs']
    rfl

/-! ### Pair bits row by row -/

private theorem idxOf_row0 (n w : ℕ) (hw0 : 0 < w) (hw : w ≤ n) :
    ((List.range n).reverse.map (fun j => (0, j + 1))).idxOf (0, w) = n - w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.idxOf_cons]
    by_cases h : w = n + 1
    · subst h; simp
    · have h' : ((0, n + 1) == (0, w)) = false := by simp; omega
      simp only [h', Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      omega

private theorem idxOf_map_succ (l : List (ℕ × ℕ)) (a b : ℕ) :
    (l.map fun q => (q.1 + 1, q.2 + 1)).idxOf (a + 1, b + 1) = l.idxOf (a, b) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    congr 1

private theorem kgAdj_zero (n : ℕ) (bs : List Bool) (hbs : bs.length = (pairs (n + 1)).length)
    (w : ℕ) (hw0 : 0 < w) (hw : w ≤ n) :
    Cslib.Complexity.Karp.adjBits (n + 1) bs 0 w = bs.getD (n - w) false := by
  have hlt : n - w < bs.length := by
    have := Cslib.Complexity.Karp.length_pairs_succ n
    omega
  rw [Cslib.Complexity.Karp.adjBits_eq_getElem (i := 0) (j := w) hbs hw0 (by omega),
    List.getD_eq_getElem _ _ hlt]
  congr 1
  have hm : ((0 : ℕ), w) ∈ (List.range n).reverse.map (fun j => (0, j + 1)) := by
    simp only [List.mem_map, List.mem_reverse, List.mem_range, Prod.mk.injEq, true_and]
    exact ⟨w - 1, by omega, by omega⟩
  rw [Cslib.Complexity.Karp.KGVerify.pairs_succ, List.idxOf_append_of_mem hm,
    idxOf_row0 n w hw0 hw]

private theorem kgAdj_succ (n : ℕ) (bs : List Bool) (hbs : bs.length = (pairs (n + 1)).length)
    (i j : ℕ) (hij : i < j) (hj : j < n) :
    adjBits (n + 1) bs (i + 1) (j + 1) = adjBits n (bs.drop n) i j := by
  have hd : (bs.drop n).length = (Cslib.Complexity.Karp.pairs n).length := by
    simp [hbs, Cslib.Complexity.Karp.length_pairs_succ]
  rw [Cslib.Complexity.Karp.adjBits_eq_getElem (i := i + 1) (j := j + 1) hbs (by omega) (by omega),
    Cslib.Complexity.Karp.adjBits_eq_getElem hd hij hj,
    List.getElem_drop]
  congr 1
  have hm : ((i + 1 : ℕ), j + 1) ∉ (List.range n).reverse.map (fun j => (0, j + 1)) := by
    simp
  rw [Cslib.Complexity.Karp.KGVerify.pairs_succ, List.idxOf_append_of_notMem hm, List.length_map,
    List.length_reverse, List.length_range, idxOf_map_succ]

/-! ### Reading the instance -/

/-- The utility cells in closed form: outcome `o ≥ 1` is vertex `x + 1 - o`. -/
private def ucell (x : ℕ) (bs : List Bool) (v o : ℕ) : RatCode :=
  if o = 0 then zeroR
  else if v + o < x + 1 then val (Cslib.Complexity.Karp.adjBits (x + 1) bs v (x + 1 - o))
  else if v + o = x + 1 then natR 2 else zeroR

private theorem getD_replicate_zeroR (n j : ℕ) : (List.replicate n zeroR).getD j zeroR = zeroR := by
  by_cases h : j < n
  · exact List.getD_replicate (x := zeroR) h
  · exact List.getD_eq_default _ _ (by simpa using h)

private theorem getD_uRow (y : ℕ) (cs : List Bool) (o : ℕ) :
    (uRow y cs).getD o zeroR =
      if o = 0 then zeroR else if o ≤ cs.length then val (cs.getD (o - 1) false)
      else if o = cs.length + 1 then natR 2 else zeroR := by
  rcases o with _ | o
  · rfl
  simp only [uRow, List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  by_cases h1 : o < cs.length
  · have hm : o < (cs.map val).length := by simpa using h1
    rw [List.getD_append _ _ _ _ hm, List.getD_eq_getElem _ _ hm, List.getElem_map,
      List.getD_eq_getElem _ _ h1]
    simp [show o + 1 ≤ cs.length by omega]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h1)]
    simp only [List.length_map]
    by_cases h2 : o = cs.length
    · subst h2; simp
    · obtain ⟨j, hj⟩ : ∃ j, o - cs.length = j + 1 := ⟨o - cs.length - 1, by omega⟩
      rw [hj, List.getD_cons_succ, getD_replicate_zeroR]
      simp [show ¬ o + 1 ≤ cs.length by omega, show o ≠ cs.length by omega]

private theorem uRows_getD (x y : ℕ) (bs : List Bool) (hbs : bs.length = need x) (v o : ℕ) :
    ((uRows x y bs).getD v []).getD o zeroR = if v ≤ x then ucell x bs v o else zeroR := by
  induction x generalizing y bs v with
  | zero =>
    rcases v with _ | _ | v
    · simp only [uRows, List.getD_cons_zero, getD_uRow, List.length_nil, ucell]
      split_ifs <;> first | rfl | omega
    · simp [uRows]
    · simp [uRows]
  | succ x ih =>
    have hlen : (bs.take (x + 1)).length = x + 1 := by
      rw [List.length_take, hbs, need]; omega
    have hbs2 : bs.length = (Cslib.Complexity.Karp.pairs (x + 1 + 1)).length := by
      rw [hbs, need_eq]
    rcases v with _ | v
    · simp only [uRows, List.getD_cons_zero, getD_uRow, hlen, ucell, Nat.zero_add,
        Nat.zero_le, ↓reduceIte]
      by_cases h0 : o = 0
      · simp [h0]
      by_cases h1 : o ≤ x + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left (by omega),
          kgAdj_zero (x + 1) bs hbs2 (x + 1 + 1 - o) (by omega) (by omega),
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega)]
        congr 3
        omega
      · simp only [h0, h1, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · rw [uRows, List.getD_cons_succ, ih (y + 1) _ (by rw [List.length_drop, hbs, need]; omega) v]
      by_cases hv : v ≤ x
      · rw [ite_eq_left hv, ite_eq_left (by omega)]
        unfold ucell
        by_cases h0 : o = 0
        · simp [h0]
        rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : v + o < x + 1
        · rw [ite_eq_left h1, ite_eq_left (by omega),
            show x + 1 + 1 - o = (x + 1 - o) + 1 by omega,
            kgAdj_succ (x + 1) bs hbs2 v (x + 1 - o) (by omega) (by omega)]
        · simp only [h1, show ¬ (v + 1 + o < x + 1 + 1) by omega, ↓reduceIte,
            show v + 1 + o = x + 1 + 1 ↔ v + o = x + 1 by omega]
      · rw [ite_eq_right hv, ite_eq_right (by omega)]

private theorem oRows_getD (x y v o : ℕ) :
    (((oRows x y).getD v []).getD 0 []).getD o zeroR =
      if v ≤ x ∧ v + o = x + 1 then natR (2 ^ (x + 1 - v)) else zeroR := by
  have hrow : ∀ x y o, (zeroR :: (List.replicate x zeroR ++ natR (2 ^ (x + 1)) ::
      List.replicate y zeroR)).getD o zeroR = if o = x + 1 then natR (2 ^ (x + 1)) else zeroR := by
    intro x y o
    rcases o with _ | o
    · simp
    rw [List.getD_cons_succ]
    by_cases h1 : o < x
    · rw [List.getD_append _ _ _ _ (by simpa using h1), getD_replicate_zeroR,
        ite_eq_right (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by simpa using h1), List.length_replicate]
      by_cases h2 : o = x
      · subst h2; simp
      · obtain ⟨j, hj⟩ : ∃ j, o - x = j + 1 := ⟨o - x - 1, by omega⟩
        rw [hj, List.getD_cons_succ, getD_replicate_zeroR, ite_eq_right (by omega)]
  induction x generalizing y v with
  | zero =>
    rcases v with _ | _ | v
    · simp only [oRows, oRow, List.getD_cons_zero]
      rw [hrow 0 y o]
      simp
    · simp [oRows]
    · simp [oRows]
  | succ x ih =>
    rcases v with _ | v
    · simp only [oRows, oRow, List.getD_cons_zero]
      rw [hrow (x + 1) y o]
      simp
    · rw [oRows, List.getD_cons_succ, ih (y + 1) v]
      by_cases hv : v ≤ x
      · simp only [hv, true_and, show v + 1 ≤ x + 1 by omega,
          show v + 1 + o = x + 1 + 1 ↔ v + o = x + 1 by omega,
          show x + 1 + 1 - (v + 1) = x + 1 - v by omega]
      · simp [hv, show ¬ v + 1 ≤ x + 1 by omega]

private theorem pRows_getD (x y v : ℕ) :
    (pRows x y).getD v (0, 1) =
      if v ≤ x then (1, 2 ^ (x + 1 - v)) else if v = x + 1 then (1, 2 ^ (x + y + 1))
      else (0, 1) := by
  induction x generalizing y v with
  | zero => rcases v with _ | _ | v <;> simp [pRows]
  | succ x ih =>
    rcases v with _ | v
    · simp [pRows]
    · rw [pRows, List.getD_cons_succ, ih (y + 1) v]
      by_cases hv : v ≤ x
      · simp [hv, show x + 1 + 1 - (v + 1) = x + 1 - v by omega]
      · simp only [hv, ↓reduceIte, show ¬ v + 1 ≤ x + 1 by omega,
          show v + 1 = x + 1 + 1 ↔ v = x + 1 by omega,
          show x + (y + 1) + 1 = x + 1 + y + 1 by omega]

/-! ### Feasibility of the instance -/

private theorem pRows_length (x y : ℕ) : (pRows x y).length = x + 2 := by
  induction x generalizing y with
  | zero => rfl
  | succ x ih => simp [pRows, ih]

private theorem uRows_length (x y : ℕ) (bs : List Bool) : (uRows x y bs).length = x + 2 := by
  induction x generalizing y bs with
  | zero => rfl
  | succ x ih => simp [uRows, ih]

private theorem oRows_length (x y : ℕ) : (oRows x y).length = x + 2 := by
  induction x generalizing y with
  | zero => rfl
  | succ x ih => simp [oRows, ih]

private theorem ratVal_zeroR : ratVal zeroR = 0 := by simp [zeroR, ratVal]

private theorem ratVal_natR (a : ℕ) : ratVal (natR a) = a := by simp [natR, ratVal]

private theorem utility_one (k m : ℕ) (bs : List Bool) (hbs : bs.length = need m) (θ o : ℕ) :
    utility (inst k (m + 1) bs).2.1 θ o = ratVal (if θ ≤ m then ucell m bs θ o else zeroR) := by
  rw [utility, ← uRows_getD m 0 bs hbs θ o]
  rfl

private theorem utility_two (k m : ℕ) (bs : List Bool) (θ o : ℕ) :
    utility (inst k (m + 1) bs).2.2.1 θ o = 0 := by
  have h : (([List.replicate (m + 2) zeroR].getD θ []).getD o zeroR) = zeroR := by
    rcases θ with _ | θ
    · exact getD_replicate_zeroR _ _
    · simp
  rw [utility]
  change ratVal (([List.replicate (m + 2) zeroR].getD θ []).getD o zeroR) = 0
  rw [h, ratVal_zeroR]

private theorem objective_one (k m : ℕ) (bs : List Bool) (θ o : ℕ) :
    objective (inst k (m + 1) bs) θ 0 o =
      ratVal (if θ ≤ m ∧ θ + o = m + 1 then natR (2 ^ (m + 1 - θ)) else zeroR) := by
  rw [objective, ← oRows_getD m 0 θ o]
  rfl

private theorem prior_one (k m : ℕ) (bs : List Bool) (θ : ℕ) (hθ : θ ≤ m) :
    prior (inst k (m + 1) bs).2.1 θ = 1 / 2 ^ (m + 1 - θ) := by
  rw [prior]
  change probVal ((pRows m 0).getD θ (0, 1)) = _
  rw [pRows_getD, ite_eq_left hθ]
  simp [probVal]

private theorem expObj (k m : ℕ) (bs : List Bool) (o : Mechanism (inst k (m + 1) bs))
    (f : ℕ → ℕ) (hf : ∀ θ θ₂, (o θ θ₂ : ℕ) = f θ) :
    expectedObjective (inst k (m + 1) bs) o = ∑ θ ∈ Finset.range (m + 2),
      prior (inst k (m + 1) bs).2.1 θ * objective (inst k (m + 1) bs) θ 0 (f θ) := by
  have hsub : Subsingleton (Fin (inst k (m + 1) bs).2.2.1.1.length) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; simp [inst] at *; omega)⟩
  let z : Fin (inst k (m + 1) bs).2.2.1.1.length := ⟨0, by simp [inst]⟩
  have hL : (inst k (m + 1) bs).2.1.1.length = m + 2 := pRows_length m 0
  unfold expectedObjective
  have step : ∀ θ : Fin (inst k (m + 1) bs).2.1.1.length,
      (∑ θ₂ : Fin (inst k (m + 1) bs).2.2.1.1.length,
        prior (inst k (m + 1) bs).2.1 θ * prior (inst k (m + 1) bs).2.2.1 θ₂ *
          objective (inst k (m + 1) bs) θ θ₂ (o θ θ₂)) =
        prior (inst k (m + 1) bs).2.1 θ * objective (inst k (m + 1) bs) θ 0 (f θ) := by
    intro θ
    rw [Fintype.sum_subsingleton _ z]
    have hp : prior (inst k (m + 1) bs).2.2.1 0 = 1 := by simp [inst, prior, probVal]
    change _ * prior _ 0 * objective _ θ 0 (o θ z) = _
    rw [hp, hf θ z, mul_one]
  rw [Finset.sum_congr rfl fun θ _ => step θ]
  rw [Fin.sum_univ_eq_sum_range (fun θ => prior (inst k (m + 1) bs).2.1 θ *
    objective (inst k (m + 1) bs) θ 0 (f θ)), hL]

private theorem feasible_iff (k m : ℕ) (bs : List Bool) :
    DeterministicMechanismDesignDominantStrategiesFeasible (inst k (m + 1) bs) ↔
      ∃ f : ℕ → ℕ, (∀ θ < m + 2, f θ < m + 2) ∧
        (∀ θ < m + 2, ∀ θ' < m + 2, utility (inst k (m + 1) bs).2.1 θ (f θ') ≤
          utility (inst k (m + 1) bs).2.1 θ (f θ)) ∧
        (k : ℚ) ≤ ∑ θ ∈ Finset.range (m + 2),
          prior (inst k (m + 1) bs).2.1 θ * objective (inst k (m + 1) bs) θ 0 (f θ) := by
  have hL : (inst k (m + 1) bs).2.1.1.length = m + 2 := pRows_length m 0
  have hG : ratVal (inst k (m + 1) bs).2.2.2.2 = k := by simp [inst, ratVal]
  have toL : ∀ {θ : ℕ}, θ < m + 2 → θ < (inst k (m + 1) bs).2.1.1.length := fun h => hL ▸ h
  have ofL : ∀ {θ : ℕ}, θ < (inst k (m + 1) bs).2.1.1.length → θ < m + 2 := fun h => hL ▸ h
  have hO : (inst k (m + 1) bs).1 = m + 2 := rfl
  constructor
  · rintro ⟨o, ⟨h₁, -⟩, hle⟩
    let z : Fin (inst k (m + 1) bs).2.2.1.1.length := ⟨0, by simp [inst]⟩
    let f : ℕ → ℕ := fun θ => if h : θ < m + 2 then (o ⟨θ, toL h⟩ z : ℕ) else 0
    have hfo : ∀ θ θ₂, (o θ θ₂ : ℕ) = f θ := by
      intro θ θ₂
      have hθ : (θ : ℕ) < m + 2 := ofL θ.isLt
      have hz : θ₂ = z := Fin.ext (by have := θ₂.isLt; simp [inst] at this; simp [z]; omega)
      simp only [f, hθ, ↓reduceDIte, hz]
    have hfr : ∀ θ < m + 2, f θ < m + 2 := by
      intro θ hθ
      have := (o ⟨θ, toL hθ⟩ z).isLt
      simp only [f, hθ, ↓reduceDIte]
      exact this
    refine ⟨f, hfr, fun θ hθ θ' hθ' => ?_, ?_⟩
    · have h := h₁ ⟨θ, toL hθ⟩ ⟨θ', toL hθ'⟩ z
      rw [hfo, hfo] at h
      exact h
    · rw [hG, expObj k m bs o f hfo] at hle
      exact hle
  · rintro ⟨f, hf, hU, hW⟩
    let o : Mechanism (inst k (m + 1) bs) := fun θ _ => ⟨f θ, hO ▸ hf θ (ofL θ.isLt)⟩
    refine ⟨o, ⟨fun θ θ' θ₂ => ?_, fun θ θ₂ θ₂' => ?_⟩, ?_⟩
    · exact hU θ (ofL θ.isLt) θ' (ofL θ'.isLt)
    · simp only [utility_two, le_refl]
    · rw [hG, expObj k m bs o f fun _ _ => rfl]
      exact hW

private theorem pRows_pos (x y : ℕ) : ∀ q ∈ pRows x y, 0 < q.2 := by
  induction x generalizing y with
  | zero => simp [pRows]
  | succ x ih =>
    intro q hq
    rw [pRows, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · exact ih (y + 1) q hq

private theorem pRows_sum (x y : ℕ) :
    ((pRows x y).map probVal).sum = 1 - 1 / 2 ^ (x + 1) + 1 / 2 ^ (x + y + 1) := by
  induction x generalizing y with
  | zero => simp [pRows, probVal]; ring
  | succ x ih =>
    rw [pRows, List.map_cons, List.sum_cons, ih (y + 1)]
    simp only [probVal, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show x + (y + 1) + 1 = x + 1 + y + 1 by omega, pow_succ (2 : ℚ) (x + 1)]
    ring

private theorem uRows_rows (x y : ℕ) (bs : List Bool) (hbs : bs.length = need x) :
    ∀ row ∈ uRows x y bs, row.length = x + y + 2 ∧ ∀ r ∈ row, 0 < r.2 := by
  have hcell : ∀ (y : ℕ) (cs : List Bool), ∀ r ∈ uRow y cs, 0 < r.2 := by
    intro y cs r hr
    simp only [uRow, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hr
    rcases hr with rfl | ⟨c, -, rfl⟩ | rfl | ⟨-, rfl⟩ <;> (try cases c) <;> simp [zeroR, natR, val]
  induction x generalizing y bs with
  | zero =>
    intro row hrow
    simp only [uRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl
    · exact ⟨by simp [uRow], hcell y []⟩
    · exact ⟨by simp, fun r hr => by rw [List.eq_of_mem_replicate hr]; simp [zeroR]⟩
  | succ x ih =>
    have hlen : (bs.take (x + 1)).length = x + 1 := by
      rw [List.length_take, hbs, need]; omega
    intro row hrow
    rw [uRows, List.mem_cons] at hrow
    rcases hrow with rfl | hrow
    · exact ⟨by simp only [uRow, List.length_cons, List.length_append, List.length_map, hlen,
        List.length_replicate]; omega, hcell y _⟩
    · have := ih (y + 1) (bs.drop (x + 1)) (by rw [List.length_drop, hbs, need]; omega) row hrow
      exact ⟨by omega, this.2⟩

private theorem oRows_rows (x y : ℕ) :
    ∀ row ∈ oRows x y, row.length = 1 ∧
      ∀ col ∈ row, col.length = x + y + 2 ∧ ∀ r ∈ col, 0 < r.2 := by
  have hcell : ∀ x y, ∀ r ∈ zeroR :: (List.replicate x zeroR ++ natR (2 ^ (x + 1)) ::
      List.replicate y zeroR), 0 < r.2 := by
    intro x y r hr
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hr
    rcases hr with rfl | ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩ <;> simp [zeroR, natR]
  induction x generalizing y with
  | zero =>
    intro row hrow
    simp only [oRows, oRow, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl
    · refine ⟨rfl, fun col hcol => ?_⟩
      simp only [List.mem_singleton] at hcol
      subst hcol
      exact ⟨by simp, hcell 0 y⟩
    · refine ⟨rfl, fun col hcol => ?_⟩
      simp only [List.mem_singleton] at hcol
      subst hcol
      exact ⟨by simp, fun r hr => by rw [List.eq_of_mem_replicate hr]; simp [zeroR]⟩
  | succ x ih =>
    intro row hrow
    rw [oRows, List.mem_cons] at hrow
    rcases hrow with rfl | hrow
    · refine ⟨rfl, fun col hcol => ?_⟩
      simp only [oRow, List.mem_singleton] at hcol
      subst hcol
      exact ⟨by simp; omega, hcell (x + 1) y⟩
    · have := ih (y + 1) row hrow
      exact ⟨this.1, fun col hcol => ⟨by have := (this.2 col hcol).1; omega,
        (this.2 col hcol).2⟩⟩

private theorem wellFormed_inst (k m : ℕ) (bs : List Bool) (hbs : bs.length = need m) :
    WellFormed (inst k (m + 1) bs) := by
  refine ⟨⟨pRows_pos m 0, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change ((pRows m 0).map probVal).sum = 1
    rw [pRows_sum]
    simp
  · change (uRows m 0 bs).length = (pRows m 0).length
    rw [uRows_length, pRows_length]
  · intro row hrow
    exact uRows_rows m 0 bs hbs row hrow
  · change ∀ q ∈ [((1 : ℕ), (1 : ℕ))], 0 < q.2
    simp
  · change ([((1 : ℕ), (1 : ℕ))].map probVal).sum = 1
    simp [probVal]
  · rfl
  · intro row hrow
    change row ∈ [List.replicate (m + 2) zeroR] at hrow
    simp only [List.mem_singleton] at hrow
    subst hrow
    exact ⟨by simp; rfl, fun r hr => by rw [List.eq_of_mem_replicate hr]; simp [zeroR]⟩
  · change (oRows m 0).length = (pRows m 0).length
    rw [oRows_length, pRows_length]
  · intro row hrow
    exact oRows_rows m 0 row hrow
  · change 0 < 1
    omega

private theorem sum_obj (k m : ℕ) (bs : List Bool) (f : ℕ → ℕ) :
    ∑ θ ∈ Finset.range (m + 2),
        prior (inst k (m + 1) bs).2.1 θ * objective (inst k (m + 1) bs) θ 0 (f θ) =
      (((Finset.range (m + 1)).filter fun θ => θ + f θ = m + 1).card : ℚ) := by
  rw [Finset.sum_range_succ, objective_one, ite_eq_right (by omega), ratVal_zeroR, mul_zero,
    add_zero,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [Finset.mem_range] at hθ
  rw [prior_one k m bs θ (by omega), objective_one]
  by_cases h : θ + f θ = m + 1
  · rw [ite_eq_left ⟨by omega, h⟩, ite_eq_left h, ratVal_natR]
    push_cast
    rw [one_div, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h, ratVal_zeroR]
    simp

private theorem ratVal_val (c : Bool) : ratVal (val c) = if c then 0 else 3 := by
  cases c <;> simp [val, ratVal_zeroR, ratVal_natR]

private theorem ucell_lt (m : ℕ) (bs : List Bool) {a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    ucell m bs a (m + 1 - b) = val (Cslib.Complexity.Karp.adjBits (m + 1) bs a b) := by
  rw [ucell, ite_eq_right (by omega), ite_eq_left (by omega), show m + 1 - (m + 1 - b) = b by omega]

private theorem ucell_self (m : ℕ) (bs : List Bool) {a : ℕ} (ha : a ≤ m) :
    ucell m bs a (m + 1 - a) = natR 2 := by
  rw [ucell, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem ucell_gt (m : ℕ) (bs : List Bool) {a b : ℕ} (hba : b < a) :
    ucell m bs a (m + 1 - b) = zeroR := by
  unfold ucell
  split_ifs <;> first | rfl | omega

private theorem ucell_le (m : ℕ) (bs : List Bool) (θ o : ℕ) :
    ratVal (if θ ≤ m then ucell m bs θ o else zeroR) ≤ 3 := by
  unfold ucell
  split_ifs <;> simp only [ratVal_zeroR, ratVal_natR, ratVal_val] <;> (try split_ifs) <;> norm_num

private theorem clique_iff (k m : ℕ) (bs : List Bool) (hbs : bs.length = need m) :
    DeterministicMechanismDesignDominantStrategiesFeasible (inst k (m + 1) bs) ↔
      ∃ s, (Cslib.Complexity.Karp.toGraph (m + 1) bs).IsNClique k s := by
  classical
  have hbs' : bs.length = (Cslib.Complexity.Karp.pairs (m + 1)).length := by rw [hbs, need_eq]
  rw [feasible_iff]
  simp only [utility_one k m bs hbs, sum_obj, Nat.cast_le]
  constructor
  · rintro ⟨f, -, hU, hW⟩
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun v => (v : ℕ) + f v = m + 1
    have hS : ((Finset.range (m + 1)).filter fun θ => θ + f θ = m + 1) =
        S.map Fin.valEmbedding := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, S]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨θ, h1⟩, h2, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.isLt, hv⟩
    rw [hS, Finset.card_map] at hW
    have hadj : ∀ a b : Fin (m + 1), (a : ℕ) < b → a ∈ S → b ∈ S →
        Cslib.Complexity.Karp.adjBits (m + 1) bs a b = true := by
      intro a b hab ha hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      have h := hU a (by omega) b (by omega)
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show f b = m + 1 - b by omega,
        show f a = m + 1 - a by omega, ucell_lt m bs hab (by omega), ucell_self m bs (by omega),
        ratVal_val, ite_eq_right hne, ratVal_natR] at h
      norm_num at h
    have hcl : (Cslib.Complexity.Karp.toGraph (m + 1) bs).IsClique (S : Set (Fin (m + 1))) := by
      intro a ha b hb hab
      refine ⟨hab, ?_⟩
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact hadj a b h ha hb
      · rw [Cslib.Complexity.Karp.adjBits_comm]
        exact hadj b a h hb ha
    obtain ⟨t, hts, htk⟩ := Finset.exists_subset_card_eq hW
    exact ⟨t, ⟨hcl.subset (by exact_mod_cast hts), htk⟩⟩
  · rintro ⟨s, hs⟩
    let bad : ℕ → Prop := fun θ => ∃ w : Fin (m + 1), w ∈ s ∧ θ < w ∧
      Cslib.Complexity.Karp.adjBits (m + 1) bs θ w = false
    let f : ℕ → ℕ := fun θ =>
      if h : θ < m + 1 then
        if (⟨θ, h⟩ : Fin (m + 1)) ∈ s then m + 1 - θ
        else if hb : bad θ then m + 1 - (Classical.choose hb : Fin (m + 1)) else 0
      else 0
    have hrange : ∀ θ, f θ = 0 ∨ ∃ w : Fin (m + 1), w ∈ s ∧ f θ = m + 1 - w := by
      intro θ
      simp only [f]
      split_ifs with h1 h2 h3
      · exact Or.inr ⟨⟨θ, h1⟩, h2, rfl⟩
      · exact Or.inr ⟨_, (Classical.choose_spec h3).1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hsadj : ∀ a b : Fin (m + 1), a ∈ s → b ∈ s → a ≠ b →
        Cslib.Complexity.Karp.adjBits (m + 1) bs a b = true :=
      fun a b ha hb hab => (hs.isClique (by exact_mod_cast ha) (by exact_mod_cast hb) hab).2
    refine ⟨f, fun θ _ => ?_, fun θ hθ θ' _ => ?_, ?_⟩
    · rcases hrange θ with h | ⟨w, -, h⟩ <;> omega
    · by_cases hθm : θ ≤ m
      swap
      · simp [hθm]
      rw [ite_eq_left hθm, ite_eq_left hθm]
      by_cases hθs : (⟨θ, by omega⟩ : Fin (m + 1)) ∈ s
      · have hfθ : f θ = m + 1 - θ := by
          simp only [f, show θ < m + 1 by omega, ↓reduceDIte, hθs, ↓reduceIte]
        rw [hfθ, ucell_self m bs hθm, ratVal_natR]
        rcases hrange θ' with h | ⟨w, hw, h⟩
        · rw [h]; simp [ucell, ratVal_zeroR]
        · rw [h]
          rcases lt_trichotomy θ w with hlt | heq | hgt
          · rw [ucell_lt m bs hlt (by omega), hsadj ⟨θ, by omega⟩ w hθs hw
              (fun h => by rw [← h] at hlt; exact lt_irrefl _ hlt), ratVal_val]
            norm_num
          · rw [← heq, ucell_self m bs hθm, ratVal_natR]
          · rw [ucell_gt m bs hgt, ratVal_zeroR]
            norm_num
      · by_cases hb : bad θ
        · have hfθ : f θ = m + 1 - (Classical.choose hb : Fin (m + 1)) := by
            simp only [f, show θ < m + 1 by omega, ↓reduceDIte, hθs, hb, ↓reduceIte]
          obtain ⟨-, hlt, hne⟩ := Classical.choose_spec hb
          rw [hfθ, ucell_lt m bs hlt (by have := (Classical.choose hb).isLt; omega), hne,
            ratVal_val]
          have := ucell_le m bs θ (f θ')
          rw [ite_eq_left hθm] at this
          simpa using this
        · have hfθ : f θ = 0 := by
            simp only [f, show θ < m + 1 by omega, ↓reduceDIte, hθs, hb, ↓reduceIte]
          rw [hfθ, show ucell m bs θ 0 = zeroR by simp [ucell], ratVal_zeroR]
          rcases hrange θ' with h | ⟨w, hw, h⟩
          · rw [h]; simp [ucell, ratVal_zeroR]
          · rw [h]
            rcases lt_trichotomy θ w with hlt | heq | hgt
            · have hadj : Cslib.Complexity.Karp.adjBits (m + 1) bs θ w = true := by
                by_contra hne
                exact hb ⟨w, hw, hlt, by simpa using hne⟩
              rw [ucell_lt m bs hlt (by omega), hadj, ratVal_val]
              norm_num
            · have hw' : (⟨θ, by omega⟩ : Fin (m + 1)) = w := Fin.ext heq
              exact absurd (hw' ▸ hw) hθs
            · rw [ucell_gt m bs hgt, ratVal_zeroR]
    · have hS : ((Finset.range (m + 1)).filter fun θ => θ + f θ = m + 1) =
          s.map Fin.valEmbedding := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨θ, h1⟩, ?_, rfl⟩
          by_contra hθs
          simp only [f, h1, ↓reduceDIte, hθs, ↓reduceIte] at h2
          split_ifs at h2 with hb
          · have := (Classical.choose_spec hb).2.1
            have := (Classical.choose hb).isLt
            omega
          · omega
        · rintro ⟨v, hv, rfl⟩
          refine ⟨v.isLt, ?_⟩
          simp only [f, v.isLt, ↓reduceDIte, Fin.eta, hv, ↓reduceIte]
          omega
      rw [hS, Finset.card_map, hs.card_eq]

private theorem inst_zero_iff (k : ℕ) (bs : List Bool) :
    (WellFormed (inst k 0 bs) ∧
        DeterministicMechanismDesignDominantStrategiesFeasible (inst k 0 bs)) ↔
      ∃ s, (Cslib.Complexity.Karp.toGraph 0 bs).IsNClique k s := by
  have hw : WellFormed (inst k 0 bs) := by
    refine ⟨⟨?_, ?_, rfl, ?_⟩, ⟨?_, ?_, rfl, ?_⟩, rfl, ?_, ?_⟩
    all_goals first
      | (change ∀ q ∈ [((1 : ℕ), (1 : ℕ))], 0 < q.2; simp)
      | (change ([((1 : ℕ), (1 : ℕ))].map probVal).sum = 1; simp [probVal])
      | (change ∀ row ∈ [[zeroR]], row.length = 1 ∧ ∀ r ∈ row, 0 < r.2
         intro row hrow
         simp only [List.mem_singleton] at hrow
         subst hrow
         simp [zeroR])
      | (change ∀ row ∈ [[[zeroR]]], row.length = 1 ∧
          ∀ col ∈ row, col.length = 1 ∧ ∀ r ∈ col, 0 < r.2
         intro row hrow
         simp only [List.mem_singleton] at hrow
         subst hrow
         refine ⟨rfl, fun col hcol => ?_⟩
         simp only [List.mem_singleton] at hcol
         subst hcol
         simp [zeroR])
      | (change 0 < 1; omega)
  rw [and_iff_right hw]
  have hobj : ∀ o : Mechanism (inst k 0 bs), expectedObjective (inst k 0 bs) o = 0 := by
    intro o
    unfold expectedObjective
    refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun θ₂ _ => ?_
    have h1 : (θ : ℕ) = 0 := by have := θ.isLt; simp [inst] at this; omega
    have h2 : (θ₂ : ℕ) = 0 := by have := θ₂.isLt; simp [inst] at this; omega
    have h3 : ((o θ θ₂ : Fin (inst k 0 bs).1) : ℕ) = 0 := by
      have := (o θ θ₂).isLt; simp [inst] at this; omega
    rw [objective, h1, h2, h3]
    change _ * _ * ratVal zeroR = 0
    rw [ratVal_zeroR, mul_zero]
  have hG : ratVal (inst k 0 bs).2.2.2.2 = k := by simp [inst, ratVal]
  constructor
  · rintro ⟨o, -, hle⟩
    rw [hobj, hG] at hle
    have hk : k = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg k)
    exact ⟨∅, ⟨by simp, by simp [hk]⟩⟩
  · rintro ⟨s, hs⟩
    have hk : k = 0 := by rw [← hs.card_eq, Finset.eq_empty_of_isEmpty s, Finset.card_empty]
    let o : Mechanism (inst k 0 bs) := fun _ _ => ⟨0, by simp [inst]⟩
    refine ⟨o, ⟨fun θ θ' θ₂ => ?_, fun θ θ₂ θ₂' => ?_⟩, ?_⟩
    · rfl
    · rfl
    · rw [hobj, hG, hk]
      simp

private theorem mdDec_reduceKG (k n : ℕ) (bs : List Bool)
    (hbs : bs.length = (Cslib.Complexity.Karp.pairs n).length) :
    deterministicMechanismDesignDominantStrategiesDec
        (reduceKG (Cslib.Complexity.Karp.encodeKG k n bs)) =
      Cslib.Complexity.Karp.cliqueDec (Cslib.Complexity.Karp.encodeKG k n bs) := by
  rw [reduceKG_eq k n bs hbs, Bool.eq_iff_iff, Cslib.Complexity.Karp.cliqueDec,
    Cslib.Complexity.Karp.kgDec_encodeKG_eq_true, and_iff_right hbs]
  delta deterministicMechanismDesignDominantStrategiesDec
  simp only [bitDecode_bitEncode, decide_eq_true_eq]
  cases n with
  | zero => exact inst_zero_iff k bs
  | succ m =>
    have hm : bs.length = need m := by rw [hbs, need_eq]
    rw [and_iff_right (wellFormed_inst k m bs hm)]
    exact clique_iff k m bs hm

private theorem reduceClique_valid (x : List Bool) :
    ∃ k n bs, Cslib.Complexity.Karp.reduceClique x = Cslib.Complexity.Karp.encodeKG k n bs ∧
      bs.length = (Cslib.Complexity.Karp.pairs n).length := by
  unfold Cslib.Complexity.Karp.reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | some φ => exact ⟨_, _, _, rfl, by simp [Cslib.Complexity.Karp.cliqueBits]⟩
  | none => exact ⟨1, 0, [], rfl, rfl⟩

/-- **SAT reduces to DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Conitzer and Sandholm (2002), Theorem 1. -/
public theorem satDec_polyManyOneRed_deterministicMechanismDesignDominantStrategies :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec deterministicMechanismDesignDominantStrategiesDec := by
  refine ⟨reduceKG ∘ Cslib.Complexity.Karp.reduceClique,
    Cslib.Complexity.Karp.isPolyTime_reduceClique.comp isPolyTime_reduceKG, fun x => ?_⟩
  obtain ⟨k, n, bs, hx, hbs⟩ := reduceClique_valid x
  rw [Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique, Function.comp_apply, hx,
    mdDec_reduceKG k n bs hbs]

end MetaMathlibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategies
