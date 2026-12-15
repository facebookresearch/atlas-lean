/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.SatTokenWords
public import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import Mathlib.Data.Fintype.Option

/-!
# Framing canonical 3SAT inputs on a machine

Count the literals of each clause while reading the reverse token stream. Four or more
literal tags mark the input invalid; the numerical values of its variable names are never
part of the counter. The machine writes a marked framed formula when the width test succeeds
and the empty word otherwise, including on undecodable input.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.SatTokenWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.SatVerifier

/-- `none` records a clause wider than three. Otherwise store the current width in finite
control. -/
def widthStep (q : Option (Fin 4)) (s : Sym) : Option (Fin 4) :=
  match s with
  | .lit _ => q.bind fun k => if h : k.val + 1 < 4 then some ⟨k.val + 1, h⟩ else none
  | .cl => q.map (fun _ => 0)
  | _ => q

private theorem widthStep_none (ts : List Sym) : ts.foldl widthStep none = none := by
  induction ts with
  | nil => rfl
  | cons s ts ih => cases s <;> exact ih

private theorem width_name (bits : List Bool) (q : Option (Fin 4)) :
    ((bits.map Sym.bit).reverse).foldl widthStep q = q := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [List.reverse_cons, List.foldl_append, ih, widthStep]

private theorem width_lit (l : ℕ × Bool) (q : Option (Fin 4)) :
    (litToks l).reverse.foldl widthStep q = widthStep q (.lit l.2) := by
  simp only [litToks, List.reverse_append, List.reverse_singleton, List.foldl_append,
    List.foldl_cons, List.foldl_nil, width_name]

private theorem width_body (c : CNFClause) (q : Option (Fin 4)) :
    (c.flatMap litToks).reverse.foldl widthStep q =
      q.bind (fun k => if h : k.val + c.length < 4 then some ⟨k.val + c.length, h⟩ else none) := by
  induction c with
  | nil =>
    cases q with
    | none => rfl
    | some k => simp
  | cons l c ih =>
    rw [List.flatMap_cons, List.reverse_append, List.foldl_append, ih, width_lit]
    cases q with
    | none => rfl
    | some k =>
      by_cases h : k.val + c.length < 4
      · simp [h, widthStep, List.length_cons, ← Nat.add_assoc]
      · have hh : ¬k.val + c.length + 1 < 4 := by omega
        simp [h, hh, widthStep, List.length_cons, ← Nat.add_assoc]

private theorem width_clause (c : CNFClause) (q : Option (Fin 4)) :
    ((clauseToks c).reverse.foldl widthStep q).isSome =
      (q.isSome && decide (c.length ≤ 3)) := by
  unfold clauseToks
  rw [List.reverse_append, List.foldl_append]
  change ((c.flatMap litToks).reverse.foldl widthStep (q.map (fun _ => 0))).isSome = _
  rw [width_body]
  cases q with
  | none => rfl
  | some k =>
    have h : c.length < 4 ↔ c.length ≤ 3 := by omega
    simp only [Option.map_some, Option.bind_some, Fin.val_zero, zero_add, Option.isSome_some,
      Bool.true_and]
    split <;> simp_all

/-- The finite width check on the reverse token stack is exactly the canonical 3SAT width test. -/
theorem width_toks (φ : CNF) (q : Option (Fin 4)) :
    (((toks φ).reverse.foldl widthStep q).isSome) = (q.isSome && is3 φ) := by
  induction φ generalizing q with
  | nil => simp [toks, is3]
  | cons c cs ih =>
    change ((clauseToks c ++ toks cs).reverse.foldl widthStep q).isSome = _
    rw [List.reverse_append, List.foldl_append, width_clause, ih]
    change ((q.isSome && is3 cs) && decide (c.length ≤ 3)) =
      (q.isSome && (decide (c.length ≤ 3) && is3 cs))
    rw [Bool.and_assoc, Bool.and_comm (is3 cs)]

/-- The input machine scans with a finite width, then either clears or marks its output. -/
abbrev WidthLabel := Option (Fin 4) ⊕ Fin 3

/-- The two possible finishing phases for a scan. -/
def widthFinish (q : Option (Fin 4)) : WidthLabel :=
  .inr (if q.isSome then 1 else 0)

/-- Take one symbol step while framing, or finish by clearing or marking the output. -/
def widthProg : WidthLabel → TM2.Stmt Alphabet WidthLabel Bool
  | .inl q => dispatchTo (fun s => .inl (widthStep q s)) (widthFinish q) symbols
  | .inr k => if k = 0 then decr true (.inr 2) (.inr 0)
    else if k = 1 then incr true true (.inr 2) else .halt

/-- The token scan runs for a step per token and a step to choose its finishing phase. -/
theorem widthProg_scan (ts : List Sym) (q : Option (Fin 4)) (bits : List Bool) (v : Bool) :
    Run widthProg (ts.length + 1) ⟨some (.inl q), v, store ts bits⟩
      ⟨some (widthFinish (ts.foldl widthStep q)), false,
        store [] (ts.reverse.flatMap tokenWord ++ bits)⟩ := by
  induction ts generalizing q bits v with
  | nil =>
    apply Run.single
    exact dispatchTo_empty _ _ _ _
  | cons s ts ih =>
    have h₁ : Run widthProg 1 ⟨some (.inl q), v, store (s :: ts) bits⟩
        ⟨some (.inl (widthStep q s)), false, store ts (tokenWord s ++ bits)⟩ :=
      Run.single (dispatchTo_cons _ _ (mem_symbols s) ts bits v)
    have h₂ := ih (widthStep q s) (tokenWord s ++ bits) false
    simpa only [List.length_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc, Nat.add_left_comm 1] using h₁.trans h₂

private theorem widthProg_clear (bits : List Bool) (v : Bool) :
    Run widthProg (bits.length + 1) ⟨some (.inr 0), v, store [] bits⟩
      ⟨some (.inr 2), Flag.tag false, store [] []⟩ := by
  induction bits generalizing v with
  | nil => exact decr_run_zero rfl v rfl
  | cons b bits ih =>
    have he : update (store [] (b :: bits)) true bits = store [] bits := by
      funext k
      cases k <;> rfl
    have h : Run widthProg 1 ⟨some (.inr 0), v, store [] (b :: bits)⟩
        ⟨some (.inr 0), Flag.tag true, store [] bits⟩ := by
      simpa only [he] using decr_run_pos (M := widthProg) (self := .inr 0)
        (ifZero := .inr 2) (ifPos := .inr 0) rfl v
        (show store [] (b :: bits) true = b :: bits from rfl)
    exact (h.trans (ih (Flag.tag true))).of_eq (by simp; omega)

/-- The framed formula has a success bit only if it passes the width check. -/
def widthOut (φ : CNF) : List Bool := if is3 φ then true :: bitEncode φ else []

/-- Turn the width scan and its finishing phases into a SAT emitter. -/
@[reducible] def widthEmitter : Emitter where
  K := Bool
  Γ := Alphabet
  L := WidthLabel
  prog := widthProg
  start := .inl (some 0)
  done := .inr 2
  start_ne_done := by decide
  prog_done := rfl
  cT := false
  cO := true
  cT_ne_cO := by decide
  iT := Equiv.refl Sym
  eO := Equiv.refl Bool
  g := widthOut
  noOut := []
  B n := 13 * n + 2
  B_mono := fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 13 h) 2
  run φ v S hTok hOut _ := by
    have hs : S = store (toks φ).reverse [] := by
      funext k
      cases k
      · simpa [store] using hTok
      · exact hOut
    rw [hs]
    have hr := widthProg_scan (toks φ).reverse (some 0) [] v
    have hq := width_toks φ (some 0)
    have hlen := framed_length_le φ
    simp only [List.length_reverse, List.reverse_reverse, toks_word, List.append_nil,
      widthFinish, hq, Option.isSome_some, Bool.true_and] at hr
    cases hw : is3 φ with
    | false =>
      simp only [hw, Bool.false_eq_true, ite_false] at hr
      have run := hr.trans (widthProg_clear (bitEncode φ) false)
      exact ⟨Flag.tag false, store [] [], run.le (by omega), by simp [widthOut, hw, store]⟩
    | true =>
      simp [hw] at hr
      have he : update (store [] (bitEncode φ)) true (true :: bitEncode φ) =
          store [] (true :: bitEncode φ) := by
        funext k
        cases k <;> rfl
      have hlast : Run widthProg 1 ⟨some (.inr 1), false, store [] (bitEncode φ)⟩
          ⟨some (.inr 2), false, store [] (true :: bitEncode φ)⟩ := by
        rw [← he]
        exact incr_run rfl false _
      exact ⟨false, store [] (true :: bitEncode φ), (hr.trans hlast).le (by omega),
        by simp [widthOut, hw, store]⟩

/-- On canonical SAT bitstrings, frame only the formulas with at most three literals per clause. -/
def frameSat3Input (x : List Bool) : List Bool := (decodeCNF x).elim [] widthOut

/-- The full decode and width check are realized by a polynomial-time machine on every bitstring. -/
theorem isPolyTime_frameSat3Input : MetaMathlibExt.ComplexityTheory.IsPolyTime frameSat3Input := by
  let : ∀ k : Bool, Fintype (Alphabet k) := fun k => by
    cases k
    · exact Cslib.Complexity.SatVerifier.Sym.instFintype
    · exact inferInstanceAs (Fintype Bool)
  have h := TokThen.isPolyTime_out widthEmitter [false, true] (by decide)
    (fun k => by cases k <;> decide) (Polynomial.C 15 * Polynomial.X + Polynomial.C 5)
    (fun n => by simp; omega)
  have he : TokThen.out widthEmitter = frameSat3Input := by
    funext x
    cases hdec : decodeCNF x <;> simp [TokThen.out, frameSat3Input, hdec]
  rwa [he] at h

end Cslib.Complexity.Karp.SatTokenWords
