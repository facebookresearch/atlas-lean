/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.SatTokenWords
public import CSLibExt.Computability.Complexity.Karp.TokThen

/-!
# A canonical polynomial-time input parser for SAT reductions

The verified tokenizer handles the unary counts and binary variable names of the SAT language.
This emitter writes the canonical framed formula word, preceded by one success bit. Failed
decodes produce the empty word, which is distinct from a successfully parsed empty formula.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.SatTokenWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.SatVerifier

/-- The labels are the input scan, success marker and terminal exit. -/
def inputProg : Bool ⊕ Unit → TM2.Stmt Alphabet (Bool ⊕ Unit) Bool
  | .inl false => frameTokens.prog (fun _ => .inl false) (fun _ => .inl true) ()
  | .inl true => incr true true (.inr ())
  | .inr _ => .halt

/-- Actual token-to-word emitter with a single success marker. -/
@[reducible] def inputEmitter : Emitter where
  K := Bool
  Γ := Alphabet
  L := Bool ⊕ Unit
  prog := inputProg
  start := .inl false
  done := .inr ()
  start_ne_done := by decide
  prog_done := rfl
  cT := false
  cO := true
  cT_ne_cO := by decide
  iT := Equiv.refl Sym
  eO := Equiv.refl Bool
  g φ := true :: bitEncode φ
  noOut := []
  B n := n + 2
  B_mono := fun _ _ h => Nat.add_le_add_right h 2
  run φ v S hTok hOut _ := by
    have hs : S = store (toks φ).reverse [] := by
      funext k
      cases k
      · simpa [store] using hTok
      · exact hOut
    rw [hs]
    obtain ⟨a, T, w, h, hp⟩ := frameTokens_run (toks φ).reverse []
      (Bool ⊕ Unit) inputProg (fun _ => .inl false) (fun _ => .inl true) (fun _ => rfl) v
    cases a with
    | none => cases hp
    | some a =>
      have hT := (Prod.mk.inj (Option.some.inj hp)).2
      subst T
      simp only [List.reverse_reverse, List.append_nil, toks_word] at h
      let U := update (store [] (bitEncode φ)) true (true :: bitEncode φ)
      have hlast : Run inputProg 1 ⟨some (.inl true), w, store [] (bitEncode φ)⟩
          ⟨some (.inr ()), w, U⟩ := incr_run rfl w _
      refine ⟨w, U, ?_, ?_⟩
      · simpa only [List.length_reverse, Nat.add_assoc] using h.trans (hlast.le le_rfl)
      · simp [U]

/-- On canonical SAT bits, return the marked framed formula, and on invalid bits return `[]`. -/
def frameSatInput (x : List Bool) : List Bool :=
  (decodeCNF x).elim [] (fun φ => true :: bitEncode φ)

/-- The input parser has a canonical polynomial-time TM2 implementation on all bit strings. -/
theorem isPolyTime_frameSatInput : MetaMathlibExt.ComplexityTheory.IsPolyTime frameSatInput := by
  let : ∀ k : Bool, Fintype (Alphabet k) := fun k => by
    cases k
    · exact Cslib.Complexity.SatVerifier.Sym.instFintype
    · exact inferInstanceAs (Fintype Bool)
  have h := TokThen.isPolyTime_out inputEmitter [false, true] (by decide)
    (fun k => by cases k <;> decide) (Polynomial.C 3 * Polynomial.X + Polynomial.C 5)
    (fun n => by simp; omega)
  have he : TokThen.out inputEmitter = frameSatInput := by
    funext x
    cases hdec : decodeCNF x <;> simp [TokThen.out, frameSatInput, hdec]
  rwa [he] at h

end Cslib.Complexity.Karp.SatTokenWords
