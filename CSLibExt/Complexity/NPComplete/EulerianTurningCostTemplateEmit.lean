/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseTemplate
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLiteralEmit
public import Mathlib.Tactic.FinCases

/-!
# Emitting a literal selected by a finite clause template

For an original name, copy the stored shifted word. For an auxiliary name, use its fixed
encoding. Emit the name together with the literal's fixed sign, preserving the original name
registers for later padding clauses. Its step bound is in the maximum name bit length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The three read-only name registers are the first three slots of this layout. -/
def templateNameRegister (l : Fin 7 ↪ K) (i : Fin 3) : K := l ⟨i.val, by have := i.isLt; omega⟩

/-- Relative slot numbers used by the literal printer. -/
def templatePrintIndices : Fin 3 ↪ Fin 7 where
  toFun i := match i.val with
    | 0 => 3
    | 1 => 4
    | _ => 6
  inj' := by decide

/-- Use slots 3 and 4 as printer scratch, and slot 6 as the clause accumulator. -/
def templatePrintLayout (l : Fin 7 ↪ K) : Fin 3 ↪ K := templatePrintIndices.trans l

/-- Load the raw name word addressed by the template into the literal printer. -/
def loadTemplateName (l : Fin 7 ↪ K) (name : ℕ) : Program K Unit :=
  if h : name - 3 < 3 ∧ 3 ≤ name then
    copy (templateNameRegister l ⟨name - 3, h.1⟩) (l 3) (l 5)
  else pushWord (l 3) (encodeNat name)

/-- Emit one literal frame into the clause accumulator, leaving the name registers alone. -/
noncomputable def emitTemplateLiteral (l : Fin 7 ↪ K) (lit : ℕ × Bool) : Program K Unit :=
  bind (loadTemplateName l lit.1) fun _ => writeLiteral (templatePrintLayout l) lit.2

omit [DecidableEq K] in
private theorem templateName_ne (l : Fin 7 ↪ K) (i : Fin 3) (j : Fin 7) (hj : 3 ≤ j.val) :
    templateNameRegister l i ≠ l j := by
  intro h
  have he := congrArg Fin.val (l.injective h)
  have hi := i.isLt
  change i.val = j.val at he
  omega

/-- Loading the name reads only the requested register. The destination receives the precise
canonical name used by template instantiation. -/
theorem loadTemplateName_run (l : Fin 7 ↪ K) (S : Store K) (B : ℕ) (names : Fin 3 → ℕ)
    (lit : ℕ × Bool) (hn : ∀ i, S (templateNameRegister l i) = encodeNat (names i + 3))
    (hB : ∀ i, (S (templateNameRegister l i)).length ≤ B)
    (h₃ : S (l 3) = []) (h₅ : S (l 5) = []) :
    Works (loadTemplateName l lit.1) (2 * B + 2) S
      (some ((), update S (l 3) (encodeNat (instantiateTemplate names lit).1))) := by
  unfold loadTemplateName instantiateTemplate
  by_cases he : lit.1 - 3 < 3 ∧ 3 ≤ lit.1
  · rw [dite_eq_left he, dite_eq_left he]
    let i : Fin 3 := ⟨lit.1 - 3, he.1⟩
    have h := copy_run (templateNameRegister l i) (l 3) (l 5)
      (templateName_ne l i 3 (by decide)) (templateName_ne l i 5 (by decide))
      (fun h => (by decide : (3 : Fin 7) ≠ 5) (l.injective h)) S h₅
    have hh := h.mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hB i)) 2)
    simpa [i, h₃, hn] using hh
  · rw [dite_eq_right he, dite_eq_right he]
    simpa [h₃] using (pushWord_run (l 3) (encodeNat lit.1) S).mono (show 1 ≤ 2 * B + 2 by omega)

/-- The literal output is exactly the canonical frame. The bound includes the cost of copying
its selected name and framing the result twice. No numerical input name is used as fuel. -/
theorem emitTemplateLiteral_run (l : Fin 7 ↪ K) (S : Store K) (B : ℕ) (names : Fin 3 → ℕ)
    (lit : ℕ × Bool) (hsmall : lit.1 < 6) (hbase : 2 ≤ B)
    (hn : ∀ i, S (templateNameRegister l i) = encodeNat (names i + 3))
    (hB : ∀ i, (S (templateNameRegister l i)).length ≤ B)
    (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    ∃ T, Works (emitTemplateLiteral l lit) (8 * B + 12) S (some ((), T)) ∧
      T (l 3) = [] ∧ T (l 4) = [] ∧ T (l 5) = [] ∧
      T (l 6) = (delimit (bitEncode (instantiateTemplate names lit))).reverse ++ S (l 6) ∧
      (∀ i, T (templateNameRegister l i) = S (templateNameRegister l i)) ∧
      (∀ k, k ∉ Set.range l → T k = S k) := by
  let actual := instantiateTemplate names lit
  let U := update S (l 3) (encodeNat actual.1)
  let p := templatePrintLayout l
  have hp₀ : p 0 = l 3 := rfl
  have hp₁ : p 1 = l 4 := rfl
  have hp₂ : p 2 = l 6 := rfl
  have hl := loadTemplateName_run l S B names lit hn hB h₃ h₅
  have hU₀ : U (p 0) = encodeNat actual.1 := by simp [U, hp₀]
  have hU₁ : U (p 1) = [] := by
    simp [U, hp₁, h₄, show l 4 ≠ l 3 from fun h => (by decide : (4 : Fin 7) ≠ 3) (l.injective h)]
  have hsnd : actual.2 = lit.2 := by
    dsimp only [actual, instantiateTemplate]
    split <;> rfl
  obtain ⟨T, hw, ht₀, ht₁, ht₂, hframe⟩ := writeLiteral_run p U actual.1 lit.2 hU₀ hU₁
  have hlen : (encodeNat actual.1).length ≤ B := by
    dsimp only [actual, instantiateTemplate]
    split
    · rename_i he
      simpa only [hn] using hB ⟨lit.1 - 3, he.1⟩
    · rename_i he
      have hs : lit.1 < 3 := by omega
      have hsize (k : ℕ) (hk : k < 3) : (encodeNat k).length ≤ 2 := by
        have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases h with rfl | rfl | rfl <;> decide
      exact (hsize lit.1 hs).trans hbase
  refine ⟨T, ?_, hp₀ ▸ ht₀, hp₁ ▸ ht₁, ?_, ?_, ?_, ?_⟩
  · unfold emitTemplateLiteral
    refine (bind_some hl hw).mono ?_
    rw [hU₀]
    omega
  · have he : l 5 ∉ Set.range p := by
      rintro ⟨j, h⟩
      fin_cases j
      · exact (by decide : (3 : Fin 7) ≠ 5) (l.injective h)
      · exact (by decide : (4 : Fin 7) ≠ 5) (l.injective h)
      · exact (by decide : (6 : Fin 7) ≠ 5) (l.injective h)
    rw [hframe _ he]
    simp [U, show l 5 ≠ l 3 from fun h => (by decide : (5 : Fin 7) ≠ 3) (l.injective h), h₅]
  · rw [hp₂] at ht₂
    have hU : U (l 6) = S (l 6) := update_of_ne
      (fun h => (by decide : (6 : Fin 7) ≠ 3) (l.injective h)) _ _
    rw [hU, ← hsnd] at ht₂
    exact ht₂
  · intro i
    have he : templateNameRegister l i ∉ Set.range p := by
      rintro ⟨j, h⟩
      fin_cases j
      · exact templateName_ne l i 3 (by decide) h.symm
      · exact templateName_ne l i 4 (by decide) h.symm
      · exact templateName_ne l i 6 (by decide) h.symm
    rw [hframe _ he]
    exact update_of_ne (templateName_ne l i 3 (by decide)) _ _
  · intro k hk
    have he : k ∉ Set.range p := fun ⟨j, h⟩ => hk ⟨templatePrintIndices j, h⟩
    rw [hframe _ he]
    exact update_of_ne (fun h => hk ⟨3, h.symm⟩) _ _

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
