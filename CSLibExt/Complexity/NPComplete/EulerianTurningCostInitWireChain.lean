/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireChainMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireChainSpec

/-!
# Initializing the wire traffic at the input boundary

The graph assembly supplies a ring vertex count, a generated width, and its forward switch
word. The first left switch is artificial, the first right base follows all input vertices,
and every later interior layer advances by one fewer vertex than wires.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Initializing the right base uses the width rather than the later stride. -/
def gapInputIndices : Fin 8 ↪ Fin 22 where
  toFun i := if i = 6 then 19 else if i = 7 then 6 else ⟨i.val, by have := i.isLt; omega⟩
  inj' := by decide

/-- Initialize the input pair, first right base, and later stride. -/
noncomputable def initWireChain (l : Fin 22 ↪ K) : Program K Unit :=
  bind (copy (l 19) (l 1) (l 6)) fun _ => bind (copy (l 19) (l 2) (l 6)) fun _ =>
    bind (advanceRightBase (gapInputIndices.trans l)) fun _ =>
      bind (copy (l 19) (l 21) (l 6)) (fun _ => decrementUnary (l 21))

/-- The input condition from the preceding whole-formula phases. -/
structure WireChainInput (l : Fin 22 ↪ K) (S : Store K) (base : ℕ) {n : ℕ}
    (ps : List (Fin n × Fin n)) : Prop where
  baseWord : S (l 0) = cnt true base
  widthWord : S (l 19) = cnt true n
  scheduleWord : S (l 20) = switchRecordsWord ps
  empty : ∀ i : Fin 22, i ≠ 0 → i ≠ 15 → i ≠ 19 → i ≠ 20 → S (l i) = []

/-- The initialization makes the exact first ready state and keeps the existing edge prefix. -/
theorem initWireChain_run (l : Fin 22 ↪ K) (S : Store K) (base : ℕ) {n : ℕ}
    (ps : List (Fin n × Fin n)) (h : WireChainInput l S base ps) :
    ∃ T, Works (initWireChain l) (2 * base + 8 * n + 12) S (some ((), T)) ∧
      GapReady l T (base, n, n) (base + n) ps (n - 1) ∧
      T (l 15) = S (l 15) ∧
      (∀ k, k ≠ l 1 → k ≠ l 2 → k ≠ l 3 → k ≠ l 21 → T k = S k) := by
  let p := gapInputIndices.trans l
  let A := update S (l 1) (cnt true n)
  let B := setTwo S (l 1) (l 2) (cnt true n) (cnt true n)
  let C := update B (l 3) (cnt true (base + n))
  let D := update C (l 21) (cnt true n)
  let T := update C (l 21) (cnt true (n - 1))
  have ne {i j : Fin 22} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have e (i : Fin 22) (h₀ : i ≠ 0) (h₁₅ : i ≠ 15) (h₁₉ : i ≠ 19) (h₂₀ : i ≠ 20) :=
    h.empty i h₀ h₁₅ h₁₉ h₂₀
  have hCopy₁ := addUnary_run (l 19) (l 1) (l 6) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S n 0 h.widthWord (e 1 (by decide) (by decide) (by decide) (by decide))
    (e 6 (by decide) (by decide) (by decide) (by decide))
  rw [Nat.add_zero] at hCopy₁
  have ha (i : Fin 22) (hi : i ≠ 1) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have ha₂ := (ha 2 (by decide)).trans (e 2 (by decide) (by decide) (by decide) (by decide))
  have ha₆ := (ha 6 (by decide)).trans (e 6 (by decide) (by decide) (by decide) (by decide))
  have hCopy₂ := addUnary_run (l 19) (l 2) (l 6) (ne (by decide)) (ne (by decide))
    (ne (by decide)) A n 0 ((ha 19 (by decide)).trans h.widthWord) ha₂ ha₆
  rw [Nat.add_zero] at hCopy₂
  have hb (i : Fin 22) (h₁ : i ≠ 1) (h₂ : i ≠ 2) : B (l i) = S (l i) := by
    simp only [B, setTwo, update_of_ne (ne h₁), update_of_ne (ne h₂)]
  have hb₃ := (hb 3 (by decide) (by decide)).trans
    (e 3 (by decide) (by decide) (by decide) (by decide))
  have hb₆ := (hb 6 (by decide) (by decide)).trans
    (e 6 (by decide) (by decide) (by decide) (by decide))
  have hBase := advanceRightBase_run p B base n ((hb 0 (by decide) (by decide)).trans h.baseWord)
    hb₃ ((hb 19 (by decide) (by decide)).trans h.widthWord) hb₆
  have hc (i : Fin 22) (h₁ : i ≠ 1) (h₂ : i ≠ 2) (h₃ : i ≠ 3) : C (l i) = S (l i) :=
    (update_of_ne (ne h₃) _ _).trans (hb i h₁ h₂)
  have hc₆ := (hc 6 (by decide) (by decide) (by decide)).trans
    (e 6 (by decide) (by decide) (by decide) (by decide))
  have hc₂₁ := (hc 21 (by decide) (by decide) (by decide)).trans
    (e 21 (by decide) (by decide) (by decide) (by decide))
  have hCopy₃ := addUnary_run (l 19) (l 21) (l 6) (ne (by decide)) (ne (by decide))
    (ne (by decide)) C n 0 ((hc 19 (by decide) (by decide) (by decide)).trans
      h.widthWord) hc₂₁ hc₆
  rw [Nat.add_zero] at hCopy₃
  have hDec := decrementUnary_run (l 21) D n (update_self _ _ _)
  simp only [D, update_idem] at hDec
  have hRun := bind_some (q := fun _ => bind (copy (l 19) (l 2) (l 6)) fun _ =>
    bind (advanceRightBase p) fun _ =>
      bind (copy (l 19) (l 21) (l 6)) (fun _ => decrementUnary (l 21)))
    hCopy₁ (bind_some (q := fun _ => bind (advanceRightBase p) fun _ =>
      bind (copy (l 19) (l 21) (l 6)) (fun _ => decrementUnary (l 21))) hCopy₂
      (bind_some (q := fun _ => bind (copy (l 19) (l 21) (l 6)) (fun _ => decrementUnary (l 21)))
        hBase (bind_some (q := fun _ => decrementUnary (l 21)) hCopy₃ hDec)))
  have hOutside (k : K) (h₁ : k ≠ l 1) (h₂ : k ≠ l 2) (h₃ : k ≠ l 3) (h₂₁ : k ≠ l 21) :
      T k = S k := by simp only [T, C, B, setTwo, update_of_ne h₁, update_of_ne h₂,
        update_of_ne h₃, update_of_ne h₂₁]
  have hOther (i : Fin 22) (h₁ : i ≠ 1) (h₂ : i ≠ 2) (h₃ : i ≠ 3) (h₂₁ : i ≠ 21) :
      T (l i) = S (l i) := hOutside _ (ne h₁) (ne h₂) (ne h₃) (ne h₂₁)
  refine ⟨T, hRun.mono (by omega), ?_, hOther 15 (by decide) (by decide) (by decide) (by decide),
    hOutside⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, update_self _ _ _⟩
  · refine ⟨(hOther 0 (by decide) (by decide) (by decide) (by decide)).trans h.baseWord, ?_, ?_⟩
    · change T (l 1) = cnt true n; simp [T, C, B, setTwo]
    · change T (l 2) = cnt true n; simp [T, C, B, setTwo]
  · simp [T, C]
  · exact (hOther 4 (by decide) (by decide) (by decide) (by decide)).trans
      (e 4 (by decide) (by decide) (by decide) (by decide))
  · exact (hOther 5 (by decide) (by decide) (by decide) (by decide)).trans
      (e 5 (by decide) (by decide) (by decide) (by decide))
  · intro i hi
    have h₁ : ∀ i : Fin 22, GapScratchIndex i → i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 21 := by decide
    have h₂ : ∀ i : Fin 22, GapScratchIndex i → i ≠ 0 ∧ i ≠ 15 ∧ i ≠ 19 ∧ i ≠ 20 := by decide
    obtain ⟨a, b, c, d⟩ := h₁ i hi
    obtain ⟨e₀, e₁, e₂, e₃⟩ := h₂ i hi
    exact (hOther i a b c d).trans (e i e₀ e₁ e₂ e₃)
  · exact (hOther 19 (by decide) (by decide) (by decide) (by decide)).trans h.widthWord
  · exact (hOther 20 (by decide) (by decide) (by decide) (by decide)).trans h.scheduleWord

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
