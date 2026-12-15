/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Writing a canonical literal frame

Given a raw binary name and a sign in finite control, form the encoded pair and then frame it
as an item of a clause. The output is prepended to the reverse accumulator. This routine does
not inspect the numerical value represented by the name.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Consume the name at slot 0, use slot 1 for temporary framing, and write to slot 2. -/
noncomputable def writeLiteral (l : Fin 3 ↪ K) (sign : Bool) : Program K Unit :=
  bind (frame (l 0) (l 1)) fun _ =>
    bind (pushWord (l 1) [sign]) fun _ =>
      bind (move (l 1) (l 0)) fun _ => frame (l 0) (l 2)

/-- The machine emits exactly the frame for the canonical pair, with linear time in the raw
binary name length. Both source and scratch are empty on exit. -/
theorem writeLiteral_run (l : Fin 3 ↪ K) (S : Store K) (n : ℕ) (sign : Bool)
    (h₀ : S (l 0) = encodeNat n) (h₁ : S (l 1) = []) :
    ∃ T, Works (writeLiteral l sign) (6 * (S (l 0)).length + 10) S (some ((), T)) ∧
      T (l 0) = [] ∧ T (l 1) = [] ∧
      T (l 2) = (delimit (bitEncode (n, sign))).reverse ++ S (l 2) ∧
      (∀ k, k ∉ Set.range l → T k = S k) := by
  let w := S (l 0)
  let A := setTwo S (l 0) (l 1) [] ((delimit w).reverse ++ S (l 1))
  let B := update A (l 1) (sign :: A (l 1))
  let C := setTwo B (l 1) (l 0) [] ((B (l 1)).reverse ++ B (l 0))
  let T := setTwo C (l 0) (l 2) [] ((delimit (C (l 0))).reverse ++ C (l 2))
  have hn {i j : Fin 3} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  have hn' {i : Fin 3} {k : K} (h : k ∉ Set.range l) : k ≠ l i :=
    fun e => h ⟨i, e.symm⟩
  have hn01 : l 0 ≠ l 1 := hn (by decide)
  have hn02 : l 0 ≠ l 2 := hn (by decide)
  have hn12 : l 1 ≠ l 2 := hn (by decide)
  have hb₁ : B (l 1) = sign :: (delimit w).reverse := by simp [B, A, setTwo, h₁]
  have hb₀ : B (l 0) = [] := by simp [B, A, setTwo, hn01]
  have hc₀ : C (l 0) = bitEncode (n, sign) := by
    change C (l 0) = delimit (encodeNat n) ++ [sign]
    simp [C, setTwo, hb₁, hb₀, w, h₀, List.reverse_cons]
  have hc₂ : C (l 2) = S (l 2) := by
    simp [C, B, A, setTwo, hn02.symm, hn12.symm]
  have hr₁ := frame_run (l 0) (l 1) hn01 S
  have hr₂ : Works (pushWord (l 1) [sign]) 1 A (some ((), B)) := pushWord_run _ _ _
  have hr₃ := move_run (l 1) (l 0) hn01.symm B
  have hr₄ := frame_run (l 0) (l 2) hn02 C
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · unfold writeLiteral
    refine (bind_some hr₁ (bind_some hr₂ (bind_some hr₃ hr₄))).mono ?_
    rw [hb₁, hc₀]
    change (S (l 0)).length + 1 + (1 + ((sign :: (delimit w).reverse).length + 1 +
      ((delimit (encodeNat n) ++ [sign]).length + 1))) ≤ _
    simp only [List.length_cons, List.length_reverse, List.length_append, length_delimit,
      List.length_nil]
    dsimp only [w]
    rw [← h₀]
    omega
  · simp [T, setTwo, hn02]
  · simp [T, C, setTwo, hn01.symm, hn12]
  · simp [T, setTwo, hc₀, hc₂]
  · intro k hk
    simp only [T, C, B, A, setTwo, update_of_ne (hn' hk)]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
