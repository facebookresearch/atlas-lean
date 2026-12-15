/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLiteralMachine
import CSLibExt.Computability.CookLevin

/-!
# Reading a literal in a framed clause

Read the outer list frame and then the binary-name field of the literal. Its sign is one bit.
The routine returns the sign in finite control and retains the raw binary name in a stack. It
leaves both scratch stacks empty and does not decode the name as a numerical loop counter.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Consume one literal from slot 0, returning its sign and writing the name to slot 2.
Slots 1 and 3 are temporary. -/
noncomputable def readLiteral (l : Fin 4 ↪ K) : Program K Bool :=
  bind (splitFrame (l 0) (l 1) (l 3)) fun _ =>
    bind (splitFrame (l 1) (l 2) (l 3)) fun _ =>
      bind (pop (l 1)) fun s => s.elim fail pure

/-- The code consumes one canonical literal from a clause, preserving its remainder and all
unrelated stacks. Its byte cost is linear in the input clause's encoded length. -/
theorem readLiteral_run (l : Fin 4 ↪ K) (S : Store K) (n : ℕ) (sign : Bool)
    (tail : List (ℕ × Bool)) (h₀ : S (l 0) = bitEncode ((n, sign) :: tail))
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) :
    ∃ T, Works (readLiteral l) (2 * (S (l 0)).length + 6) S (some (sign, T)) ∧
      T (l 0) = bitEncode tail ∧ T (l 1) = [] ∧ T (l 2) = encodeNat n ∧ T (l 3) = [] ∧
      (∀ k, k ∉ Set.range l → T k = S k) := by
  let w := bitEncode (n, sign)
  let A := setTwo S (l 0) (l 1) (bitEncode tail) w
  let B := setTwo A (l 1) (l 2) [sign] (encodeNat n)
  let T := update B (l 1) []
  have hn {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  have hn' {i : Fin 4} {k : K} (h : k ∉ Set.range l) : k ≠ l i :=
    fun e => h ⟨i, e.symm⟩
  have hform : S (l 0) = delimit w ++ bitEncode tail := h₀
  have hword : w = delimit (encodeNat n) ++ [sign] := rfl
  have hr₁ : Works (splitFrame (l 0) (l 1) (l 3)) ((S (l 0)).length + 2) S
      (some ((), A)) := by
    have r := splitFrame_run (l 0) (l 1) (l 3) (hn (by decide)) (hn (by decide))
      (hn (by decide)) S h₃
    have h := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hform
    simpa [h, h₁, A] using r
  have hA₁ : A (l 1) = w := by simp [A, setTwo]
  have hA₂ : A (l 2) = [] := by
    simp [A, setTwo, h₂, hn (show (2 : Fin 4) ≠ 0 by decide), hn (show (2 : Fin 4) ≠ 1 by decide)]
  have hA₃ : A (l 3) = [] := by
    simp [A, setTwo, h₃, hn (show (3 : Fin 4) ≠ 0 by decide), hn (show (3 : Fin 4) ≠ 1 by decide)]
  have hr₂ : Works (splitFrame (l 1) (l 2) (l 3)) (w.length + 2) A (some ((), B)) := by
    have r := splitFrame_run (l 1) (l 2) (l 3) (hn (by decide)) (hn (by decide))
      (hn (by decide)) A hA₃
    rw [hA₁] at r
    have h := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hword
    simpa [h, hA₂, B] using r
  have hB₁ : B (l 1) = [sign] := by simp [B, setTwo, hn (show (1 : Fin 4) ≠ 2 by decide)]
  have hr₃ : Works (pop (l 1)) 1 B (some (some sign, T)) := by
    simpa [T, hB₁] using pop_run (l 1) B
  have hlen : w.length ≤ (S (l 0)).length := by
    rw [hform, List.length_append, length_delimit]
    omega
  refine ⟨T, ?_, ?_, by simp [T], ?_, ?_, ?_⟩
  · unfold readLiteral
    have hpop := bind_some (q := fun s : Option Bool => s.elim fail pure) hr₃ (pure_run sign T)
    refine (bind_some hr₁ (bind_some hr₂ hpop)).mono ?_
    omega
  · simp [T, B, A, setTwo, hn (show (0 : Fin 4) ≠ 1 by decide), hn (show (0 : Fin 4) ≠ 2 by decide)]
  · simp [T, B, setTwo, hn (show (2 : Fin 4) ≠ 1 by decide)]
  · simp [T, B, setTwo, hA₃, hn (show (3 : Fin 4) ≠ 1 by decide),
      hn (show (3 : Fin 4) ≠ 2 by decide)]
  · intro k hk
    simp only [T, B, A, setTwo, update_of_ne (hn' hk)]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
