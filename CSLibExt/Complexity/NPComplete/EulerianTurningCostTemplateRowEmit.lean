/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTemplateEmit

/-!
# Emitting a row of a clause template

The row is a compile-time list of requests to the literal emitter. Its raw canonical encoding
is the concatenation of the emitted literal frames. All name registers and the scratch layout
stay available for the next padding row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Compile a fixed template row into a sequence of literal emissions. -/
noncomputable def emitTemplateRow (l : Fin 7 ↪ K) : List (ℕ × Bool) → Program K Unit
  | [] => pure ()
  | lit :: row => bind (emitTemplateLiteral l lit) (fun _ => emitTemplateRow l row)

/-- The program writes the exact reverse canonical clause word and preserves the layout.
The bound counts the literal frames and their underlying shifted name bit lengths. -/
theorem emitTemplateRow_run (l : Fin 7 ↪ K) (S : Store K) (B : ℕ) (names : Fin 3 → ℕ)
    (row : List (ℕ × Bool)) (hsmall : ∀ lit ∈ row, lit.1 < 6) (hbase : 2 ≤ B)
    (hn : ∀ i, S (templateNameRegister l i) = encodeNat (names i + 3))
    (hB : ∀ i, (S (templateNameRegister l i)).length ≤ B)
    (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    ∃ T, Works (emitTemplateRow l row) ((row.length + 1) * (8 * B + 13)) S (some ((), T)) ∧
      T (l 3) = [] ∧ T (l 4) = [] ∧ T (l 5) = [] ∧
      T (l 6) = (bitEncode (row.map (instantiateTemplate names))).reverse ++ S (l 6) ∧
      (∀ i, T (templateNameRegister l i) = S (templateNameRegister l i)) ∧
      (∀ k, k ∉ Set.range l → T k = S k) := by
  induction row generalizing S with
  | nil =>
    refine ⟨S, (pure_run () S).mono (by simp), h₃, h₄, h₅, ?_, fun _ => rfl, fun _ _ => rfl⟩
    rfl
  | cons lit row ih =>
    obtain ⟨U, hU, hu₃, hu₄, hu₅, hu₆, hun, hUframe⟩ := emitTemplateLiteral_run l S B names lit
      (hsmall lit (by simp)) hbase hn hB h₃ h₄ h₅
    obtain ⟨T, hT, ht₃, ht₄, ht₅, ht₆, htn, hTframe⟩ := ih U
      (fun p hp => hsmall p (by simp [hp]))
      (fun i => (hun i).trans (hn i)) (fun i => by rw [hun]; exact hB i) hu₃ hu₄ hu₅
    refine ⟨T, ?_, ht₃, ht₄, ht₅, ?_, fun i => (htn i).trans (hun i),
      fun k hk => (hTframe k hk).trans (hUframe k hk)⟩
    · rw [emitTemplateRow]
      refine (bind_some hU hT).mono ?_
      have he : ((lit :: row).length + 1) * (8 * B + 13) =
          (8 * B + 13) + (row.length + 1) * (8 * B + 13) := by
        rw [show (lit :: row).length + 1 = 1 + (row.length + 1) by
          simp only [List.length_cons]
          omega, Nat.add_mul, one_mul]
      rw [he]
      omega
    · rw [ht₆, hu₆]
      change (bitEncode (row.map (instantiateTemplate names))).reverse ++
          ((delimit (bitEncode (instantiateTemplate names lit))).reverse ++ S (l 6)) =
        (delimit (bitEncode (instantiateTemplate names lit)) ++
          bitEncode (row.map (instantiateTemplate names))).reverse ++ S (l 6)
      rw [List.reverse_append, List.append_assoc]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
