/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryFields

/-!
# Appending one canonical numeric row to a framed list

Print the numeric fields in their specified order. Move the resulting reverse word to empty
scratch, then frame it into the reverse list accumulator. The list may already contain rows:
its size does not affect the time needed to append this row.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Print a row and push its frame onto an accumulator distinct from the field workspace. -/
noncomputable def emitUnaryRow (l : Fin 4 ↪ K) (fields : UnaryFields l) (out : K) :
    Program K Unit :=
  bind (writeUnaryFields l fields) fun _ =>
    bind (move (l 3) (l 0)) fun _ => frame (l 0) out

omit [DecidableEq K] in
private theorem fieldsWord_length_le (l : Fin 4 ↪ K) (fields : UnaryFields l) (S : Store K) (N : ℕ)
    (h : ∀ p ∈ fields, (S p.1.val).length ≤ N) :
    (fieldsWord fields S).length ≤ fields.length * (2 * N + 1) := by
  induction fields with
  | nil => simp [fieldsWord]
  | cons p fs ih =>
    have hn := (encodeNat_length_le_value (S p.1.val).length).trans (h p List.mem_cons_self)
    have hp : (unaryFieldWord p.2 (S p.1.val).length).length ≤ 2 * N + 1 := by
      by_cases hf : p.2 = true
      · rw [unaryFieldWord, ite_eq_left hf, length_delimit]
        omega
      · rw [unaryFieldWord, ite_eq_right hf]
        omega
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (unaryFieldWord p.2 (S p.1.val).length ++ fieldsWord fs S).length ≤
      (fs.length + 1) * (2 * N + 1)
    rw [List.length_append, Nat.succ_mul]
    exact (Nat.add_le_add hp ht).trans_eq (Nat.add_comm _ _)

/-- Append the exact canonical row, in reverse list order. The original field registers and the
workspace are restored. The bound charges converting every field and writing the row twice. -/
theorem emitUnaryRow_run (l : Fin 4 ↪ K) (fields : UnaryFields l) (out : K) (S : Store K) (N : ℕ)
    (ho : out ∉ Set.range l) (he : ∀ i : Fin 4, S (l i) = [])
    (hv : ∀ p ∈ fields, S p.1.val = cnt true (S p.1.val).length ∧ (S p.1.val).length ≤ N) :
    Works (emitUnaryRow l fields out)
      (fields.length * (N * (2 * N + 3) + 6 * N + 5) + 3) S
      (some ((), update S out ((delimit (fieldsWord fields S)).reverse ++ S out))) := by
  let w := fieldsWord fields S
  let T := update S (l 3) w.reverse
  let U := update S (l 0) w
  have hout (i : Fin 4) : out ≠ l i := fun e => ho ⟨i, e.symm⟩
  have h30 : l 3 ≠ l 0 := fun e => (by decide : (3 : Fin 4) ≠ 0) (l.injective e)
  have hp := writeUnaryFields_run l fields S N (he 0) (he 1) (he 2) hv
  rw [he 3, List.append_nil] at hp
  have hT3 : T (l 3) = w.reverse := update_self _ _ _
  have hT0 : T (l 0) = [] := (update_of_ne h30.symm _ _).trans (he 0)
  have hMove := move_run (l 3) (l 0) h30 T
  have hMoved : setTwo T (l 3) (l 0) [] w = U := by
    dsimp only [T, U, setTwo]
    rw [update_idem, ← he 3, update_eq_self]
  rw [hT3, hT0, List.length_reverse, List.reverse_reverse, List.append_nil, hMoved] at hMove
  have hU0 : U (l 0) = w := update_self _ _ _
  have hUout : U out = S out := update_of_ne (hout 0) _ _
  have hFrame := frame_run (l 0) out (hout 0).symm U
  have hFinal : setTwo U (l 0) out [] ((delimit w).reverse ++ S out) =
      update S out ((delimit w).reverse ++ S out) := by
    dsimp only [U, setTwo]
    rw [update_idem, ← he 0, update_eq_self]
  rw [hU0, hUout, hFinal] at hFrame
  have hr := bind_some (q := fun _ => bind (move (l 3) (l 0)) (fun _ => frame (l 0) out))
    hp (bind_some (q := fun _ => frame (l 0) out) hMove hFrame)
  refine hr.mono ?_
  have hlen := fieldsWord_length_le l fields S N (fun p hp => (hv p hp).2)
  let B := N * (2 * N + 3) + 2 * N + 3
  let M := 2 * N + 1
  change fields.length * B + 1 + (w.length + 1 + (w.length + 1)) ≤ _
  have hB : N * (2 * N + 3) + 6 * N + 5 = B + 2 * M := by dsimp only [B, M]; omega
  rw [hB, Nat.mul_add fields.length B (2 * M), ← Nat.mul_assoc fields.length 2 M,
    Nat.mul_comm fields.length 2, Nat.mul_assoc 2 fields.length M]
  change w.length ≤ fields.length * M at hlen
  have htwo := Nat.mul_le_mul_left 2 hlen
  omega

end Cslib.Complexity.PolynomialEncoding.StackWords
