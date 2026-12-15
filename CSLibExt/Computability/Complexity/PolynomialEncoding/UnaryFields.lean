/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryField

/-!
# Serializing a row of generated numeric fields

The field selection is a fixed list of stack names and framing flags, so no input-sized
register file is needed. Each individual field is produced by the verified unary conversion.
A row is then framed as one element of the edge or cost list.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The unary input and the four working positions used to print one field. -/
def fieldLayout (input : K) (l : Fin 4 ↪ K) (hi : input ∉ Set.range l) : Fin 5 ↪ K where
  toFun i := if h : i.val = 0 then input else l ⟨i.val - 1, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · simp only [dite_eq_left hi0, dite_eq_right hj0] at h
      exact (hi ⟨_, h.symm⟩).elim
    · simp only [dite_eq_right hi0, dite_eq_left hj0] at h
      exact (hi ⟨_, h⟩).elim
    · simp only [dite_eq_right hi0, dite_eq_right hj0] at h
      have he := congrArg (fun x : Fin 4 => x.val) (l.injective h)
      apply Fin.ext
      change i.val - 1 = j.val - 1 at he
      omega

/-- A field plan gives a read-only unary register and whether to delimit that field. -/
abbrev UnaryFields (l : Fin 4 ↪ K) := List ({k : K // k ∉ Set.range l} × Bool)

/-- Sequentially write all fields in the row. The reverse row is in slot 3. -/
noncomputable def writeUnaryFields (l : Fin 4 ↪ K) : UnaryFields l → Program K Unit
  | [] => pure ()
  | (k, framed) :: fields => bind (writeUnaryField (fieldLayout k.val l k.prop) framed)
      (fun _ => writeUnaryFields l fields)

/-- The forward word of all the requested numeric fields. -/
def fieldsWord {l : Fin 4 ↪ K} (fields : UnaryFields l) (S : Store K) : List Bool :=
  fields.flatMap fun (k, framed) => unaryFieldWord framed (S k.val).length

/-- The field printer preserves every register apart from the reverse row accumulator. -/
theorem writeUnaryFields_run (l : Fin 4 ↪ K) (fields : UnaryFields l) (S : Store K) (N : ℕ)
    (h₀ : S (l 0) = []) (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (hv : ∀ p ∈ fields, S p.1.val = cnt true (S p.1.val).length ∧ (S p.1.val).length ≤ N) :
    Works (writeUnaryFields l fields) (fields.length * (N * (2 * N + 3) + 2 * N + 3) + 1)
      S (some ((), update S (l 3) ((fieldsWord fields S).reverse ++ S (l 3)))) := by
  let B := N * (2 * N + 3) + 2 * N + 3
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  induction fields generalizing S with
  | nil =>
    simpa only [writeUnaryFields, List.length_nil, fieldsWord, List.flatMap_nil, List.reverse_nil,
      List.nil_append, zero_mul, zero_add, update_eq_self] using pure_run () S
  | cons p fs ih =>
    obtain ⟨k, framed⟩ := p
    let v := (S k.val).length
    let w := unaryFieldWord framed v
    let T := update S (l 3) (w.reverse ++ S (l 3))
    obtain ⟨hEnc, hN⟩ := hv (k, framed) List.mem_cons_self
    have h := writeUnaryField_run (fieldLayout k.val l k.prop) framed S v hEnc h₀ h₁ h₂
    have hHead : Works (writeUnaryField (fieldLayout k.val l k.prop) framed) B
        S (some ((), T)) := by
      refine h.mono ?_
      change v ≤ N at hN
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul hN (by omega)) (Nat.mul_le_mul_left 2 hN)) 3
    have hKey (j : {k : K // k ∉ Set.range l}) : T j.val = S j.val :=
      update_of_ne (fun e => j.prop ⟨3, e.symm⟩) _ _
    have hRest := ih T ((update_of_ne (ne (by decide)) _ _).trans h₀)
      ((update_of_ne (ne (by decide)) _ _).trans h₁)
      ((update_of_ne (ne (by decide)) _ _).trans h₂) (fun p hp => by
        rw [hKey]
        exact hv p (List.mem_cons_of_mem _ hp))
    have hSame : fieldsWord fs T = fieldsWord fs S := by
      unfold fieldsWord
      apply List.flatMap_congr
      intro p _
      exact congrArg (unaryFieldWord p.2 ∘ List.length) (hKey p.1)
    have hAcc : T (l 3) = w.reverse ++ S (l 3) := update_self _ _ _
    have hStore : update T (l 3) ((fieldsWord fs T).reverse ++ T (l 3)) =
        update S (l 3) ((fieldsWord ((k, framed) :: fs) S).reverse ++ S (l 3)) := by
      rw [hSame, hAcc]
      simp only [T, update_idem, fieldsWord, List.flatMap_cons, List.reverse_append,
        List.append_assoc, w, v]
    rw [hStore] at hRest
    have hBoth := bind_some (q := fun _ => writeUnaryFields l fs) hHead hRest
    refine hBoth.mono ?_
    change B + (fs.length * B + 1) ≤ (fs.length + 1) * B + 1
    rw [Nat.succ_mul]
    omega

end Cslib.Complexity.PolynomialEncoding.StackWords
