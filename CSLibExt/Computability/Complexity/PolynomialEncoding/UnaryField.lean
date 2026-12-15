/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryArithmetic

/-!
# Printing generated indices as canonical natural-number fields

Counts and indices produced by bounded loops reside in unary registers. Each field is converted
to the canonical binary representation and prepended, in reverse, to a row accumulator. Product
fields are framed except at the tail. The input registers and all work registers are preserved.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Use the first four positions and preserve the injection into the larger stack layout. -/
def unaryFieldLayout (l : Fin 5 ↪ K) : Fin 4 ↪ K :=
  ⟨fun i => l ⟨i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin 5 => j.val) (l.injective h))⟩

/-- The word for one natural field; a product's left field carries a delimiter. -/
def unaryFieldWord (framed : Bool) (n : ℕ) : List Bool :=
  if framed then delimit (encodeNat n) else encodeNat n

/-- Convert the generated count in slot 0 and append it to the reverse row in slot 4.
Slots 1, 2 and 3 are zero-initialized work stacks. -/
noncomputable def writeUnaryField (l : Fin 5 ↪ K) (framed : Bool) : Program K Unit :=
  bind (unaryToBinary (unaryFieldLayout l)) fun _ =>
    if framed then frame (l 2) (l 4) else move (l 2) (l 4)

/-- The exact generated field is the only change. The bound is for generated unary data,
not for the potentially large numerical values of the original input names. -/
theorem writeUnaryField_run (l : Fin 5 ↪ K) (framed : Bool) (S : Store K) (n : ℕ)
    (h₀ : S (l 0) = cnt true n) (h₁ : S (l 1) = [])
    (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) :
    Works (writeUnaryField l framed) (n * (2 * n + 3) + 2 * n + 3) S
      (some ((), update S (l 4) ((unaryFieldWord framed n).reverse ++ S (l 4)))) := by
  let T := update S (l 2) (encodeNat n)
  have hn : l 2 ≠ l 4 := fun e => (by decide : (2 : Fin 5) ≠ 4) (l.injective e)
  have hT₂ : T (l 2) = encodeNat n := update_self _ _ _
  have hT₄ : T (l 4) = S (l 4) := update_of_ne hn.symm _ _
  have hBack : update T (l 2) [] = S := by
    dsimp only [T]
    rw [update_idem, ← h₂, update_eq_self]
  have hConvert : Works (unaryToBinary (unaryFieldLayout l)) (n * (2 * n + 3) + n + 2)
      S (some ((), T)) := unaryToBinary_run (unaryFieldLayout l) S n h₀ h₁ h₂ h₃
  have hWrite : Works (if framed then frame (l 2) (l 4) else move (l 2) (l 4))
      ((encodeNat n).length + 1) T
      (some ((), update S (l 4) ((unaryFieldWord framed n).reverse ++ S (l 4)))) := by
    cases framed
    · have h := move_run (l 2) (l 4) hn T
      simpa only [Bool.false_eq_true, ite_false, unaryFieldWord, setTwo, hT₂, hT₄, hBack] using h
    · have h := frame_run (l 2) (l 4) hn T
      simpa only [ite_true, unaryFieldWord, setTwo, hT₂, hT₄, hBack] using h
  have h := bind_some (q := fun _ => if framed then frame (l 2) (l 4) else move (l 2) (l 4))
    hConvert hWrite
  exact h.mono (by have hb := encodeNat_length_le_value n; omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
