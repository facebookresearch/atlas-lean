/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRow

/-!
# Printing a nonzero turning-cost row

The sparse table contains rows `(vertex, smallerEdge, largerEdge, 1, 1)`. The indices are
separate unary registers and the fixed numerator and denominator reuse a one-mark register.
Only this row's canonical frame is added to the reverse accumulator.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Four stacks for canonical field encoding, disjoint from the four input counts. -/
def costRowWork (l : Fin 9 ↪ K) : Fin 4 ↪ K :=
  ⟨fun i => l ⟨4 + i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun k : Fin 9 => k.val) (l.injective h)))⟩

omit [DecidableEq K] in
/-- The data registers and the list accumulator are outside the row workspace. -/
theorem costOutside (l : Fin 9 ↪ K) (j : Fin 9) (hj : j.val < 4 ∨ 8 ≤ j.val) :
    l j ∉ Set.range (costRowWork l) := by
  rintro ⟨i, hi⟩
  have h := congrArg (fun k : Fin 9 => k.val) (l.injective hi)
  change 4 + i.val = j.val at h
  have hi' := i.isLt
  omega

/-- Canonical fields: the first four are delimited and the denominator is the raw final field. -/
def costLabelFields (l : Fin 9 ↪ K) : UnaryFields (costRowWork l) :=
  [(⟨l 0, costOutside l 0 (by decide)⟩, true), (⟨l 1, costOutside l 1 (by decide)⟩, true),
    (⟨l 2, costOutside l 2 (by decide)⟩, true), (⟨l 3, costOutside l 3 (by decide)⟩, true),
    (⟨l 3, costOutside l 3 (by decide)⟩, false)]

/-- Print one entry of cost one into the reverse cost-list accumulator in slot 8. -/
noncomputable def emitCostRow (l : Fin 9 ↪ K) : Program K Unit :=
  emitUnaryRow (costRowWork l) (costLabelFields l) (l 8)

/-- A verified canonical cost-list append in time polynomial in the generated labels. -/
theorem emitCostRow_run (l : Fin 9 ↪ K) (S : Store K) (v a b N : ℕ)
    (hv : v ≤ N) (ha : a ≤ N) (hb : b ≤ N) (h1 : 1 ≤ N)
    (h₀ : S (l 0) = cnt true v) (h₁ : S (l 1) = cnt true a)
    (h₂ : S (l 2) = cnt true b) (h₃ : S (l 3) = cnt true 1)
    (he : ∀ i : Fin 4, S (costRowWork l i) = []) :
    Works (emitCostRow l) (5 * (N * (2 * N + 3) + 6 * N + 5) + 3) S
      (some ((), update S (l 8)
        ((delimit (bitEncode ((v, a, b, 1, 1) : ℕ × ℕ × ℕ × ℕ × ℕ))).reverse ++ S (l 8)))) := by
  have hl (k : K) (n : ℕ) (h : S k = cnt true n) : (S k).length = n := by simp [h, cnt]
  have hf (k : K) (n : ℕ) (h : S k = cnt true n) (hn : n ≤ N) :
      S k = cnt true (S k).length ∧ (S k).length ≤ N := by
    rw [hl k n h]
    exact ⟨h, hn⟩
  have hfield : ∀ p ∈ costLabelFields l,
      S p.1.val = cnt true (S p.1.val).length ∧ (S p.1.val).length ≤ N := by
    intro p hp
    simp only [costLabelFields, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hf _ _ h₀ hv
    · exact hf _ _ h₁ ha
    · exact hf _ _ h₂ hb
    · exact hf _ _ h₃ h1
    · exact hf _ _ h₃ h1
  have h := emitUnaryRow_run (costRowWork l) (costLabelFields l) (l 8) S N
    (costOutside l 8 (by decide)) he hfield
  have hw : fieldsWord (costLabelFields l) S = bitEncode ((v, a, b, 1, 1) : ℕ × ℕ × ℕ × ℕ × ℕ) := by
    change delimit (encodeNat (S (l 0)).length) ++
      (delimit (encodeNat (S (l 1)).length) ++
        (delimit (encodeNat (S (l 2)).length) ++
          (delimit (encodeNat (S (l 3)).length) ++ (encodeNat (S (l 3)).length ++ [])))) = _
    rw [hl _ _ h₀, hl _ _ h₁, hl _ _ h₂, hl _ _ h₃, List.append_nil]
    have pair {α : Type} [BitstringEncoding α] (n : ℕ) (p : α) :
        bitEncode (n, p) = delimit (encodeNat n) ++ bitEncode p := rfl
    simp only [pair, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  rw [hw] at h
  exact h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
