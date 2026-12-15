/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostShortClauseReader

/-!
# The run proof for reading a bounded clause

The machine returns a finite array of signs and leaves the shifted names in their designated
stacks. The specification records exactly which stacks change and by how much the encoded
clause suffix shrinks. The bound counts the given slots and the input bit length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

omit [DecidableEq K] in
private theorem nameLocation_injective (l : Fin 6 ↪ K) : Function.Injective (nameLocation l) := by
  intro i j h
  have he := l.injective h
  apply Fin.ext
  have hv := congrArg Fin.val he
  change 3 + i.val = 3 + j.val at hv
  omega

omit [DecidableEq K] in
private theorem nameLocation_ne_first (l : Fin 6 ↪ K) (i : Fin 3) (j : Fin 6) (hj : j.val < 3) :
    nameLocation l i ≠ l j := by
  intro h
  have hh := congrArg Fin.val (l.injective h)
  change 3 + i.val = j.val at hh
  omega

private theorem readShifted_store (l : Fin 6 ↪ K) (i : Fin 3) (S T : Store K)
    (n : ℕ) (tail : List (ℕ × Bool))
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (hT₀ : T (l 0) = bitEncode tail) (hT₁ : T (l 1) = []) (hT₂ : T (l 2) = [])
    (hTn : T (nameLocation l i) = encodeNat (n + 3))
    (hT : ∀ k, k ∉ Set.range (literalLayout l i) → T k = S k) :
    T = setTwo S (l 0) (nameLocation l i) (bitEncode tail) (encodeNat (n + 3)) := by
  funext k
  by_cases hn : k = nameLocation l i
  · subst k; simpa [setTwo] using hTn
  rw [setTwo, update_of_ne hn]
  by_cases h₀ : k = l 0
  · subst k; simpa using hT₀
  rw [update_of_ne h₀]
  by_cases ha : k = l 1
  · subst k; exact hT₁.trans h₁.symm
  by_cases hb : k = l 2
  · subst k; exact hT₂.trans h₂.symm
  apply hT
  rintro ⟨j, hj⟩
  fin_cases j
  · exact h₀ hj.symm
  · exact ha hj.symm
  · exact hn hj.symm
  · exact hb hj.symm

/-- The exact signs and stacks after reading the given list of slots. -/
def readSlotsResult (l : Fin 6 ↪ K) : List (Fin 3) → List (ℕ × Bool) →
    (Fin 3 → Option Bool) → Store K → (Fin 3 → Option Bool) × Store K
  | [], _, signs, S => (signs, S)
  | _ :: _, [], signs, S => (signs, S)
  | i :: rest, (n, b) :: cs, signs, S =>
    readSlotsResult l rest cs (update signs i (some b))
      (setTwo S (l 0) (nameLocation l i) (bitEncode cs) (encodeNat (n + 3)))

/-- Reading a canonical short clause realizes the specified store updates in a bounded number
of machine steps. Scratch stacks are required to be empty, and no input name determines the
number of iterations. -/
theorem readSlots_run (l : Fin 6 ↪ K) (slots : List (Fin 3)) (cs : List (ℕ × Bool))
    (signs : Fin 3 → Option Bool) (S : Store K) (B : ℕ) (hwidth : cs.length ≤ slots.length)
    (hnd : slots.Nodup) (h₀ : S (l 0) = bitEncode cs) (hB : (S (l 0)).length ≤ B)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (hfresh : ∀ i ∈ slots, S (nameLocation l i) = []) :
    Works (readSlots l slots signs) ((slots.length + 1) * (8 * B + 21)) S
      (some (readSlotsResult l slots cs signs S)) := by
  induction slots generalizing cs S signs with
  | nil =>
    have hc : cs = [] := List.length_eq_zero_iff.mp (by simpa using hwidth)
    subst cs
    exact (pure_run signs S).mono (by simp)
  | cons i slots ih =>
    cases cs with
    | nil =>
      have hnil : S (l 0) = [] := h₀
      have hEmpty : Works (empty (l 0)) 1 S (some (true, S)) :=
        by simpa [hnil] using empty_run (l 0) S
      have hr : Works (readSlots l (i :: slots) signs) (1 + 1) S (some (signs, S)) := by
        rw [readSlots]
        exact bind_some hEmpty (pure_run signs S)
      refine hr.mono ?_
      have hh : 1 + 1 ≤ 8 * B + 21 := by omega
      exact hh.trans (Nat.le_mul_of_pos_left _ (by omega))
    | cons lit cs =>
      obtain ⟨n, b⟩ := lit
      have hform : S (l 0) = delimit (bitEncode (n, b)) ++ bitEncode cs := h₀
      have hE : (S (l 0)).isEmpty = false := by
        rw [hform]
        have hl : 0 < (delimit (bitEncode (n, b))).length := by rw [length_delimit]; omega
        cases hd : delimit (bitEncode (n, b)) with
        | nil => simp [hd] at hl
        | cons _ _ => rfl
      have hEmpty := empty_run (l 0) S
      rw [hE] at hEmpty
      obtain ⟨T, hread, hT₀, hT₁, hT₂, hTn, hT⟩ := readShifted_run l i S n b cs h₀ h₁ h₂
        (hfresh i (by simp))
      have hTe := readShifted_store l i S T n cs h₁ h₂ hT₀ hT₁ hT₂ hTn hT
      have hBT : (T (l 0)).length ≤ B := by
        rw [hT₀]
        rw [hform, List.length_append] at hB
        omega
      have hFT : ∀ j ∈ slots, T (nameLocation l j) = [] := by
        intro j hj
        have hn : j ≠ i := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hj)
        rw [hTe, setTwo, update_of_ne (fun h => hn (nameLocation_injective l h)),
          update_of_ne (nameLocation_ne_first l j 0 (by decide))]
        exact hfresh j (by simp [hj])
      have hrest : cs.length ≤ slots.length := by simp only [List.length_cons] at hwidth; omega
      have hr := ih cs (update signs i (some b)) T hrest (List.nodup_cons.mp hnd).2
        hT₀ hBT hT₁ hT₂ hFT
      have hstep : Works (readSlots l (i :: slots) signs)
          (1 + (8 * (S (l 0)).length + 19) + (slots.length + 1) * (8 * B + 21)) S
          (some (readSlotsResult l slots cs (update signs i (some b)) T)) := by
        rw [readSlots]
        refine (bind_some hEmpty (bind_some hread hr)).mono ?_
        omega
      have hspec : readSlotsResult l (i :: slots) ((n, b) :: cs) signs S =
          readSlotsResult l slots cs (update signs i (some b)) T := by
        rw [hTe]
        rfl
      rw [hspec]
      refine hstep.mono ?_
      have hlen : ((i :: slots).length + 1) * (8 * B + 21) =
          (8 * B + 21) + (slots.length + 1) * (8 * B + 21) := by
        rw [show (i :: slots).length + 1 = 1 + (slots.length + 1) by
          simp only [List.length_cons]
          omega, Nat.add_mul, one_mul]
      rw [hlen]
      omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
