/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseMachine
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-!
# Reading the three slots of a bounded clause

A clause uses three name registers and three finite-control signs. Consume each literal into
its own register, shifting the name while it is there. The input-width proof ensures that after
three reads the clause is exhausted; short clauses stop immediately on the first empty check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/- Put the raw name of each of the three literals in its own stack. -/
def nameLocation (l : Fin 6 ↪ K) (i : Fin 3) : K :=
  l ⟨3 + i.val, by have := i.isLt; omega⟩

omit [DecidableEq K] in
/- **The three literal name stacks are distinct.**
An embedding of the six stack indices sends different literal positions to different
name stacks among the last three indices.

Source: derived here. -/
theorem nameLocation_injective (l : Fin 6 ↪ K) : Function.Injective (nameLocation l) := by
  intro i j h
  have he := l.injective h
  apply Fin.ext
  have hv := congrArg Fin.val he
  change 3 + i.val = 3 + j.val at hv
  omega

omit [DecidableEq K] in
/- **A literal name stack is not among the first three stacks.**
With an embedding of the six stack indices, a literal name stack cannot equal a
stack at an index whose value is less than three.

Source: derived here. -/
theorem nameLocation_ne_first (l : Fin 6 ↪ K) (i : Fin 3) (j : Fin 6) (hj : j.val < 3) :
    nameLocation l i ≠ l j := by
  intro h
  have hh := congrArg Fin.val (l.injective h)
  change 3 + i.val = j.val at hh
  omega

/- The slot number for a literal reader, taking the name from one of the last three stacks. -/
def literalIndexValue (i : Fin 3) (j : Fin 4) : Fin 6 :=
  match j.val with
  | 0 => 0
  | 1 => 1
  | 2 => ⟨3 + i.val, by have := i.isLt; omega⟩
  | _ => 2

/- The four positions of the reader's layout are distinct. -/
def literalIndex (i : Fin 3) : Fin 4 ↪ Fin 6 :=
  ⟨literalIndexValue i, by
    have hi : ∀ (i : Fin 3) (a b : Fin 4),
        literalIndexValue i a = literalIndexValue i b → a = b := by decide
    exact hi i⟩

/- Use stacks 0–2 for the clause and scratch, and one of the three name stacks for the result. -/
def literalLayout (l : Fin 6 ↪ K) (i : Fin 3) : Fin 4 ↪ K := (literalIndex i).trans l

/- Read one literal into its name slot and shift above the reserved auxiliary names. -/
noncomputable def readShifted (l : Fin 6 ↪ K) (i : Fin 3) : Program K Bool :=
  bind (readLiteral (literalLayout l i)) fun b =>
    bind (reserveName (nameLocation l i) (l 2)) fun _ => pure b

/- One read-and-shift operation uses only the named slots and preserves the encoded clause
suffix. Its time depends on input word length, not the numerical variable label. -/
theorem readShifted_run (l : Fin 6 ↪ K) (i : Fin 3) (S : Store K) (n : ℕ) (sign : Bool)
    (tail : List (ℕ × Bool)) (h₀ : S (l 0) = bitEncode ((n, sign) :: tail))
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (hn : S (nameLocation l i) = []) :
    ∃ T, Works (readShifted l i) (8 * (S (l 0)).length + 19) S (some (sign, T)) ∧
      T (l 0) = bitEncode tail ∧ T (l 1) = [] ∧ T (l 2) = [] ∧
      T (nameLocation l i) = encodeNat (n + 3) ∧
      (∀ k, k ∉ Set.range (literalLayout l i) → T k = S k) := by
  let p := literalLayout l i
  have hp₀ : p 0 = l 0 := rfl
  have hp₁ : p 1 = l 1 := rfl
  have hp₂ : p 2 = nameLocation l i := rfl
  have hp₃ : p 3 = l 2 := rfl
  obtain ⟨U, hread, hu₀, hu₁, hun, hu₂, hu⟩ := readLiteral_run p S n sign tail
    (hp₀.symm ▸ h₀) (hp₁.symm ▸ h₁) (hp₂.symm ▸ hn) (hp₃.symm ▸ h₂)
  rw [hp₀] at hu₀ hread
  rw [hp₁] at hu₁
  rw [hp₂] at hun
  rw [hp₃] at hu₂
  have ha : nameLocation l i ≠ l 2 := fun h => by
    have hh := p.injective (hp₂.trans (h.trans hp₃.symm))
    exact (by decide : (2 : Fin 4) ≠ 3) hh
  have ha₀ : l 0 ≠ nameLocation l i := fun h => by
    have hh := p.injective (hp₀.trans (h.trans hp₂.symm))
    exact (by decide : (0 : Fin 4) ≠ 2) hh
  have ha₁ : l 1 ≠ nameLocation l i := fun h => by
    have hh := p.injective (hp₁.trans (h.trans hp₂.symm))
    exact (by decide : (1 : Fin 4) ≠ 2) hh
  let T := update U (nameLocation l i) (encodeNat (n + 3))
  have hshift := reserveName_run _ _ ha U n hun hu₂
  have hbound : (U (nameLocation l i)).length ≤ (S (l 0)).length := by
    rw [hun, h₀]
    change (encodeNat n).length ≤
      (delimit (delimit (encodeNat n) ++ [sign]) ++ bitEncode tail).length
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  refine ⟨T, ?_, by simp [T, ha₀, hu₀], by simp [T, ha₁, hu₁], by simp [T, ha.symm, hu₂],
    by simp [T], ?_⟩
  · unfold readShifted
    refine (bind_some hread
      (bind_some (q := fun _ => pure sign) hshift (pure_run sign T))).mono ?_
    omega
  · intro k hk
    have hne : k ≠ nameLocation l i := fun h => hk ⟨2, hp₂.trans h.symm⟩
    change update U (nameLocation l i) (encodeNat (n + 3)) k = S k
    rw [update_of_ne hne]
    exact hu k hk

/- Read the listed name slots, returning their signs in finite control. If the remaining
clause is empty, leave the other signs alone and return immediately. -/
noncomputable def readSlots (l : Fin 6 ↪ K) : List (Fin 3) →
    (Fin 3 → Option Bool) → Program K (Fin 3 → Option Bool)
  | [], signs => pure signs
  | i :: is, signs => bind (empty (l 0)) fun stop =>
    if stop then pure signs else bind (readShifted l i) fun sign =>
      readSlots l is (update signs i (some sign))

/- Read a canonical clause of at most three literals into the three reserved name slots. -/
noncomputable def readShortClause (l : Fin 6 ↪ K) : Program K (Fin 3 → Option Bool) :=
  readSlots l (List.finRange 3) (fun _ => none)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
