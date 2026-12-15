/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLoadedNames

/-!
# The first stage of clause preparation

Reading and filling consume the clause payload and store three bounded shifted name words.
The next stage can use their equality table without needing access to the original clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The name of the register for one input literal in the full layout. -/
def clauseRegister (l : Fin 12 ↪ K) (i : Fin 3) : K := l ⟨3 + i.val, by have := i.isLt; omega⟩

/-- The full-layout invariant after parsing and filling the names. -/
structure ClauseLoaded (l : Fin 12 ↪ K) (cs : List (ℕ × Bool)) (S U : Store K) : Prop where
  /-- Each slot holds its shifted canonical name. -/
  names (i : Fin 3) : U (clauseRegister l i) = encodeNat (clauseNames cs i + 3)
  /-- The input field and the reader's scratch are now empty. -/
  low (j : Fin 12) : j.val < 3 → U (l j) = []
  /-- Higher work stacks are still unoccupied. -/
  high (j : Fin 12) : 6 ≤ j.val → U (l j) = []
  /-- No stack outside this layout has been modified. -/
  unmodified (k : K) : k ∉ Set.range l → U k = S k

/-- The reading and filling code supplies the original clause signs and the loaded state in
bounded actual TM2 time. -/
theorem readAndFillClause_run (l : Fin 12 ↪ K) (S : Store K) (cs : List (ℕ × Bool))
    (hw : cs.length ≤ 3) (hs : S (l 0) = bitEncode cs)
    (hempty : ∀ i : Fin 12, i ≠ 0 → S (l i) = []) :
    ∃ U, Works (readAndFillClause l) (32 * (S (l 0)).length + 89) S
      (some (clauseSigns cs, U)) ∧ ClauseLoaded l cs S U := by
  let reader := shiftedLayout l 0 6 (by decide)
  let Q := (shortClauseResult reader cs S).2
  let U := fillNamesResult reader (clauseSigns cs) (List.finRange 3) Q
  have hNameIdx (i : Fin 3) : nameLocation reader i = clauseRegister l i := by
    apply congrArg l
    apply Fin.ext
    change 0 + (3 + i.val) = 3 + i.val
    omega
  have hFresh (i : Fin 3) : S (nameLocation reader i) = [] := by
    rw [hNameIdx]
    exact hempty _ (fun h => by have hh := congrArg Fin.val h; change 3 + i.val = 0 at hh; omega)
  have hRead := readShortClause_run reader cs S hw hs (hempty 1 (by decide))
    (hempty 2 (by decide)) hFresh
  have heRead : shortClauseResult reader cs S = (clauseSigns cs, Q) :=
    Prod.ext (shortClauseResult_signs reader cs S hw) rfl
  rw [heRead] at hRead
  have hFill : Works (fillNames reader (clauseSigns cs) (List.finRange 3)) 4 Q (some ((), U)) := by
    simpa only [List.length_finRange] using
      fillNames_run reader (clauseSigns cs) (List.finRange 3) Q
  refine ⟨U, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · have hr := bind_some (q := fun signs => bind (fillNames reader signs (List.finRange 3))
        (fun _ => pure signs)) hRead
      (bind_some (q := fun _ => pure (clauseSigns cs)) hFill (pure_run (clauseSigns cs) U))
    refine hr.mono ?_
    change 4 * (8 * (S (l 0)).length + 21) + (4 + 1) ≤ _
    omega
  · intro i
    rw [← hNameIdx]
    exact loadedName reader cs S hw hFresh i
  · intro j hj
    have hne (i : Fin 3) : l j ≠ nameLocation reader i := by
      rw [hNameIdx]
      intro he
      have hh := congrArg (fun x : Fin 12 => x.val) (l.injective he)
      change j.val = 3 + i.val at hh
      omega
    have hf : U (l j) = Q (l j) := fillNamesResult_frame reader (clauseSigns cs) _ Q hne
    rw [hf]
    have hq := shortClauseResult_scratch reader cs S hw hs
      (hempty 1 (by decide)) (hempty 2 (by decide))
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
      have hh : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hh with hh | hh | hh
      · exact Or.inl (Fin.ext hh)
      · exact Or.inr (Or.inl (Fin.ext hh))
      · exact Or.inr (Or.inr (Fin.ext hh))
    rcases hj' with rfl | rfl | rfl
    · exact hq.1
    · exact hq.2.1
    · exact hq.2.2
  · intro j hj
    have hne (i : Fin 3) : l j ≠ nameLocation reader i := by
      rw [hNameIdx]
      intro he
      have hh := congrArg (fun x : Fin 12 => x.val) (l.injective he)
      have hi := i.isLt
      change j.val = 3 + i.val at hh
      omega
    have hRange : l j ∉ Set.range reader := by
      rintro ⟨i, he⟩
      have hh := congrArg (fun x : Fin 12 => x.val) (l.injective he)
      have hi := i.isLt
      change 0 + i.val = j.val at hh
      omega
    have hr := shortClauseResult_frame reader cs S hRange
    change Q (l j) = S (l j) at hr
    rw [show U (l j) = Q (l j) from fillNamesResult_frame reader (clauseSigns cs) _ Q hne, hr]
    exact hempty j (fun h => by have hh := congrArg (fun x : Fin 12 => x.val) h; omega)
  · intro k hk
    have hne (i : Fin 3) : k ≠ nameLocation reader i := by
      rw [hNameIdx]
      exact fun h => hk ⟨_, h.symm⟩
    rw [show U k = Q k from fillNamesResult_frame reader (clauseSigns cs) _ Q hne]
    exact shortClauseResult_frame reader cs S (fun ⟨i, hi⟩ => hk ⟨_, hi⟩)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
