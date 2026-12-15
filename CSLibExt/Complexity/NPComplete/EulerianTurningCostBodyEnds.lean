/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSlotTrace
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTerminalInventory
import Mathlib.Data.Fintype.Fin

/-!
# Pairing the external ends of each variable ring

The terminals are exactly the clause sides and the apex ports. The alternating matching in each
uniformly set ring therefore induces a fixed-point-free involution on this disjoint union. A
false literal pairs its own clause sides. Each side of a true literal instead pairs to an apex
port, because adjacent clause slots cannot belong to two different occurrences.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- A labeled external end, either a side of a clause corner or the variable end of a spoke. -/
abbrev ExternalEnd := (φ.Corner × Fin 2) ⊕ φ.ApexPort

/-- The original cyclic slot occupied by an external end. -/
def externalSlot : φ.ExternalEnd → φ.TerminalSlot
  | .inl (q, s) => φ.cornerSlot q s
  | .inr a => φ.apexSlot a

/-- Each external end occupies a unique slot and every slot has an external end. -/
noncomputable def externalSlotEquiv : φ.ExternalEnd ≃ φ.TerminalSlot :=
  Equiv.ofBijective φ.externalSlot ⟨by
    rintro (⟨q, s⟩ | a) (⟨r, t⟩ | b) h
    · exact congrArg Sum.inl (φ.cornerSlot_injective h)
    · exact (φ.apexTerminal_ne_cornerPort b q s (congrArg φ.terminalVertex h).symm).elim
    · exact (φ.apexTerminal_ne_cornerPort a r t (congrArg φ.terminalVertex h)).elim
    · exact congrArg Sum.inr (φ.apexTerminal_injective (congrArg φ.terminalVertex h)), by
    intro p
    rcases φ.terminalVertex_clause_or_apex p with ⟨q, s, h⟩ | ⟨a, h⟩
    · exact ⟨.inl (q, s), φ.terminalVertex_injective h⟩
    · exact ⟨.inr a, φ.terminalVertex_injective h⟩⟩

private theorem junctionTerminalMate_involutive {m : ℕ} (state : Bool) :
    Function.Involutive (@junctionTerminalMate m state) := by
  rintro ⟨i, b⟩
  cases state <;> cases b <;>
    simp [junctionTerminalMate, junctionRingNext_prev, junctionRingPrev_next]

private theorem variableMate_involutive {r : ℕ} (state : Bool) :
    Function.Involutive (@variableMate r state) := by
  intro p
  apply variableTerminal_injective r
  rw [variableTerminal_mate, variableTerminal_mate, junctionTerminalMate_involutive]

private theorem variableMate_ne_self {r : ℕ} (state : Bool) (p : Fin (4 * r + 2)) :
    variableMate state p ≠ p := by
  intro h
  have hs := (variableTerminal_mate state p).symm.trans (congrArg variableTerminal h)
  have hb : Bool.not (variableTerminal p).2 = (variableTerminal p).2 := congrArg Prod.snd hs
  cases hval : (variableTerminal p).2 <;> simp [hval] at hb

/-- The mate in the original cyclic slot order. Its variable index is unchanged. -/
def terminalSlotMate (state : φ.UsedVariable → Bool) (p : φ.TerminalSlot) : φ.TerminalSlot :=
  ⟨p.1, variableMate (state p.1) p.2⟩

/-- The end joined to a given external end by its variable ring. -/
noncomputable def externalMate (state : φ.UsedVariable → Bool) (a : φ.ExternalEnd) :
    φ.ExternalEnd := φ.externalSlotEquiv.symm (φ.terminalSlotMate state (φ.externalSlotEquiv a))

/-- Taking the other end of a variable path twice returns the same end. -/
theorem externalMate_involutive (state : φ.UsedVariable → Bool) :
    Function.Involutive (φ.externalMate state) := by
  intro a
  apply φ.externalSlotEquiv.injective
  simp only [externalMate, Equiv.apply_symm_apply]
  rcases h : φ.externalSlotEquiv a with ⟨v, p⟩
  exact congrArg (fun q => (⟨v, q⟩ : φ.TerminalSlot)) (variableMate_involutive (state v) p)

/-- The ends of a variable path are different. -/
theorem externalMate_ne_self (state : φ.UsedVariable → Bool) (a : φ.ExternalEnd) :
    φ.externalMate state a ≠ a := by
  intro h
  have he := congrArg φ.externalSlotEquiv h
  simp only [externalMate, Equiv.apply_symm_apply] at he
  rcases ha : φ.externalSlotEquiv a with ⟨v, p⟩
  rw [ha] at he
  exact variableMate_ne_self (state v) p (eq_of_heq (Sigma.mk.inj he).2)

private theorem occurrence_val_eq_of_mate_val {r r' : ℕ} (hr : r = r') (i : Fin r) (j : Fin r')
    (state si sj : Bool) (a b : Fin 2)
    (h : (variableMate state (occurrencePort i si a)).val = (occurrencePort j sj b).val) :
    i.val = j.val := by
  subst r'
  have he : occurrencePort j sj b = variableMate state (occurrencePort i si a) := Fin.ext h.symm
  unfold variableMate at he
  split at he
  · exact congrArg Fin.val (occurrence_eq_of_adjacent_ports si sj a b (Or.inl he))
  · exact congrArg Fin.val (occurrence_eq_of_adjacent_ports si sj a b (Or.inr he))

/-- If a clause side is joined to a clause side, both are sides of the same corner. -/
theorem externalMate_corner_same (state : φ.UsedVariable → Bool) {q r : φ.Corner} {s t : Fin 2}
    (h : φ.externalMate state (.inl (q, s)) = .inl (r, t)) : q = r := by
  have he := congrArg φ.externalSlotEquiv h
  simp only [externalMate, Equiv.apply_symm_apply] at he
  change φ.terminalSlotMate state (φ.cornerSlot q s) = φ.cornerSlot r t at he
  have hv : φ.variableOf q = φ.variableOf r := congrArg Sigma.fst he
  have hv' := congrArg φ.occurrenceCount hv
  have hn : (variableMate (state (φ.variableOf q))
      (occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 s)).val =
        (occurrencePort (φ.occurrenceIndex r) (φ.literalAt r).2 t).val :=
    congrArg (fun p : φ.TerminalSlot => p.2.val) he
  have hi := occurrence_val_eq_of_mate_val hv' (φ.occurrenceIndex q) (φ.occurrenceIndex r)
    (state (φ.variableOf q)) (φ.literalAt q).2 (φ.literalAt r).2 s t hn
  have hl := congrArg (fun v : φ.UsedVariable => φ.occurrences v.val) hv
  have hq := List.getElem?_idxOf ((φ.mem_occurrences (φ.variableOf q).val q).mpr rfl)
  have hr := List.getElem?_idxOf ((φ.mem_occurrences (φ.variableOf r).val r).mpr rfl)
  have ht := congrArg₂ (fun (l : List φ.Corner) (k : ℕ) => l[k]?) hl hi
  exact Option.some.inj (hq.symm.trans (ht.trans hr))

/-- The two sides of a corner mate precisely when its literal is false. -/
theorem externalMate_corner_pair_iff (state : φ.UsedVariable → Bool) (q : φ.Corner) :
    φ.externalMate state (.inl (q, 0)) = .inl (q, 1) ↔
      state (φ.variableOf q) ≠ (φ.literalAt q).2 := by
  rw [← φ.externalSlotEquiv.apply_eq_iff_eq]
  simp only [externalMate, Equiv.apply_symm_apply]
  change φ.terminalSlotMate state (φ.cornerSlot q 0) = φ.cornerSlot q 1 ↔ _
  rw [← variableMate_occurrence_pair_iff (φ.occurrenceIndex q) (state (φ.variableOf q))
    (φ.literalAt q).2]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2,
    fun h => congrArg (fun p => (⟨φ.variableOf q, p⟩ : φ.TerminalSlot)) h⟩

private theorem opposite_sides {s t : Fin 2} (h : s ≠ t) :
    (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hf : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  exact hf s t h

/-- Both sides of a true literal are joined to apex ports. -/
theorem externalMate_corner_of_true (state : φ.UsedVariable → Bool) (q : φ.Corner) (s : Fin 2)
    (htrue : state (φ.variableOf q) = (φ.literalAt q).2) :
    ∃ a : φ.ApexPort, φ.externalMate state (.inl (q, s)) = .inr a := by
  cases h : φ.externalMate state (.inl (q, s)) with
  | inr a => exact ⟨a, rfl⟩
  | inl side =>
    obtain ⟨r, t⟩ := side
    have hqr := φ.externalMate_corner_same state h
    subst r
    have hst : s ≠ t := fun he => φ.externalMate_ne_self state _ (he.symm ▸ h)
    have h01 : φ.externalMate state (.inl (q, 0)) = .inl (q, 1) := by
      rcases opposite_sides hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · have he := congrArg (φ.externalMate state) h
        rw [φ.externalMate_involutive state] at he
        exact he.symm
    exact False.elim ((φ.externalMate_corner_pair_iff state q).mp h01 htrue)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
