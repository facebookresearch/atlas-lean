/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics

/-!
# Definite normal programs as sets of definite clauses

A definite normal program has no negated body atoms. This file sends each rule to the definite
clause formed by its head and its positive body atoms, and shows that for a definite program this
changes neither the atoms, nor the models among all sets of atoms, nor the immediate-consequence
operator: `NormalProgram.IsModel` and `NormalProgram.immediateConsequence` agree with
`Cslib.LogicProgramming.IsModel` and `Cslib.LogicProgramming.immediateConsequence` of
`CSLibExt.Languages.LogicProgramming.LeastHerbrandModel` on the image. Results about definite
clause sets, such as the least Herbrand model, then apply to definite normal programs. The
correspondence needs definiteness: dropping the negated body atoms of `p ← not q` turns it into the
fact `p`, which changes `T_P`.

## Main definitions

- `GroundRule.toDefiniteClause`: the head and positive body atoms of a rule.
- `NormalProgram.toDefiniteClauses`: the definite clauses of the rules of a program.

## Main results

- `NormalProgram.isModel_iff_isModel_toDefiniteClauses`: a definite program and its definite clauses
  have the same models.
- `NormalProgram.immediateConsequence_eq_of_isDefinite`: they have the same `T_P`.
- `NormalProgram.monotone_immediateConsequence_of_isDefinite`: `T_P` of a definite program is
  monotone on sets of atoms.
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

/-- The definite clause formed by the head and the positive body atoms of `r`. Its negated body
atoms are dropped. -/
noncomputable def GroundRule.toDefiniteClause (r : GroundRule α) : DefiniteClause α where
  head := r.head
  body := r.pos.toList

namespace NormalProgram

/-- The set of definite clauses formed by the heads and positive body atoms of the rules of `P`. -/
noncomputable def toDefiniteClauses (P : NormalProgram α) : Set (DefiniteClause α) :=
  GroundRule.toDefiniteClause '' (P : Set (GroundRule α))

/-- A definite program and its set of definite clauses have the same models among all sets of
atoms. -/
theorem isModel_iff_isModel_toDefiniteClauses {P : NormalProgram α} (hP : P.IsDefinite)
    (I : Set α) : P.IsModel I ↔ Cslib.LogicProgramming.IsModel P.toDefiniteClauses I := by
  constructor
  · intro h c hc hb
    obtain ⟨r, hr_mem, hr_eq⟩ := hc
    rw [Finset.mem_coe] at hr_mem
    subst hr_eq
    have hneg : r.neg = ∅ := hP r hr_mem
    have hpos : ∀ a ∈ r.pos, a ∈ I := by
      intro a ha
      exact hb a (Finset.mem_toList.mpr ha)
    have hbody : r.BodyHolds I := by
      constructor
      · exact hpos
      · intro a ha
        rw [hneg] at ha
        exact absurd ha (Finset.notMem_empty a)
    exact h r hr_mem hbody
  · intro h r hr hb_body
    have hc : GroundRule.toDefiniteClause r ∈ P.toDefiniteClauses :=
      ⟨r, Finset.mem_coe.mpr hr, rfl⟩
    have hb : ∀ b ∈ (GroundRule.toDefiniteClause r).body, b ∈ I := by
      intro b hb_mem
      have hfin : b ∈ r.pos := Finset.mem_toList.mp hb_mem
      exact hb_body.1 b hfin
    exact h _ hc hb

/-- A definite program and its set of definite clauses have the same immediate-consequence
operator on all sets of atoms. -/
theorem immediateConsequence_eq_of_isDefinite {P : NormalProgram α} (hP : P.IsDefinite)
    (I : Set α) :
    P.immediateConsequence I =
      Cslib.LogicProgramming.immediateConsequence P.toDefiniteClauses I := by
  ext a
  constructor
  · intro h
    rw [mem_immediateConsequence] at h
    obtain ⟨r, hr, ha, hb⟩ := h
    have hc : GroundRule.toDefiniteClause r ∈ P.toDefiniteClauses :=
      ⟨r, Finset.mem_coe.mpr hr, rfl⟩
    have hb' : ∀ b ∈ (GroundRule.toDefiniteClause r).body, b ∈ I := by
      intro b hb_mem
      have hfin : b ∈ r.pos := Finset.mem_toList.mp hb_mem
      exact hb.1 b hfin
    have ha' : (GroundRule.toDefiniteClause r).head = a := ha
    exact ⟨GroundRule.toDefiniteClause r, hc, ha', hb'⟩
  · intro h
    obtain ⟨c, hc, ha, hb⟩ := h
    obtain ⟨r, hr_mem, hr_eq⟩ := hc
    rw [Finset.mem_coe] at hr_mem
    subst hr_eq
    have hneg : r.neg = ∅ := hP r hr_mem
    have hpos : ∀ a ∈ r.pos, a ∈ I := by
      intro a ha_mem
      exact hb a (Finset.mem_toList.mpr ha_mem)
    have hbody : r.BodyHolds I := by
      constructor
      · exact hpos
      · intro a ha_mem
        rw [hneg] at ha_mem
        exact absurd ha_mem (Finset.notMem_empty a)
    rw [mem_immediateConsequence]
    exact ⟨r, hr_mem, ha, hbody⟩

/-- `T_P` of a definite program is monotone on sets of atoms. -/
theorem monotone_immediateConsequence_of_isDefinite {P : NormalProgram α} (hP : P.IsDefinite) :
    Monotone P.immediateConsequence := by
  intro I J hIJ
  rw [immediateConsequence_eq_of_isDefinite hP I,
    immediateConsequence_eq_of_isDefinite hP J]
  exact (Cslib.LogicProgramming.immediateConsequence P.toDefiniteClauses).monotone'
    hIJ

end NormalProgram

end Cslib.LogicProgramming
