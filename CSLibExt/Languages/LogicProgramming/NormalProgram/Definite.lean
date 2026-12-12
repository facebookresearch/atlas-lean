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

/-- A definite rule's body holds in `I` exactly when every body atom of its definite clause is
in `I`. -/
private theorem bodyHolds_iff_forall_mem_toDefiniteClause_body {r : GroundRule α}
    (hr : r.IsDefinite) (I : Set α) :
    r.BodyHolds I ↔ ∀ b ∈ (GroundRule.toDefiniteClause r).body, b ∈ I := by
  have hneg : r.neg = ∅ := hr
  simp [GroundRule.BodyHolds, GroundRule.toDefiniteClause, hneg]

/-- A definite program and its set of definite clauses have the same models among all sets of
atoms. -/
theorem isModel_iff_isModel_toDefiniteClauses {P : NormalProgram α} (hP : P.IsDefinite)
    (I : Set α) : P.IsModel I ↔ Cslib.LogicProgramming.IsModel P.toDefiniteClauses I := by
  constructor
  · rintro h _ ⟨r, hr, rfl⟩ hb
    rw [Finset.mem_coe] at hr
    exact h r hr ((bodyHolds_iff_forall_mem_toDefiniteClause_body (hP r hr) I).2 hb)
  · intro h r hr hb_body
    exact h _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hr))
      ((bodyHolds_iff_forall_mem_toDefiniteClause_body (hP r hr) I).1 hb_body)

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
    exact ⟨GroundRule.toDefiniteClause r, Set.mem_image_of_mem _ (Finset.mem_coe.mpr hr), ha,
      (bodyHolds_iff_forall_mem_toDefiniteClause_body (hP r hr) I).1 hb⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, ha, hb⟩
    rw [Finset.mem_coe] at hr
    rw [mem_immediateConsequence]
    exact ⟨r, hr, ha, (bodyHolds_iff_forall_mem_toDefiniteClause_body (hP r hr) I).2 hb⟩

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
