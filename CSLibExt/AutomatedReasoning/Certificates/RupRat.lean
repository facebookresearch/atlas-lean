/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.UnitPropagation.Basic
public import CSLibExt.Logics.Propositional.CNF.Resolution
public import Mathlib.Data.List.Dedup

import CSLibExt.Logics.Propositional.CNF.RestrictionCons

/-!
# RUP and RAT clauses

Reverse unit propagation (RUP) tests for a propagation conflict after adding the negation of
each literal of the proposed clause as a unit. Pivoted resolution asymmetric tautology (RAT)
requires that the resolvent with every formula clause containing the complementary pivot be RUP.
The equivalent checker formulation keeps the pivot in the tested clause. These are predicates
on clauses, not checks of a particular sequence of LRAT hints.

## References

- Luís Cruz-Filipe, Marijn Heule, Warren Hunt, Matt Kaufmann, and Peter Schneider-Kamp,
  *Efficient Certified RAT Verification*, CADE 2017, LNCS 10395, Springer, §2
  (unit propagation, AT, and the checker clause): https://www.cs.cmu.edu/~mheule/publications/lrat.pdf
- Matti Järvisalo, Marijn Heule, and Armin Biere, *Inprocessing Rules*, IJCAR 2012,
  LNCS 7364, Springer, §2 and Definition 3(ii) (resolvents, the two equivalence notions,
  and the pivoted part of the resolution variant): https://fmv.jku.at/papers/JarvisaloHeuleBiere-IJCAR12.pdf
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Algorithms.SAT.UnitPropagation

/-- **Reverse unit propagation (RUP).** A clause $C$ is an asymmetric tautology (AT) with
respect to $F$ if unit propagation from $F \land \bar C$ reaches an empty clause. Each literal of
$C$ contributes a unit containing its complement, given by flipping its Boolean polarity.
Duplicate occurrences in each input clause of $F$ are discarded before propagation, so that a
clause with just one distinct literal counts as a unit. The empty clause contributes no units.
See *Efficient Certified RAT Verification*, §2. -/
def IsRUP (F : CNF) (C : CNFClause) : Prop :=
  UPConflict (F.map List.dedup ++ C.map fun l ↦ [(l.1, !l.2)])

/-- **RUP in terms of conflict derivations.** $C$ is RUP with respect to $F$ exactly when the
formula of duplicate-free input clauses, followed by one negated unit per occurrence in $C$,
admits a unit-propagation conflict derivation. -/
theorem isRUP_iff_upConflict {F : CNF} {C : CNFClause} :
    F.IsRUP C ↔ UPConflict (F.map List.dedup ++ C.map fun l ↦ [(l.1, !l.2)]) := Iff.rfl

/-- **Resolution asymmetric tautology on a pivot.** A clause $C$ is RAT on $p$ with respect to
$F$ if $p \in C$ and, for every $D \in F$ containing $\bar p$, the resolvent
$(C \setminus \{p\}) \cup (D \setminus \{\bar p\})$ is RUP with respect to $F$. Resolution takes
its positive parent first, so the parents swap when $p$ is negative. If no $D$ contains $\bar p$,
only pivot membership is required; the empty clause has no pivot. This is the pivoted condition
of *Inprocessing Rules*, Definition 3(ii), with the property AT. -/
def IsRAT (F : CNF) (C : CNFClause) (p : Nat × Bool) : Prop :=
  p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D →
    F.IsRUP (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C)

/-- **Pivoted RAT in terms of resolvents.** $C$ is RAT on $p$ with respect to $F$ exactly when
$p$ occurs in $C$ and each clause of $F$ containing its complement gives a RUP resolvent. The
positive parent is $C$ for a positive pivot and the formula clause for a negative pivot. -/
theorem isRAT_iff_resolvent {F : CNF} {C : CNFClause} {p : Nat × Bool} :
    F.IsRAT C p ↔ p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D →
      F.IsRUP (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C) := Iff.rfl

/-- **Logical equivalence of CNF formulas.** $F$ and $G$ are logically equivalent if every
Boolean assignment to the natural-number variables satisfies $F$ exactly when it satisfies $G$.
See *Inprocessing Rules*, §2. -/
def LogicallyEquivalent (F G : CNF) : Prop :=
  ∀ assignment : Nat → Bool, F.Satisfies assignment ↔ G.Satisfies assignment

/-- **Logical equivalence via assignments.** Two CNF formulas are logically equivalent exactly
when each Boolean assignment satisfies either both formulas or neither. -/
theorem logicallyEquivalent_iff {F G : CNF} :
    F.LogicallyEquivalent G ↔
      ∀ assignment : Nat → Bool, F.Satisfies assignment ↔ G.Satisfies assignment := Iff.rfl

/-- **Satisfiability equivalence of CNF formulas.** $F$ and $G$ are satisfiability-equivalent if
both are satisfiable or both are unsatisfiable. Satisfying assignments need not coincide.
See *Inprocessing Rules*, §2. -/
def SatEquivalent (F G : CNF) : Prop := CNFSat F ↔ CNFSat G

/-- **Satisfiability equivalence via satisfiability.** $F$ and $G$ are satisfiability-equivalent
exactly when satisfiability of each formula implies satisfiability of the other. -/
theorem satEquivalent_iff {F G : CNF} : F.SatEquivalent G ↔ (CNFSat F ↔ CNFSat G) := Iff.rfl

private theorem upConflict_mono {F G : CNF} (h : UPConflict F) (hsub : F ⊆ G) : UPConflict G := by
  induction h generalizing G with
  | empty _ hnil => exact .empty G (hsub hnil)
  | step _ l hl _ ih =>
    refine .step G l (hsub hl) (ih ?_)
    intro D hD
    obtain ⟨E, hE, hnot, heq⟩ := mem_restrict_iff.mp hD
    exact mem_restrict_iff.mpr ⟨E, hsub hE, hnot, heq⟩

private theorem restrict_comm {l m : Nat × Bool} (hne : l.1 ≠ m.1) (F : CNF) :
    (F.restrict l).restrict m = (F.restrict m).restrict l := by
  induction F with
  | nil => simp
  | cons D F ih =>
    by_cases hlD : l ∈ D <;> by_cases hmD : m ∈ D <;>
      simp [hlD, hmD, hne, Ne.symm hne, ih, CNFClause.restrict, List.filter_filter, Bool.and_comm]

-- Fixing a literal cannot destroy a propagation conflict: a step on that variable is
-- either already performed or immediately contradictory, and other steps commute.
private theorem upConflict_restrict {F : CNF} (h : UPConflict F) (l : Nat × Bool) :
    UPConflict (F.restrict l) := by
  induction h with
  | empty F hnil =>
    exact .empty _ (mem_restrict_iff.mpr ⟨[], hnil, by simp, by simp⟩)
  | step F m hm hrest ih =>
    by_cases heq : m = l
    · subst m
      exact hrest
    have hnot : l ∉ [m] := by simpa [eq_comm] using heq
    by_cases hx : m.1 = l.1
    · exact .empty _ (mem_restrict_iff.mpr ⟨[m], hm, hnot, by simp [hx]⟩)
    · refine .step _ m (mem_restrict_iff.mpr ⟨[m], hm, hnot, by simp [hx]⟩) ?_
      rw [restrict_comm (Ne.symm hx)]
      exact ih

-- The complementary units either expose the remaining literal or already yield a conflict.
-- Thus a conflict obtained with the extra unit can also be obtained without it.
private theorem upConflict_of_forced_unit {F : CNF} {D : CNFClause} {p : Nat × Bool}
    (hD : D ∈ F) (hN : D.Nodup) (hp : p ∈ D)
    (hneg : ∀ m ∈ D, m ≠ p → [(m.1, !m.2)] ∈ F)
    (h : UPConflict ([p] :: F)) : UPConflict F := by
  by_cases hpF : [p] ∈ F
  · apply upConflict_mono h
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact hpF
    · exact hE
  by_cases hother : ∃ m ∈ D, m ≠ p
  · obtain ⟨m, hm, hmp⟩ := hother
    let n := (m.1, !m.2)
    have hn : [n] ∈ F := hneg m hm hmp
    have hvar : p.1 ≠ n.1 := by
      intro hv
      have hb : p.2 ≠ m.2 := fun he ↦ hmp (Prod.ext hv.symm he.symm)
      have heq : p = n := Prod.ext hv (Bool.eq_not_of_ne hb)
      exact hpF (heq.symm ▸ hn)
    by_cases hnD : n ∈ D
    · have hmF : [m] ∈ F := by
        simpa [n] using hneg n hnD (fun he ↦ hvar (congrArg Prod.fst he.symm))
      have hnot : n ∉ [m] := by
        obtain ⟨x, b⟩ := m
        cases b <;> simp [n]
      exact .step F n hn (.empty _ (mem_restrict_iff.mpr ⟨[m], hmF, hnot, by simp [n]⟩))
    · refine .step F n hn (upConflict_of_forced_unit (D := D.restrict n)
        (mem_restrict_iff.mpr ⟨D, hD, hnD, rfl⟩)
        (List.filter_sublist.nodup hN) (CNFClause.mem_restrict.mpr ⟨hp, hvar⟩) ?_ ?_)
      · intro q hq hqp
        obtain ⟨hqD, hqvar⟩ := CNFClause.mem_restrict.mp hq
        refine mem_restrict_iff.mpr ⟨_, hneg q hqD hqp, ?_, by simp [hqvar]⟩
        intro hmem
        have heq : n = (q.1, !q.2) := List.mem_singleton.mp hmem
        have hfst : (q.1, !q.2).1 = n.1 := congrArg Prod.fst heq.symm
        exact hqvar hfst
      · have hr := upConflict_restrict h n
        have hnot : n ∉ [p] := fun he ↦ hvar (congrArg Prod.fst (List.mem_singleton.mp he).symm)
        simpa only [restrict_cons, hnot, ite_false, CNFClause.restrict_cons, hvar,
          CNFClause.restrict_nil] using hr
  · have hsub : D ⊆ [p] := by
      intro m hm
      exact List.mem_singleton.mpr (not_ne_iff.mp (fun hmp ↦ hother ⟨m, hm, hmp⟩))
    have heq : D = [p] := List.Perm.eq_singleton
      ((List.perm_ext_iff_of_nodup hN (by simp)).mpr fun _ ↦
        ⟨fun hmem ↦ hsub hmem, fun hmem ↦ (List.mem_singleton.mp hmem).symm ▸ hp⟩)
    exact (hpF (heq ▸ hD)).elim
termination_by D.length
decreasing_by
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro heq
  have := List.length_filter_eq_length_iff.mp heq m hm
  simp at this

private theorem isRUP_mono {F : CNF} {C E : CNFClause} (h : F.IsRUP C) (hsub : C ⊆ E) :
    F.IsRUP E := by
  apply upConflict_mono h
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ hU
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hU
    exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hsub hl, rfl⟩)

private theorem isRUP_cons_of_complementary_clause {F : CNF} {R D : CNFClause}
    {p : Nat × Bool} (hD : D ∈ F) (hp : (p.1, !p.2) ∈ D)
    (hsub : ∀ l ∈ D, l ≠ (p.1, !p.2) → l ∈ R) (h : F.IsRUP (p :: R)) : F.IsRUP R := by
  apply upConflict_of_forced_unit (D := D.dedup) (p := (p.1, !p.2))
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨D, hD, rfl⟩)
  · exact List.nodup_dedup D
  · exact List.mem_dedup.mpr hp
  · intro l hl hne
    exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hsub l (List.mem_dedup.mp hl) hne, rfl⟩)
  · apply upConflict_mono h
    simp only [List.map_cons, List.subset_def, List.mem_append, List.mem_cons]
    tauto

/-- **The LRAT RAT condition retaining the pivot.** A clause $C$ is RAT on $p$ with respect to
$F$ exactly when $p \in C$ and, for every $D \in F$ containing $\bar p$,
$C \cup (D \setminus \{\bar p\})$ is RUP with respect to $F$. The list on the right appends the
literals of $D$ other than $\bar p$ to all of $C$, including the pivot.
This is the pivoted test of *Efficient Certified RAT Verification*, §2, not the separate AT
branch or a claim about which hint sequences the executable checker accepts. -/
theorem isRAT_iff_checker {F : CNF} {C : CNFClause} {p : Nat × Bool} :
    F.IsRAT C p ↔ p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D →
      F.IsRUP (C ++ D.filter (· ≠ (p.1, !p.2))) := by
  have check (D : CNFClause) (hD : D ∈ F) (hpD : (p.1, !p.2) ∈ D) :
      F.IsRUP (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C) ↔
      F.IsRUP (C ++ D.filter (· ≠ (p.1, !p.2))) := by
    let R := if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C
    have hmem (l : Nat × Bool) : l ∈ R ↔
        (l ∈ C ∧ l ≠ p) ∨ (l ∈ D ∧ l ≠ (p.1, !p.2)) := by
      obtain ⟨x, b⟩ := p
      cases b <;> simp [R, or_comm]
    constructor
    · intro h
      apply isRUP_mono h
      intro l hl
      simpa [List.mem_filter] using (hmem l).mp hl |>.imp_left And.left
    · intro h
      apply isRUP_cons_of_complementary_clause (R := R) hD hpD
        (fun l hl hne ↦ (hmem l).mpr (Or.inr ⟨hl, hne⟩))
      apply isRUP_mono h
      intro l hl
      rw [List.mem_append, List.mem_filter, decide_eq_true_eq] at hl
      rw [List.mem_cons, hmem]
      by_cases heq : l = p <;> tauto
  exact isRAT_iff_resolvent.trans ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun D hD hpD ↦ (check D hD hpD).mp
    (h D hD hpD)⟩, fun ⟨hp, h⟩ ↦ ⟨hp, fun D hD hpD ↦ (check D hD hpD).mpr (h D hD hpD)⟩⟩

end Cslib.Logic.LegacyPL.CNF
