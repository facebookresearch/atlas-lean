/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.CDCL.Basic

/-!
# Conflict-driven clause learning as a propositional proof system

A certificate records a sequence of conflict trails and one learnable clause per trail. Its
antecedent derivations are determined by reading propagated literals backwards. This is not
the abstract transition system `CDCL.Step`: it prescribes propagation and conflict priority,
and it does not allow arbitrary resolution-derived clauses to be learned. Saved prefixes need
not be natural again under a strengthened database; the priority rules apply from the point
of backtracking onwards. Backtracking preserves the recorded reasons of the retained entries.
There is no clause deletion and no universal reduction.

Both trail entries and proof lines are stored newest first. CNF clauses are lists in this
library. The unit test ignores repeated copies of the same literal, as in set-based clauses.

## References

- [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers and
  QBF resolution* (Definitions 3.1–3.5; §7, propositional case)][beyersdorff2023qcdcl].
- [J. Nordström, *On the interplay between proof complexity and SAT solving*
  (§3 and §3.1, pp. 28–29)][nordstrom2015interplay].
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.CDCL.ProofSystem

open Cslib.Logic.LegacyPL

/-- **Unit clause on a trail.** A clause is unit with literal `l` when `l` occurs, its variable
is unassigned, and every distinct other literal is false on the trail. Repetitions of `l` do not
change the test. On a consistent trail this says that restriction leaves just the literal `l`.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definitions 3.1–3.2, no reduction)][beyersdorff2023qcdcl]. -/
def UnitAfter (entries : List TrailEntry) (l : Nat × Bool) (C : CNFClause) : Prop :=
  l ∈ C ∧ ¬ Assigns entries l.1 ∧ ∀ k ∈ C, k ≠ l → Falsifies entries k

/-- **Conflict antecedent.** A clause in the current database is a conflict antecedent if every
literal in it is false on the trail. In particular the empty input clause is already a conflict
on the empty trail.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definitions 3.1–3.2, no reduction)][beyersdorff2023qcdcl]. -/
def ConflictAntecedent (F : CNF) (entries : List TrailEntry) (C : CNFClause) : Prop :=
  C ∈ F ∧ ∀ l ∈ C, Falsifies entries l

/-- **Available unit propagation.** Some database clause is unit with an unassigned literal
on the current trail. Falsified clauses are tested separately as conflicts.

Source: derived here. -/
def UnitAvailable (F : CNF) (entries : List TrailEntry) : Prop :=
  ∃ C ∈ F, ∃ l, UnitAfter entries l C

/-- **Available conflict.** Some database clause is falsified on the current trail.

Source: derived here. -/
def ConflictAvailable (F : CNF) (entries : List TrailEntry) : Prop :=
  ∃ C, ConflictAntecedent F entries C

/-- **Admissible trail entry.** A decision sets an unassigned variable of the database. A
propagation sets the unassigned literal of a unit clause in the database and records that
clause as its reason. This relation does not impose propagation priority.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.1, any decision and no reduction)][beyersdorff2023qcdcl]. -/
inductive AdmissibleEntry (F : CNF) (older : List TrailEntry) : TrailEntry → Prop
  | decide {l : Nat × Bool} (hvar : l.1 ∈ F.vars) (hfree : ¬ Assigns older l.1) :
      AdmissibleEntry F older (.decided l)
  | propagate {l : Nat × Bool} {C : CNFClause} (hmem : C ∈ F) (hu : UnitAfter older l C) :
      AdmissibleEntry F older (.propagated l C)

/-- **Valid trail entries.** A decision assigns a variable that occurs in the database and has
not been assigned on the older prefix. A propagation records a database antecedent that is unit
on that prefix. The list stores newer entries before older ones, so appending a step in time
prepends it to the list.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.1, propositional case)][beyersdorff2023qcdcl]. -/
inductive ValidEntries (F : CNF) : List TrailEntry → Prop
  | nil : ValidEntries F []
  | cons {older : List TrailEntry} {e : TrailEntry} (hprev : ValidEntries F older)
      (hadm : AdmissibleEntry F older e) : ValidEntries F (e :: older)

/-- **Natural continuation of a trail.** From the retained prefix `keep`, append admissible
entries with no conflict present before an appended entry. A decision also requires that no
unit propagation is available. This predicate does not retest the internal steps of
`keep` and does not record the terminal conflict.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definitions 3.4–3.5)][beyersdorff2023qcdcl]. -/
inductive NaturalExtension (F : CNF) (keep : List TrailEntry) : List TrailEntry → Prop
  | retain : NaturalExtension F keep keep
  | decide {older : List TrailEntry} {l : Nat × Bool} (hprev : NaturalExtension F keep older)
      (hvar : l.1 ∈ F.vars) (hfree : ¬ Assigns older l.1)
      (hconflict : ¬ ConflictAvailable F older) (hunit : ¬ UnitAvailable F older) :
      NaturalExtension F keep (.decided l :: older)
  | propagate {older : List TrailEntry} {l : Nat × Bool} {C : CNFClause}
      (hprev : NaturalExtension F keep older) (hmem : C ∈ F) (hunit : UnitAfter older l C)
      (hconflict : ¬ ConflictAvailable F older) :
      NaturalExtension F keep (.propagated l C :: older)

/-- **CDCL proof trail.** A trail records decisions and propagations in reverse chronological
order and optionally an antecedent for a terminal conflict. Soundness and scheduling conditions
are predicates on this data.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.1)][beyersdorff2023qcdcl]. -/
structure ProofTrail where
  /-- Entries in reverse chronological order. -/
  entries : List TrailEntry
  /-- The antecedent of the final conflict, if any. -/
  conflict : Option CNFClause

/-- **Validity of a CDCL proof trail.** The entries are valid in the given clause database, and
any recorded terminal conflict has a database antecedent falsified by those entries.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.1, propositional case)][beyersdorff2023qcdcl]. -/
def ProofTrail.Valid (T : ProofTrail) (F : CNF) : Prop :=
  ValidEntries F T.entries ∧
    match T.conflict with
    | none => True
    | some C => ConflictAntecedent F T.entries C

/-- **Natural CDCL proof trail.** A given trail is natural when its entries extend the empty
trail with conflict and propagation priority. It ends by recording an available conflict, or
at a point where neither a conflict nor a propagation is available.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.4)][beyersdorff2023qcdcl]. -/
def ProofTrail.Natural (T : ProofTrail) (F : CNF) : Prop :=
  NaturalExtension F [] T.entries ∧
    match T.conflict with
    | none => ¬ ConflictAvailable F T.entries ∧ ¬ UnitAvailable F T.entries
    | some C => ConflictAntecedent F T.entries C

/-- **Backward conflict clauses.** Start at the conflict antecedent. Read the trail backwards,
skipping decisions. At a propagation, resolve with its antecedent just when the propagated
literal's complement occurs in the current clause; otherwise keep the current clause. Include
the initial conflict antecedent and each clause at which the analysis could stop.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.3, propositional case)][beyersdorff2023qcdcl];
[J. Nordström, *On the interplay between proof complexity and SAT solving*
(§3.1, p. 29)][nordstrom2015interplay]. -/
def backwardClauses : List TrailEntry → CNFClause → CNF
  | [], C => [C]
  | .decided _ :: older, C => backwardClauses older C
  | .propagated l R :: older, C =>
      C :: backwardClauses older (if (l.1, !l.2) ∈ C then resolveOn l R C else C)

/-- **Learnable clause of a conflict trail.** A valid trail ending in a conflict learns any one
clause in the sequence of backward conflict clauses.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.3)][beyersdorff2023qcdcl]. -/
def Learnable (F : CNF) (T : ProofTrail) (C : CNFClause) : Prop :=
  T.Valid F ∧ ∃ D, T.conflict = some D ∧ C ∈ backwardClauses T.entries D

private lemma backward_sound {F : CNF} {entries : List TrailEntry}
    (hT : ValidEntries F entries) {D C : CNFClause} (hD : F.ResolutionDerivable D)
    (hC : C ∈ backwardClauses entries D) : F.ResolutionDerivable C := by
  induction hT generalizing D with
  | nil =>
    have h : C = D := by simpa only [backwardClauses, List.mem_singleton] using hC
    subst C
    exact hD
  | cons olderValid hadm ih =>
    cases hadm with
    | decide => exact ih hD hC
    | propagate hR hu =>
      simp only [backwardClauses, List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact hD
      · split at hC
        next hp => exact ih (resolutionDerivable_resolveOn (.ax hR) hD hu.1 hp) hC
        next _ => exact ih hD hC

/-- **Resolution soundness of conflict learning.** Every clause learnable from a valid conflict
trail is derivable by resolution from its current clause database. The resolving antecedent
clauses are taken from the database, no weakening rule is used.

Source: derived here from
[J. Nordström, *On the interplay between proof complexity and SAT solving*
(§3.1, p. 29)][nordstrom2015interplay]. -/
theorem Learnable.resolutionDerivable {F : CNF} {T : ProofTrail} {C : CNFClause}
    (h : Learnable F T C) : F.ResolutionDerivable C := by
  obtain ⟨⟨hT, ha⟩, D, hD, hC⟩ := h
  rw [hD] at ha
  exact backward_sound hT (.ax ha.1) hC

/-- **Backtracking and restarting.** Keep a chronological prefix of the previous trail's
entries, including their reason clauses. Discard the later entries and the conflict marker,
then extend the retained prefix naturally in the current database. Retaining no entries is a
restart.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.5)][beyersdorff2023qcdcl]. -/
def Backtracks (F : CNF) (prev next : ProofTrail) : Prop :=
  ∃ dropped keep, prev.entries = dropped ++ keep ∧ NaturalExtension F keep next.entries

/-- **CDCL proof line.** A conflict trail, the clause selected for learning, and the zero-based
position of that clause in the backwards analysis. The position specifies the line's resolution
certificate, including which occurrence to use if a clause occurs more than once.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.5)][beyersdorff2023qcdcl]. -/
structure LearningLine where
  /-- The trail for the database at this line. -/
  trail : ProofTrail
  /-- The one learned clause. -/
  learned : CNFClause
  /-- Index of the selected clause in the backwards analysis, starting with the conflict. -/
  stop : Nat

/-- **Justified CDCL proof line.** The trail is valid in the current database, ends in a
conflict, and its backward resolution sequence has the selected learned clause at the
certificate's position.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definitions 3.3 and 3.5)][beyersdorff2023qcdcl]. -/
def LearningLine.Justified (line : LearningLine) (F : CNF) : Prop :=
  line.trail.Valid F ∧ ∃ D, line.trail.conflict = some D ∧
    (backwardClauses line.trail.entries D)[line.stop]? = some line.learned

/-- A justified line selects a learnable clause, by taking the occurrence in its certificate.

Source: derived here. -/
theorem LearningLine.Justified.learnable {F : CNF} {line : LearningLine}
    (h : line.Justified F) : Learnable F line.trail line.learned := by
  obtain ⟨ht, D, hD, hidx⟩ := h
  exact ⟨ht, D, hD, List.mem_of_getElem? hidx⟩

/-- **CDCL proof run.** The first conflict trail is natural. Each later trail backtracks to a
prefix of its predecessor and continues naturally, learning one clause from a conflict, with
all earlier learned clauses still in the database. Proof lines are stored newest first. A run
stops when it learns the empty clause.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.5, propositional case)][beyersdorff2023qcdcl]. -/
inductive ProofRun (F : CNF) : List LearningLine → Prop
  | first {line : LearningLine} (hn : line.trail.Natural F)
      (hl : line.Justified F) : ProofRun F [line]
  | next {prev line : LearningLine} {older : List LearningLine}
      (hprev : ProofRun F (prev :: older)) (hnonempty : prev.learned ≠ [])
      (hb : Backtracks (F ++ (prev :: older).map LearningLine.learned) prev.trail line.trail)
      (hl : line.Justified (F ++ (prev :: older).map LearningLine.learned)) :
      ProofRun F (line :: prev :: older)

/-- **Conflict-driven clause learning as a proof system.** A CDCL proof of `C` from `F` is
witnessed by a nonempty proof run with last learned clause `C`. The run fixes the trails and
learned clauses; the backwards analyses provide the per-line resolution derivations.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.5, propositional case)][beyersdorff2023qcdcl]. -/
def CDCLProof (F : CNF) (C : CNFClause) : Prop :=
  ∃ last older, ProofRun F (last :: older) ∧ last.learned = C

/-- **CDCL refutation.** A CDCL proof run whose last learned clause is the empty clause.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.5)][beyersdorff2023qcdcl]. -/
def CDCLRefutation (F : CNF) : Prop := CDCLProof F []

/-- **Soundness of the CDCL proof run.** Every recorded learned clause is resolution-derivable
from the original database, not just from the database at its line.

Source: derived here. -/
theorem ProofRun.resolutionDerivable {F : CNF} {lines : List LearningLine}
    (h : ProofRun F lines) : ∀ item ∈ lines, F.ResolutionDerivable item.learned := by
  induction h with
  | first _ hl =>
    intro item hm
    obtain rfl := List.mem_singleton.mp hm
    exact hl.learnable.resolutionDerivable
  | @next prev line older hprev hn hb hl ih =>
    intro item hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · apply hl.learnable.resolutionDerivable.trans
      intro D hD
      rcases List.mem_append.mp hD with hF | hD
      · exact .ax hF
      · obtain ⟨earlier, hEarlier, rfl⟩ := List.mem_map.mp hD
        exact ih earlier hEarlier
    · exact ih item hmem

/-- **CDCL proof gives a resolution proof.** Every clause with a CDCL proof from a formula is
resolution-derivable from that formula.

Source: derived here. -/
theorem CDCLProof.resolutionDerivable {F : CNF} {C : CNFClause} (h : CDCLProof F C) :
    F.ResolutionDerivable C := by
  obtain ⟨last, older, hr, rfl⟩ := h
  exact hr.resolutionDerivable last List.mem_cons_self

/-- **Resolution refutation from CDCL.** Every CDCL refutation yields an ordinary resolution
refutation, a derivation of the empty clause from the original formula.

Source: derived here. -/
theorem CDCLRefutation.resolutionDerivable {F : CNF} (h : CDCLRefutation F) :
    F.ResolutionDerivable [] := CDCLProof.resolutionDerivable h

/-- **Soundness of CDCL refutation.** A CNF formula with a CDCL refutation is unsatisfiable.

Source: derived here. -/
theorem CDCLRefutation.not_cnfSat {F : CNF} (h : CDCLRefutation F) : ¬ CNFSat F :=
  CNF.not_cnfSat_of_resolutionDerivable_nil h.resolutionDerivable

/-- **Size of a CDCL proof trail.** Count its assigned literals, and one more entry if it ends
in a conflict.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.1)][beyersdorff2023qcdcl]. -/
def ProofTrail.size (T : ProofTrail) : Nat :=
  T.entries.length + if T.conflict.isSome then 1 else 0

/-- **CDCL proof size.** Add up the sizes of all trails in the run, including the conflict
markers. Repeated visits to a retained prefix count again in its later trail.

Source: [O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers
and QBF resolution* (Definition 3.5)][beyersdorff2023qcdcl]. -/
def proofSize (lines : List LearningLine) : Nat :=
  (lines.map fun line => line.trail.size).sum

private lemma variable_mem_of_derivable {F : CNF} {C : CNFClause}
    (h : F.ResolutionDerivable C) {l : Nat × Bool} (hl : l ∈ C) : l.1 ∈ F.vars := by
  induction h with
  | ax hC => exact CNF.mem_vars.mpr ⟨_, hC, l.2, hl⟩
  | resolve x hC hD hxC hxD ihC ihD =>
    rcases CNFClause.mem_resolvent.mp hl with h | h
    · exact ihC h.1
    · exact ihD h.1

private lemma entries_variables {F : CNF} {t : List TrailEntry} (h : ValidEntries F t) :
    (t.map fun x => x.lit.1).Nodup ∧ ∀ v ∈ t.map (fun x => x.lit.1), v ∈ F.vars := by
  induction h with
  | nil => simp
  | @cons old e hT he ih =>
    have hentry : (¬ Assigns old e.lit.1) ∧ e.lit.1 ∈ F.vars := by
      cases he with
      | decide hv hfree => exact ⟨hfree, hv⟩
      | propagate hm hu => exact ⟨hu.2.1, variable_mem_of_derivable (.ax hm) hu.1⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨hentry.1, ih.1⟩, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hentry.2
    · exact ih.2 v hv

private lemma size_le_of_vars {F G : CNF} {T : ProofTrail} (hT : ValidEntries F T.entries)
    (hvars : F.vars ⊆ G.vars) : T.size ≤ G.vars.card + 1 := by
  obtain ⟨hn, hs⟩ := entries_variables hT
  let vs := T.entries.map fun e => e.lit.1
  have hv : vs.toFinset ⊆ G.vars := fun x hx => hvars (hs x (List.mem_toFinset.mp hx))
  have he : vs.toFinset.card = T.entries.length := by
    rw [List.toFinset_card_of_nodup hn, List.length_map]
  have ht := Finset.card_le_card hv
  rw [he] at ht
  unfold ProofTrail.size
  split <;> omega

private lemma database_vars_subset {F G : CNF} (h : ∀ C ∈ F, G.ResolutionDerivable C) :
    F.vars ⊆ G.vars := by
  intro x hx
  obtain ⟨C, hC, b, hl⟩ := CNF.mem_vars.mp hx
  exact variable_mem_of_derivable (h C hC) hl

/-- **Size bound for a CDCL proof run.** If the input has `n` distinct variables and the run
has `m` lines, the sum of trail lengths including conflict markers is at most `m * (n + 1)`.
Each variable can occur at most once per trail, and every learned clause uses only input
variables. The added `1` also covers a conflict on empty input-variable sets.

Source: derived here from the size definition in
[O. Beyersdorff and B. Böhm, *Understanding the relative strength of QBF CDCL solvers and
QBF resolution* (Definition 3.5)][beyersdorff2023qcdcl]. -/
theorem ProofRun.proofSize_le {F : CNF} {ls : List LearningLine} (h : ProofRun F ls) :
    proofSize ls ≤ ls.length * (F.vars.card + 1) := by
  induction h with
  | first hn hl =>
    simpa only [proofSize, List.map_singleton, List.sum_singleton, List.length_singleton,
      Nat.one_mul]
      using size_le_of_vars hl.1.1 (F := F) (G := F) (fun _ hx => hx)
  | @next prev item older hprev hnonempty hb hl ih =>
    have hc : (F ++ (prev :: older).map LearningLine.learned).vars ⊆ F.vars := by
      apply database_vars_subset
      intro C hC
      rcases List.mem_append.mp hC with hF | hm
      · exact .ax hF
      · obtain ⟨line, hline, rfl⟩ := List.mem_map.mp hm
        exact hprev.resolutionDerivable line hline
    have ht := size_le_of_vars hl.1.1 hc
    calc
      proofSize (item :: prev :: older) = item.trail.size + proofSize (prev :: older) := rfl
      _ ≤ (F.vars.card + 1) + (prev :: older).length * (F.vars.card + 1) := Nat.add_le_add ht ih
      _ = (item :: prev :: older).length * (F.vars.card + 1) := by
        simp only [List.length_cons, Nat.succ_mul]
        omega

end Cslib.Algorithms.SAT.CDCL.ProofSystem
