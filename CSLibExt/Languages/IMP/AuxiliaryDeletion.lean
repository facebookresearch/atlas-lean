/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Auxiliary variables of a parallel program
-/
module

public import CSLibExt.Languages.IMP.AuxiliaryVariables
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace Cslib.AuxiliaryVariablesOfParallelProgramWanted

open Cslib.IMP Cslib.IMP.OwickiGries

/-!
# Auxiliary variables of a parallel program

A set `A` of program variables is a set of auxiliary variables of a program `S` when the
variables of `A` occur in `S` only in assignments to variables of `A`: they record
information about the run but never influence control flow or the values of the other
variables. `S_A` deletes those assignments, using `skip` where a statement becomes empty.

The language is the proved `Cslib.IMP.OwickiGries` model, reused here rather than
duplicated. `Program` is parallel IMP: `skip`, assignments, sequencing, conditionals,
`while` loops, binary parallel composition (nested for any finite number of components)
and `await` with a Boolean guard and a loop-free, `await`-free atomic body; `⟨T⟩` is
`await` with a true guard.

The auxiliary-variable definition is carried formally by `AuxiliaryOccurrenceSpec`, which
pins the reused `Program.Auxiliary` criterion to the page's occurrence condition,
constructor by constructor: an assignment whose target lies in `A` is unrestricted, every
other assignment's right-hand side and every conditional, loop and `await` guard is free
of variables of `A`, and the criterion recurses through every subcommand. In particular
no variable of `A` occurs in a guard or in the right-hand side of an assignment outside
`A`.

The deletion map `S ↦ S_A` is realized here as `auxiliaryDeletion` with
its defining equations `AuxiliaryDeletionSpec`: assignments to `A` disappear, all guards
and all other assignments are kept, deletion recurses into every subcommand including
`await` bodies, and a sequence drops a side emptied by deletion (`EmptiedBy`), inserting a new
`skip` only when both sides are emptied. Emptiness is structural: a side is emptied when no
original command of it survives deletion, so an original `skip` is never emptied and is kept,
even when it is all that remains of a sequence. Parallel composition keeps its arity, with an
emptied component becoming `skip`. Only deletion-caused emptiness simplifies, so deletion
by the empty set is the identity. The declaration satisfies both specifications, so
it states the occurrence definition together with the deletion equations.

The page's side remarks are immediate consequences of the reused criterion: a variable
read by a guard cannot belong to any auxiliary set, and the empty set is auxiliary for
every program. Auxiliary variables are ordinary program variables, present in the states;
they are not logical (specification) variables, which no program assigns.
-/

/-- A statement is *emptied by deleting the assignments to `A`* when no original command of it
survives the deletion: an assignment is emptied exactly when its target lies in `A`, a sequence
exactly when both of its sides are emptied, and `skip`, conditionals, loops, `await` and
parallel composition are never emptied (`skip` survives, and the others are rebuilt). Only such
deletion-caused emptiness lets a sequential composition drop a side; original `skip` operands
are kept. -/
public def EmptiedBy (A : Set Nat) : {atomic : Bool} → Program atomic → Prop
  | _, .skip => False
  | _, .assign x _ => x ∈ A
  | _, .seq c d => EmptiedBy A c ∧ EmptiedBy A d
  | _, .ite _ _ _ => False
  | _, .while _ _ => False
  | _, .await _ _ => False
  | _, .par _ _ => False

/-- **Occurrence characterization of auxiliary variables.** A set `A` of simple variables is
a set of auxiliary variables of `S` exactly when every occurrence in `S` of a variable of
`A` lies in an assignment whose left-hand side belongs to `A`: `skip` is vacuous, an
assignment to a member of `A` imposes no restriction on its right-hand side, every other
assignment's right-hand side and every conditional, loop and `await` guard is free of `A`,
and the criterion holds jointly for both sides of sequencing and parallel composition and
for every branch and body. This pins the reused `Program.Auxiliary` to the page's
definition; its guard and right-hand-side clauses are the definition's "in particular"
consequences. -/
public def AuxiliaryOccurrenceSpec : Prop :=
  (∀ (A : Set Nat) {atomic : Bool}, Program.Auxiliary A (Program.skip : Program atomic))
    ∧ (∀ (A : Set Nat) {atomic : Bool} (x : Nat) (rhs : AExp),
        Program.Auxiliary A (Program.assign x rhs : Program atomic) ↔
          x ∈ A ∨ ∀ y ∈ A, ¬ rhs.Occurs y)
    ∧ (∀ (A : Set Nat) {atomic : Bool} (c d : Program atomic),
        Program.Auxiliary A (Program.seq c d) ↔
          Program.Auxiliary A c ∧ Program.Auxiliary A d)
    ∧ (∀ (A : Set Nat) (c d : Program false),
        Program.Auxiliary A (Program.par c d) ↔
          Program.Auxiliary A c ∧ Program.Auxiliary A d)
    ∧ (∀ (A : Set Nat) {atomic : Bool} (g : BExp) (c d : Program atomic),
        Program.Auxiliary A (Program.ite g c d) ↔
          (∀ x ∈ A, ¬ g.Occurs x) ∧ Program.Auxiliary A c ∧ Program.Auxiliary A d)
    ∧ (∀ (A : Set Nat) (g : BExp) (c : Program false),
        Program.Auxiliary A (Program.while g c) ↔
          (∀ x ∈ A, ¬ g.Occurs x) ∧ Program.Auxiliary A c)
    ∧ (∀ (A : Set Nat) (g : BExp) (c : Program true),
        Program.Auxiliary A (Program.await g c) ↔
          (∀ x ∈ A, ¬ g.Occurs x) ∧ Program.Auxiliary A c)

/-- **Defining equations of auxiliary-assignment deletion `S_A`.** Assignments to variables
of `A` disappear; `skip`, every guard and every other assignment are kept verbatim; deletion
recurses into both branches of conditionals, loop bodies, `await` bodies and both
components of parallel composition. A sequence drops each side that `EmptiedBy` marks as
emptied, that is, a side none of whose original commands survives, and returns the deletion of
the other side; it is replaced by a new `skip` only when both sides are emptied. A surviving
side whose deletion happens to be `skip` (an original `skip`) is kept. -/
public def AuxiliaryDeletionSpec
    (f : (A : Set Nat) → {atomic : Bool} → Program atomic → Program atomic) : Prop :=
  (∀ (A : Set Nat) {atomic : Bool}, f A (Program.skip : Program atomic) = Program.skip)
    ∧ (∀ (A : Set Nat) {atomic : Bool} (x : Nat) (rhs : AExp),
        (x ∈ A → f A (Program.assign x rhs : Program atomic) = Program.skip)
          ∧ (x ∉ A → f A (Program.assign x rhs : Program atomic) = Program.assign x rhs))
    ∧ (∀ (A : Set Nat) {atomic : Bool} (c d : Program atomic),
        (EmptiedBy A c → EmptiedBy A d → f A (Program.seq c d) = Program.skip)
          ∧ (EmptiedBy A c → ¬EmptiedBy A d → f A (Program.seq c d) = f A d)
          ∧ (¬EmptiedBy A c → EmptiedBy A d → f A (Program.seq c d) = f A c)
          ∧ (¬EmptiedBy A c → ¬EmptiedBy A d →
              f A (Program.seq c d) = Program.seq (f A c) (f A d)))
    ∧ (∀ (A : Set Nat) {atomic : Bool} (g : BExp) (c d : Program atomic),
        f A (Program.ite g c d) = Program.ite g (f A c) (f A d))
    ∧ (∀ (A : Set Nat) (g : BExp) (c : Program false),
        f A (Program.while g c) = Program.while g (f A c))
    ∧ (∀ (A : Set Nat) (g : BExp) (c : Program true),
        f A (Program.await g c) = Program.await g (f A c))
    ∧ (∀ (A : Set Nat) (c d : Program false),
        f A (Program.par c d) = Program.par (f A c) (f A d))


end Cslib.AuxiliaryVariablesOfParallelProgramWanted

namespace Cslib.IMP.OwickiGries.Program

open Cslib.AuxiliaryVariablesOfParallelProgramWanted

/-- **Join surviving sides of a sequence.** Two survivors retain their sequence node, one
survivor stands alone, and no survivors leave a hole. An original skip counts as a survivor.

Source: Apt and Olderog, [§8.1, p. 36](https://arxiv.org/pdf/1904.03917v1#page=36), for
deletion of auxiliary assignments. The explicit representation of holes is used here. -/
def joinSurvivors {a : Bool} : Option (Program a) → Option (Program a) → Option (Program a) :=
  Option.merge Program.seq

/-- **Delete assignments while preserving whether anything survived.** The result is absent
only for an assignment to a selected target or a sequence made entirely of such assignments.
An original skip is a present command, not a hole. Branches, loops, awaits and parallel
compositions are rebuilt even when one of their required children becomes empty.

Source: Apt and Olderog, [§8.1, p. 36](https://arxiv.org/pdf/1904.03917v1#page=36), for
deleting auxiliary assignments. The structural implementation records deletion-caused holes. -/
def deleteVars? (A : Set Nat) [DecidablePred (· ∈ A)] :
    {a : Bool} → Program a → Option (Program a)
  | _, .skip => some .skip
  | _, .assign x e => if x ∈ A then none else some (.assign x e)
  | _, .seq p q => joinSurvivors (deleteVars? A p) (deleteVars? A q)
  | _, .ite g p q => some (.ite g ((deleteVars? A p).getD .skip) ((deleteVars? A q).getD .skip))
  | _, .while g p => some (.while g ((deleteVars? A p).getD .skip))
  | _, .await g p => some (.await g ((deleteVars? A p).getD .skip))
  | _, .par p q => some (.par ((deleteVars? A p).getD .skip) ((deleteVars? A q).getD .skip))

/-- **Delete selected assignments without deleting original skips.** A sequence retains
only its surviving operands. Required positions such as branches, parallel components and
atomic bodies are filled with `skip` when no original command survives there.

Sources:
- Owicki and Gries, [*An axiomatic proof technique for parallel programs I*, (3.6)–(3.7), p. 325](https://www.cs.tau.ac.il/~msagiv/courses/apl12/lec3scribe/owicki.pdf#page=7), for auxiliary occurrences and deletion.
- Apt, de Boer and Olderog, [*Verification of Sequential and Concurrent Programs*, 3rd ed., §7.3, Definition 7.5 and Rule 25, pp. 256–257](https://ir.cwi.nl/pub/14569/14569A.pdf#page=274), for deleting the assignments and filling an empty required component with skip.
- De Gouw and Rot, [*Effectively eliminating auxiliaries*, §2, p. 2](https://jurriaan.creativecode.org/wp-content/uploads/2013/04/ghost.pdf#page=2), for skip when the result is empty. The exact sequence convention here preserves original skips. -/
def deleteVars (A : Set Nat) [DecidablePred (· ∈ A)] {a : Bool} (p : Program a) : Program a :=
  (deleteVars? A p).getD .skip

private theorem splice_none {a} (u v : Option (Program a)) :
    joinSurvivors u v = none ↔ u = none ∧ v = none :=
  Option.merge_eq_none_iff

/-- **A deletion hole is exactly structural emptiness.** The partial deletion returns no
command exactly when the original syntax was emptied by the selected assignments.

Source: Apt and Olderog, [§8.1, p. 36](https://arxiv.org/pdf/1904.03917v1#page=36), for
deletion. This characterizes the hole bit used to implement the specified sequence rule. -/
theorem noSurvivor_iff (A : Set Nat) [DecidablePred (· ∈ A)] {a} (p : Program a) :
    deleteVars? A p = none ↔ EmptiedBy A p := by
  induction p with
  | assign x e => by_cases h : x ∈ A <;> simp [deleteVars?, EmptiedBy, h]
  | seq p q hp hq => simp [deleteVars?, splice_none, hp, hq, EmptiedBy]
  | skip | ite | «while» | await | par => simp [deleteVars?, EmptiedBy]

private theorem splice_bind (B : Set Nat) [DecidablePred (· ∈ B)] {a}
    (u v : Option (Program a)) :
    (joinSurvivors u v).bind (deleteVars? B) =
      joinSurvivors (u.bind (deleteVars? B)) (v.bind (deleteVars? B)) := by
  cases u <;> cases v <;> simp [joinSurvivors, deleteVars?]

private theorem finish_bind (B : Set Nat) [DecidablePred (· ∈ B)] {a} (u : Option (Program a)) :
    (u.bind (deleteVars? B)).getD .skip = (deleteVars? B (u.getD .skip)).getD .skip := by
  cases u <;> rfl

private theorem strip_union (A B : Set Nat) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    [DecidablePred (· ∈ A ∪ B)] {a} (p : Program a) :
    deleteVars? (A ∪ B) p = (deleteVars? A p).bind (deleteVars? B) := by
  induction p with
  | skip => rfl
  | assign x e => by_cases h : x ∈ A <;> by_cases j : x ∈ B <;> simp [deleteVars?, h, j]
  | seq p q hp hq => simp only [deleteVars?, hp, hq, splice_bind]
  | ite g p q hp hq | par p q hp hq =>
    simp only [deleteVars?, hp, hq, finish_bind, Option.bind_some]
  | «while» g p hp | await g p hp => simp only [deleteVars?, hp, finish_bind, Option.bind_some]

/-- **Two deletion passes equal deletion of the union.** Deleting assignments to one set
and then another gives the same syntax tree as deleting assignments to their union in one
pass. This holds for overlapping sets and original skips, without an auxiliary-occurrence
hypothesis; it is an algebraic law of the syntax transformation, not a semantic claim.

Source: Apt and Olderog, [§8.1, auxiliary variables](https://arxiv.org/pdf/1904.03917v1#page=36),
for the underlying deletion operation. The exact composition law is proved here. -/
theorem deleteVars_union (A B : Set Nat) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    [DecidablePred (· ∈ A ∪ B)] {a} (p : Program a) :
    (p.deleteVars A).deleteVars B = p.deleteVars (A ∪ B) := by
  simp only [deleteVars, strip_union, finish_bind]

private theorem strip_empty {a} (p : Program a) : deleteVars? (∅ : Set Nat) p = some p := by
  induction p with
  | skip => rfl
  | assign x e => simp [deleteVars?]
  | seq p q hp hq => simp [deleteVars?, hp, hq, joinSurvivors, Option.merge]
  | ite g p q hp hq | par p q hp hq => simp [deleteVars?, hp, hq]
  | «while» g p hp | await g p hp => simp [deleteVars?, hp]

/-- **Deleting no variables preserves the original syntax.** In particular, existing skip
operands in a sequence are not silently simplified away.

Source: Apt and Olderog, [§8.1, auxiliary variables](https://arxiv.org/pdf/1904.03917v1#page=36),
for the operation. The literal empty-set identity is proved here. -/
theorem deleteVars_empty {a} (p : Program a) : p.deleteVars ∅ = p := by
  simp [deleteVars, strip_empty]

private theorem splice_run (u v : Option (Program true)) (s t : State) :
    BigStep ((joinSurvivors u v).getD .skip).toCmd s t ↔
      ∃ m, BigStep (u.getD .skip).toCmd s m ∧ BigStep (v.getD .skip).toCmd m t := by
  cases u <;> cases v <;> simp [joinSurvivors, Option.merge, BigStep.seq_iff]

/-- **Exact atomic executions agree with erasure in place.** Deletion of selected assignments
and replacement of them by skips give the same big-step relation on an atomic body, for all
initial and final states. They may still produce different syntax. Neither transformation is
asserted to preserve the original program unless the variables satisfy the auxiliary criterion.

Source: Apt and Olderog, [§8.1, p. 36](https://arxiv.org/pdf/1904.03917v1#page=36),
for deletion and the uninterrupted await body. The equivalence of these two implementations
uses the identity big-step relation of `skip`. -/
theorem deleteVars_atomic_iff_erase (A : Set Nat) [DecidablePred (· ∈ A)]
    (p : Program true) (s t : State) :
    BigStep (p.deleteVars A).toCmd s t ↔ BigStep (p.erase A).toCmd s t := by
  match p with
  | .skip => rfl
  | .assign x e => by_cases h : x ∈ A <;> simp [deleteVars, deleteVars?, erase, h]
  | .seq p q =>
    change BigStep ((joinSurvivors (deleteVars? A p) (deleteVars? A q)).getD .skip).toCmd s t ↔ _
    rw [splice_run]; simp only [erase, toCmd_seq, BigStep.seq_iff]
    change (∃ m, BigStep (p.deleteVars A).toCmd s m ∧ BigStep (q.deleteVars A).toCmd m t) ↔ _
    simp_rw [deleteVars_atomic_iff_erase A p, deleteVars_atomic_iff_erase A q]
  | .ite g p q =>
    change BigStep (Program.ite g (p.deleteVars A) (q.deleteVars A)).toCmd s t ↔ _
    simp only [erase, toCmd_ite, BigStep.ite_iff]
    rw [deleteVars_atomic_iff_erase A p, deleteVars_atomic_iff_erase A q]

/-- **One await has the same visible outcomes after auxiliary deletion.** With an auxiliary
set and starting states agreeing on all other variables, both versions either block on the
guard or agree on the possible observed outcomes of the uninterrupted body. No interleaving
or general parallel-termination theorem is claimed.

Sources:
- Owicki and Gries, [§3, pp. 323–325](https://www.cs.tau.ac.il/~msagiv/courses/apl12/lec3scribe/owicki.pdf#page=7), for an indivisible guarded action and auxiliary deletion under (3.6)–(3.7).
- Apt and Olderog, [*Fifty years of Hoare's logic*, §8.1, p. 36](https://arxiv.org/pdf/1904.03917v1#page=36), for the auxiliary-variable rule and await semantics. The statement here compares the visible outcomes of a single await, not arbitrary parallel executions. -/
theorem await_deleteVars_iff {A : Set Nat} [DecidablePred (· ∈ A)] {g : BExp} {p : Program true}
    (h : (Program.await g p).Auxiliary A) {s t o : State} (hst : ∀ x ∉ A, s x = t x) :
    (g.eval s = true ∧ ∃ u, BigStep p.toCmd s u ∧ ∀ x ∉ A, u x = o x) ↔
    (g.eval t = true ∧ ∃ v, BigStep (p.deleteVars A).toCmd t v ∧ ∀ x ∉ A, v x = o x) := by
  simp_rw [deleteVars_atomic_iff_erase]
  exact await_erase_iff h hst

end Cslib.IMP.OwickiGries.Program

namespace Cslib.AuxiliaryVariablesOfParallelProgramWanted

open Cslib.IMP Cslib.IMP.OwickiGries

/-- **Auxiliary variables of a parallel program and their deletion `S_A`.** The wanted data:
the map deleting every assignment to a variable of `A` from a parallel IMP program, using
`skip` where a statement becomes empty, as pinned by `AuxiliaryDeletionSpec`. The subtype
also requires `AuxiliaryOccurrenceSpec`, the page's occurrence definition of the reused
`Program.Auxiliary` criterion: the variables of `A` occur only in assignments to variables
of `A`, so in particular none occurs in a guard or in the right-hand side of an assignment
outside `A`. The language is the reused `Program` (parallel IMP with atomic `await`
bodies).

Sources: K. R. Apt and E.-R. Olderog, "Fifty years of Hoare's logic", _Formal Aspects of
Computing_ 31(6):751–807, 2019, https://doi.org/10.1007/s00165-019-00501-3, author version
arXiv:1904.03917v1, https://arxiv.org/abs/1904.03917v1, Section 8.1; S. de Gouw and
J. Rot, "Effectively eliminating auxiliaries", LNCS 9660, Springer, 2016, pp. 226–241,
https://doi.org/10.1007/978-3-319-30734-3_16, Section 2 and Section 2.1; L. Prensa Nieto,
"Completeness of the Owicki-Gries system for parameterized parallel programs", IPDPS 2001,
pp. 1534–1541, https://doi.org/10.1109/IPDPS.2001.925138, Section 2.1. -/
public noncomputable def auxiliaryDeletion :
    { f : (A : Set Nat) → {atomic : Bool} → Program atomic → Program atomic //
      AuxiliaryDeletionSpec f ∧ AuxiliaryOccurrenceSpec } := by
  classical
  refine ⟨fun A _ p => p.deleteVars A, ?_, ?_⟩
  · refine ⟨by intros; rfl, ?_, ?_, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩
    · intro A a x e
      exact ⟨fun h => by simp [Program.deleteVars, Program.deleteVars?, h],
        fun h => by simp [Program.deleteVars, Program.deleteVars?, h]⟩
    · intro A a p q
      cases hp : Program.deleteVars? A p <;> cases hq : Program.deleteVars? A q <;>
        simp [← Program.noSurvivor_iff, Program.deleteVars, Program.deleteVars?,
          Program.joinSurvivors, Option.merge, hp, hq]
  · exact ⟨by intros; trivial, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl,
      by intros; rfl, by intros; rfl⟩

end Cslib.AuxiliaryVariablesOfParallelProgramWanted
