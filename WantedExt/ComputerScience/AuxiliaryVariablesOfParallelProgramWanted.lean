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

public import Batteries.Util.ProofWanted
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

The deletion map `S ↦ S_A` is the missing data, stated here as `auxiliaryDeletion` with
its defining equations `AuxiliaryDeletionSpec`: assignments to `A` disappear, all guards
and all other assignments are kept, deletion recurses into every subcommand including
`await` bodies, and a sequence drops a side emptied by deletion (`EmptiedBy`), inserting a new
`skip` only when both sides are emptied. Emptiness is structural: a side is emptied when no
original command of it survives deletion, so an original `skip` is never emptied and is kept,
even when it is all that remains of a sequence. Parallel composition keeps its arity, with an
emptied component becoming `skip`. Only deletion-caused emptiness simplifies, so deletion
by the empty set is the identity. The wanted declaration requires both specifications, so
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
public def_wanted auxiliaryDeletion :
    { f : (A : Set Nat) → {atomic : Bool} → Program atomic → Program atomic //
      AuxiliaryDeletionSpec f ∧ AuxiliaryOccurrenceSpec }

end Cslib.AuxiliaryVariablesOfParallelProgramWanted
