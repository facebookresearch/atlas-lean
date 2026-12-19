/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.AcyclicSchema
public import CSLibExt.Databases.SafeConjunctiveQueries

/-!
# The k-consistency procedure for Boolean conjunctive queries
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.KConsistency

noncomputable section

open AcyclicSchema
open ConjunctiveQueries (DB)
open ConjunctiveQueries.WithConstants

/-- A Boolean conjunctive query. -/
abbrev BooleanQuery := {q : Query // q.head = []}

/-- A positive consistency width. -/
abbrev Width := {k : ℕ // 1 ≤ k}

/-- A set of atom positions in a query. -/
abbrev AtomSet (q : Query) := Finset (Fin q.body.length)

/-- The nonempty sets of at most `k` atom positions used by the `k`-consistency procedure. -/
def atomSets (q : Query) (k : Width) : Finset (AtomSet q) :=
  Finset.univ.filter fun S => S.Nonempty ∧ S.card ≤ k.1

/-- An index for one consistency relation: a nonempty set of at most `k` query atoms. -/
abbrev Index (q : Query) (k : Width) := ↥(atomSets q k)

/-- The body atoms selected by `S`, in their canonical `Finset.toList` order. -/
def subsetBody (q : Query) (S : AtomSet q) : List (ℕ × List Term) :=
  S.toList.map q.body.get

/-- The variables occurring in the atoms selected by `S`, with duplicates removed. -/
def subsetVars (q : Query) (S : AtomSet q) : List ℕ :=
  ((subsetBody q S).flatMap fun a => a.2.flatMap Term.vars).dedup

/-- The query `q_S`: its body consists of the atoms selected by `S`, and its output tuple lists
exactly the variables of those atoms. -/
def subsetQuery (q : Query) (S : AtomSet q) : Query :=
  ⟨(subsetVars q S).map Term.var, subsetBody q S⟩

/-- The finite attribute type used to name the variables of `q`. -/
abbrev Attribute (q : Query) := Fin q.varOrder.length

/-- The attributes occurring in the atoms selected by `S`. -/
def scheme (q : Query) (S : AtomSet q) : Finset (Attribute q) :=
  Finset.univ.filter fun i => q.varOrder.get i ∈ subsetVars q S

/-- Convert a list of values in `subsetVars q S` order to a named tuple over all variables of
`q`, undefined away from the variables of `S`. -/
def namedTuple (q : Query) (S : AtomSet q) (values : List ℕ) : Tuple (Attribute q) ℕ :=
  fun i =>
    if q.varOrder.get i ∈ subsetVars q S then
      some (extend (subsetVars q S) values 0 (q.varOrder.get i))
    else none

/-- The initial consistency relation `Cons_S = q_S(D)`. -/
noncomputable def initialRelation (D : DB) (q : Query) (S : AtomSet q) :
    Finset (Tuple (Attribute q) ℕ) := by
  classical
  exact (answersFin D (subsetQuery q S)).image (namedTuple q S)

/-- The family of all initial consistency relations. -/
noncomputable def initialState (D : DB) (q : Query) (k : Width) :
    Index q k → Finset (Tuple (Attribute q) ℕ) :=
  fun S => initialRelation D q S.1

/-- The schemes of the consistency relations. -/
def schemes (q : Query) (k : Width) : Index q k → Finset (Attribute q) :=
  fun S => scheme q S.1

/-- Execute a finite sequence of semijoins from the initial consistency relations. -/
noncomputable def output (D : DB) (q : Query) (k : Width)
    (commands : List (Index q k × Index q k)) :
    Index q k → Finset (Tuple (Attribute q) ℕ) :=
  runSemijoins (schemes q k) commands (initialState D q k)

/-- Every command of a semijoin program strictly removes at least one tuple at the point where
it is run. -/
def IsStrictProgram (D : DB) (q : Query) (k : Width)
    (commands : List (Index q k × Index q k)) : Prop :=
  ∀ (before after : List (Index q k × Index q k))
      (command : Index q k × Index q k),
    commands = before ++ command :: after →
      output D q k (before ++ [command]) ≠ output D q k before

/-- A semijoin program is terminal when every pair of its output relations is consistent. -/
def IsTerminalProgram (D : DB) (q : Query) (k : Width)
    (commands : List (Index q k × Index q k)) : Prop :=
  PairwiseConsistent (schemes q k) (output D q k commands)

/-- The `k`-consistency procedure succeeds when none of its terminal consistency relations is
empty. -/
def Succeeds (D : DB) (q : Query) (k : Width)
    (commands : List (Index q k × Index q k)) : Prop :=
  ∀ S, (output D q k commands S).Nonempty

/-- The size of the database facts read by `q`, counted once for each body-atom occurrence. -/
def databaseSize (D : DB) (q : Query) : ℕ :=
  (q.body.map fun a => (D a.1).card).sum

/-- A simple syntactic size of a conjunctive query. -/
def querySize (q : Query) : ℕ :=
  q.body.length + (q.body.map fun a => a.2.length).sum

/-- **The `k`-consistency procedure for Boolean conjunctive queries.** Initialize one relation
`Cons_S = q_S(D)` for each nonempty set `S` of at most `k` atoms. Repeatedly replace one
`Cons_S` by its semijoin with some `Cons_S'` whenever this strictly removes a tuple. The returned
program records such a sequence and stops only when all ordered pairs are consistent. It succeeds
exactly when every terminal relation is nonempty (`Succeeds`). This construction uses no query
decomposition.

Each strict command removes a tuple, and the command count is bounded by
`(1 + databaseSize D q)^k * (1 + querySize q)^k`. This explicit bound, in the file's
`databaseSize` and `querySize` rather than the source's size measures, is derived here. The source
instead gives the asymptotic step bound `O(‖D‖^k * ‖q‖^k)`. Its resulting running-time bound
`O(‖D‖^(2*k) * ‖q‖^(2*k))` for fixed `k` is not stated by this declaration.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, Algorithm 9 and the running-time analysis following
it (pp. 186–187), <https://github.com/pdm-book/community>. -/
public def_wanted kConsistencyProcedure (D : DB) (q : BooleanQuery) (k : Width) :
    {commands : List (Index q.1 k × Index q.1 k) //
      IsStrictProgram D q.1 k commands ∧
      IsTerminalProgram D q.1 k commands ∧
      commands.length ≤ (1 + databaseSize D q.1) ^ k.1 * (1 + querySize q.1) ^ k.1}

end

end Cslib.Databases.KConsistency
