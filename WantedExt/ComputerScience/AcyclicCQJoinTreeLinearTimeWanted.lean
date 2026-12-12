/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.RAMMachines
public import CSLibExt.Databases.AcyclicSchema
public import CSLibExt.Databases.ConjunctiveQueriesConstants

/-!
# Join trees of acyclic conjunctive queries in linear time (statement)

There is an algorithm that, given a conjunctive query `q`, decides in time `O(‖q‖)` whether `q`
is acyclic and, if it is, constructs a join tree of its hypergraph. The algorithm is a program of
the repository's random-access machine (`Cslib.Decidability.ramExecN`, one step per
instruction), run on the natural-number words of `q`.

* `termVars`, `atomVars`: the variables of a list of terms, and the variable set `X_i` of the
  `i`-th atom, the `i`-th hyperedge of the hypergraph of `q`.
* `size`: the size `‖q‖` of a conjunctive query, read as a first-order query.
* `encode`: the input words of a query.
* `IsJoinTreeFor`: a given tree on the atoms is a join tree.
* `outputTree`: the tree that a halted machine outputs as parent pointers.
-/

@[expose] public section

namespace WantedExt.ComputerScience.AcyclicCQJoinTreeLinearTimeWanted

open Cslib.Databases.ConjunctiveQueries.WithConstants (Query Term)
open Cslib.Databases.AcyclicSchema (HasJoinTree)
open Cslib.Decidability (RAMInstr RAMState ramInit ramExecN)

/-- **Variables of a list of terms.** The set of the indices `v` of the variables `var v` that
occur in a list of terms; constants contribute nothing.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, Preliminary Version, August 19, 2022, Chapter 18, p. 154 (the set `X_i` of variables
occurring in `ū_i`), <https://github.com/pdm-book/community>. -/
def termVars : List Term → Finset ℕ
  | [] => ∅
  | .var v :: ts => insert v (termVars ts)
  | .const _ :: ts => termVars ts

/-- **Hyperedges of a conjunctive query.** For a query `q` with body atoms
`R_1(ū_1), …, R_n(ū_n)`, the hyperedge of the `i`-th atom is the set `X_i` of the variables
occurring in `ū_i`. The hypergraph `H_q` of the source has the variables of `q` as vertices and
the sets `X_i` as hyperedges. Here the hyperedges are indexed by the atoms, so two atoms with
the same variable set give two nodes of a join tree, as in the join trees of
`Cslib.Databases.AcyclicSchema.HasJoinTree`; a tree on the distinct sets extends to one on the
atoms, by attaching each repeated set to a copy, and conversely, so acyclicity is the same.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, Preliminary Version, August 19, 2022, Chapter 18, p. 154, before Definition 18.4,
<https://github.com/pdm-book/community>. -/
def atomVars (q : Query) (i : Fin q.body.length) : Finset ℕ :=
  termVars (q.body.get i).2

/-- **Size of a conjunctive query.** For a query `q` written as the first-order query
`φ(x̄)` with `φ = ∃ȳ (R_1(ū_1) ∧ ⋯ ∧ R_n(ū_n))`, where `x̄` is the head and `ȳ` lists the
variables of the body that are not in the head, `‖q‖ = ‖φ‖ + ‖x̄‖` counts the occurrences of
constants, variables and the symbols `∃` and `∧`: each quantifier `∃y` contributes `2`, each
term of an atom `1`, each of the `n - 1` conjunctions `1`, and each entry of the head `1`.
Relation names are not counted. The source takes the size of the empty tuple to be `1`, so for
a Boolean query (empty head) it counts one more than `size`; the additive `1` in the bound of
`exists_linearTime_joinTree` absorbs the difference.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, Preliminary Version, August 19, 2022, Definition 12.1 (conjunctive queries as
first-order queries), the size `‖φ‖` of a formula defined after Definition 3.1 (p. 26), the size
`‖q‖ = ‖φ‖ + ‖x̄‖` of a query defined after Definition 3.5 (p. 29), and Chapter 2, p. 19 (the
size of a tuple, with `‖()‖ = 1`), <https://github.com/pdm-book/community>. -/
def size (q : Query) : ℕ :=
  q.head.length + (q.body.map fun a => a.2.length).sum + (q.body.length - 1) +
    2 * (termVars (q.body.flatMap Prod.snd) \ termVars q.head).card

/-- **Words of a term.** A variable `var v` is written as the words `0, v` and a constant
`const c` as `1, c`.

Source: introduced here; the source states that a random-access machine stores a natural number
in one register (Chapter 2, p. 19). -/
def encodeTerm : Term → List ℕ
  | .var v => [0, v]
  | .const c => [1, c]

/-- **Input words of a query.** The length of the head and the words of its terms, then the
number of atoms, then, for each atom in order, its relation name, its arity and the words of its
terms. The machine starts with these words in registers `0, 1, …`.

Source: introduced here; the source states that a random-access machine stores a natural number
in one register (M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory:
Querying Data*, Preliminary Version, August 19, 2022, Chapter 2, p. 19). -/
def encode (q : Query) : List ℕ :=
  [q.head.length] ++ q.head.flatMap encodeTerm ++ [q.body.length] ++
    q.body.flatMap fun a => [a.1, a.2.length] ++ a.2.flatMap encodeTerm

/-- **A join tree on given nodes.** A simple graph `T` on the indices of a family `sch` of sets
is a join tree when it is a tree and every element shared by the sets at the ends of a path lies
in every set on the path: the condition of `Cslib.Databases.AcyclicSchema.HasJoinTree`, for this
particular tree, so that `HasJoinTree sch` holds exactly when some `T` is a join tree.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, Preliminary Version, August 19, 2022, Definition 18.2,
<https://github.com/pdm-book/community>. -/
def IsJoinTreeFor {N A : Type*} [DecidableEq A] (sch : N → Finset A) (T : SimpleGraph N) :
    Prop :=
  T.IsTree ∧ ∀ i j (p : T.Walk i j), p.IsPath → ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k

/-- **Tree output of a machine.** For `n` nodes and a machine state `s`, the simple graph on
`0, …, n - 1` whose edges are the pairs `{i, j}` with `j + 1` stored in register `i`: register
`i` holds the parent `j` of node `i` as `j + 1`, and `0` at a root.

Source: introduced here, as the output convention of the statement below. -/
def outputTree (n : ℕ) (s : RAMState) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => s.regs i.val = j.val + 1

/-- **Join trees of acyclic conjunctive queries can be computed in linear time.** A conjunctive
query is acyclic when its hypergraph, with the variables as vertices and the variable sets of
the atoms as hyperedges, has a join tree (`Cslib.Databases.AcyclicSchema.HasJoinTree`). There is
an algorithm that, given a conjunctive query $q$, decides in time $O(\|q\|)$ whether $q$ is
acyclic and, if it is, constructs a join tree of its hypergraph.

Here an algorithm is one program `prog` of the repository's random-access machine, with direct
and indirect addressing, addition and truncated subtraction; time counts its instruction steps
(`Cslib.Decidability.ramExecN`). Started on the words `encode q` of a query `q` with at least
one atom, the program halts within `C · (‖q‖ + 1)` steps (`size`), for one constant `C`. It
then holds `1` in the accumulator if `q` is acyclic and `0` otherwise, and, when `q` is
acyclic, the parent pointers in registers `0, …, n - 1` describe a join tree of its `n` atoms
(`outputTree`, `IsJoinTreeFor`). The additive `1` in the bound covers the smallest queries.
Definition 12.1 requires at least one atom; the head may contain any terms, since it plays no
part in acyclicity.

The source states that the algorithm runs in linear time, in time $O(\|H_q\|)$, on a
random-access machine model that it does not fix (Chapter 2, pp. 18–19), and does not specify
how a query is given to the machine or how the join tree is returned. Its analysis of
Yannakakis's algorithm (p. 162) reads Proposition 18.8 as computing a join tree of $H_q$ in time
$O(\|q\|)$, the size that the page and the bound here use. The machine, the input words and
the output convention are those introduced here. Each instruction costs one step whatever the
size of the numbers involved, as on the source's random-access machine, which stores a natural
number in one register (p. 19); so variable names can serve directly as register addresses.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, Preliminary Version, August 19, 2022, Definitions 18.1, 18.2 and 18.4 and
Proposition 18.8 (pp. 152–157), <https://github.com/pdm-book/community>, where it is credited
to R. E. Tarjan and M. Yannakakis, "Simple linear-time algorithms to test chordality of graphs,
test acyclicity of hypergraphs, and selectively reduce acyclic hypergraphs", SIAM J. Comput.
13(3) (1984) 566–579. -/
public theorem_wanted exists_linearTime_joinTree :
    ∃ (prog : List RAMInstr) (C : ℕ), ∀ q : Query, q.body ≠ [] →
      ∃ t ≤ C * (size q + 1),
        let s := ramExecN prog t (ramInit (encode q))
        prog.length ≤ s.pc ∧ (s.acc = 0 ∨ s.acc = 1) ∧
        (s.acc = 1 ↔ HasJoinTree (atomVars q)) ∧
        (s.acc = 1 → IsJoinTreeFor (atomVars q) (outputTree q.body.length s))

end WantedExt.ComputerScience.AcyclicCQJoinTreeLinearTimeWanted
