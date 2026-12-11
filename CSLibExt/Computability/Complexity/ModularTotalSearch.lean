/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The modular classes `PPA_q`, the class `PPA` and the Buss–Johnson operator `&`

For a search relation `S`, `syntacticClass S` is the class of total search problems
(`Cslib.SearchProblemsWanted.TFNP`) with a search reduction
(`Cslib.SearchProblemsWanted.SearchRed`) to `S`. This module defines the search problems
BIPARTITE_q (`bipartiteMod q`), LONELY_q (`lonelyMod q`), LEAF_q (`leafMod q`) and LEAF (`leaf`),
the classes `PPA_q` (`PPAMod q`) and `PPA` (`PPA`) that BIPARTITE_q and LEAF define, and the
Buss–Johnson operator `&` on two search problems (`andProblem`) and on finitely many
(`bigAndProblem`), with the classes they define (`andClass`, `bigAndClass`).

Conventions. An input is decoded with the canonical `MetaMathlibExt.BitstringEncoding`; an input
that does not decode, or that decodes to an instance that is not valid, has exactly the empty
bitstring as a solution. A circuit is a list of CIRCUIT SAT gates, evaluated by
`MetaMathlibExt.Complexity.NPComplete.CircuitSat.EvalCircuit`, and the nodes it lists at a node
are read from its last gate values (`listedNodes`). A node of `{0,1}ⁿ` is a function
`v : Fin n → Bool`, written as the bitstring `List.ofFn v`, and the dimension `n` of an instance
is the length of one of its bitstrings.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467;
Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729; Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions
between NP Search Problems", Annals of Pure and Applied Logic 163(9) (2012).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.SearchProblemsWanted

/-- **The class of total search problems reducible to a problem.** For a search relation `S`,
`syntacticClass S` is the class of the search relations `R` in `TFNP` with a search reduction
from `R` to `S`: `syntacticClass S = {R | R ∈ TFNP ∧ SearchRed R S}`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467;
Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729. -/
def syntacticClass (S : SearchRel) : Set SearchRel :=
  { R | R ∈ TFNP ∧ SearchRed R S }

/-- **Nodes listed by a circuit.** Let `C` be a circuit (a list of CIRCUIT SAT gates), `k ∈ ℕ`
and `v` a bitstring of length `n`. Let `w` be the list of the last `k n` gate values of `C` on
input `v` (`EvalCircuit v C`), or of all of them when `C` has fewer than `k n` gates. The nodes
listed by `C` at `v` are the `k` bitstrings `b₀, …, b_{k-1}`, where `bᵢ` is the block
`(w_{i n}, …, w_{i n + n - 1})` of `n` consecutive entries of `w`, cut short where `w` ends.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
def listedNodes (C : List (ℕ × ℕ × ℕ)) (k : ℕ) (v : List Bool) : List (List Bool) :=
  let vals := EvalCircuit v C
  let outs := vals.drop (vals.length - k * v.length)
  (List.range k).map fun i => (outs.drop (i * v.length)).take v.length

/-! ### BIPARTITE_q and the classes `PPA_q` -/

/-- **BIPARTITE_q instances.** An instance of BIPARTITE_q is a triple `(s, k, C)` of a bitstring
`s`, the designated node `v*`, whose length is the dimension `n`; a natural number `k`, the
number of nodes that the circuit lists; and a circuit `C`, a list of CIRCUIT SAT gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
abbrev BipartiteInstance := List Bool × ℕ × List (ℕ × ℕ × ℕ)

/-- **The graph of a BIPARTITE_q instance.** For a circuit `C` and `k, n ∈ ℕ`, the simple graph
`G = (V ∪ U, E)` on `{0,1}ⁿ`, where `U` is the set of the nodes `v` whose first bit is `true`, `V`
is the set of the other nodes (for `n = 0`, the only node), and
`E = {{v, u} : v ∈ V, u ∈ U, v is listed by C at u and u is listed by C at v}`, for the nodes
listed by `C` as in `listedNodes C k`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
def bipartiteGraph (C : List (ℕ × ℕ × ℕ)) (k n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel fun v u =>
    (List.ofFn v).headD false = false ∧ (List.ofFn u).headD false = true ∧
      List.ofFn v ∈ listedNodes C k (List.ofFn u) ∧ List.ofFn u ∈ listedNodes C k (List.ofFn v)

open Classical in
/-- **BIPARTITE_q.** For `q ∈ ℕ` (BIPARTITE_q is considered for `q ≥ 2`), the search relation in
which a bitstring `y` is a solution of an input `x` as follows. If `x` decodes to an instance
`(s, k, C)` (`BipartiteInstance`), with dimension `n = |s|` and designated node `v* = s`, on
either side of the graph `bipartiteGraph C k n`, then `y` is a solution exactly when `y` is a
node `v` of `{0,1}ⁿ` such that either `v = v*` and `deg v* ≡ 0 (mod q)` (the trivial solution),
or `v ≠ v*` and `deg v ≢ 0 (mod q)`, where `deg` is the degree in that graph. If `x` does not
decode, its only solution is the empty bitstring.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def bipartiteMod (q : ℕ) : SearchRel := fun x y =>
  match bitDecode (α := BipartiteInstance) x with
  | none => decide (y = [])
  | some (s, k, C) =>
    decide (∃ v : Fin s.length → Bool, List.ofFn v = y ∧
      ((y = s ∧ (bipartiteGraph C k s.length).degree v ≡ 0 [MOD q]) ∨
        (y ≠ s ∧ ¬(bipartiteGraph C k s.length).degree v ≡ 0 [MOD q])))

/-- **The class PPA_q.** For `q ∈ ℕ` (`PPA_q` is considered for `q ≥ 2`), `PPA_q`, also written
`PPA-q`, is the class of total search problems many-one reducible to BIPARTITE_q:
`PPAMod q = syntacticClass (bipartiteMod q) = {R | R ∈ TFNP ∧ SearchRed R (bipartiteMod q)}`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467;
Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729. -/
noncomputable def PPAMod (q : ℕ) : Set SearchRel :=
  syntacticClass (bipartiteMod q)

/-! ### The variant LONELY_q -/

/-- **LONELY_q instances.** An instance of LONELY_q is a triple `(d, C, S)` of a bitstring `d`,
whose length is the dimension `n`; a circuit `C`, a list of CIRCUIT SAT gates; and a list `S` of
bitstrings, those of the designated vertices.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
abbrev LonelyInstance := List Bool × List (ℕ × ℕ × ℕ) × List (List Bool)

/-- **The bitstring of a LONELY_q vertex.** Let `b = ⌈log₂ q⌉` (`Nat.clog 2 q`). The bitstring of
a vertex `v = (v₀, …, v_{n-1})` of `[q]ⁿ = {0, …, q - 1}ⁿ` (as `Fin n → Fin q`) has length `n b`
and concatenates, for `i = 0, …, n - 1`, the `b`-bit binary expansion of `vᵢ`, least significant
bit first: its entry `i b + t`, for `t < b`, is bit `t` of `vᵢ` (`Nat.testBit`).

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
def lonelyBits (q : ℕ) {n : ℕ} (v : Fin n → Fin q) : List Bool :=
  (List.ofFn v).flatMap fun a => (List.range (Nat.clog 2 q)).map fun t => a.val.testBit t

open Classical in
/-- **Hyperedges of a LONELY_q instance.** Let `q, n ∈ ℕ` and let `C` be a circuit, read as a
partial map on `[q]ⁿ` (as `Fin n → Fin q`): `C(v) = u` when the single node listed by `C` at the
bitstring `lonelyBits q v` (as in `listedNodes C 1`) is the bitstring `lonelyBits q u`, and
`C(v)` is undefined when that node is the bitstring of no vertex. The hyperedges are the sets
`{w₀, …, w_{q-1}}` of `q` pairwise distinct vertices with `C(wᵢ) = wᵢ₊₁` for `i < q - 1` and
`C(w_{q-1}) = w₀`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def lonelyEdges (q : ℕ) (C : List (ℕ × ℕ × ℕ)) (n : ℕ) :
    Finset (Finset (Fin n → Fin q)) :=
  Finset.univ.filter fun e => ∃ w : Fin q → Fin n → Fin q, Function.Injective w ∧
    Finset.univ.image w = e ∧
      ∀ i, lonelyBits q (w (finRotate q i)) ∈ listedNodes C 1 (lonelyBits q (w i))

/-- **Degrees in a LONELY_q instance.** The degree of a vertex `v` of `[q]ⁿ` is the number of
hyperedges of the instance (`lonelyEdges q C n`) that contain `v`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def lonelyDegree (q : ℕ) (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Fin q) : ℕ :=
  ((lonelyEdges q C n).filter (v ∈ ·)).card

/-- **Valid LONELY_q instances.** An instance `(d, C, S)` (`LonelyInstance`), with dimension
`n = |d|`, is valid when `n ≥ 1`, every entry of `S` is the bitstring `lonelyBits q v` of a vertex
`v` of `[q]ⁿ`, and the set `V*` of the entries of `S` has `1 ≤ |V*| ≤ q - 1` elements. The
source's definition asks only `|V*| ≤ q - 1`; the conditions `n ≥ 1` and `|V*| ≥ 1` are added
here, as in the source's reductions.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
def LonelyValid (q : ℕ) (I : LonelyInstance) : Prop :=
  1 ≤ I.1.length ∧ (∀ s ∈ I.2.2, ∃ v : Fin I.1.length → Fin q, lonelyBits q v = s) ∧
    1 ≤ I.2.2.toFinset.card ∧ I.2.2.toFinset.card ≤ q - 1

open Classical in
/-- **LONELY_q.** For `q ∈ ℕ` (LONELY_q is considered for `q ≥ 2`), the search relation in which
a bitstring `y` is a solution of an input `x` as follows. If `x` decodes to a valid instance
`(d, C, S)` (`LonelyValid q`), with dimension `n = |d|` and set `V*` of designated vertices (the
vertices whose bitstrings are entries of `S`), then `y` is a solution exactly when `y` is the
bitstring `lonelyBits q v` of a vertex `v` of `[q]ⁿ` such that either `v ∈ V*` and `deg v = 1`, or
`v ∉ V*` and `deg v = 0`, where `deg v = lonelyDegree q C v` is the number of hyperedges that
contain `v`. If `x` does not decode, or decodes to an instance that is not valid, its only
solution is the empty bitstring.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def lonelyMod (q : ℕ) : SearchRel := fun x y =>
  match bitDecode (α := LonelyInstance) x with
  | none => decide (y = [])
  | some I =>
    if LonelyValid q I then
      decide (∃ v : Fin I.1.length → Fin q, lonelyBits q v = y ∧
        ((y ∈ I.2.2 ∧ lonelyDegree q I.2.1 v = 1) ∨ (y ∉ I.2.2 ∧ lonelyDegree q I.2.1 v = 0)))
    else decide (y = [])

/-! ### The variant LEAF_q -/

/-- **LEAF_q instances.** An instance of LEAF_q is a pair `(s, C)` of a bitstring `s`, the
designated vertex `v*`, whose length is the dimension `n`, and a circuit `C`, a list of CIRCUIT
SAT gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
abbrev LeafInstance := List Bool × List (ℕ × ℕ × ℕ)

/-- **Sets listed by a circuit.** Let `C` be a circuit, `q ∈ ℕ` and `v` a bitstring, and let
`b₀, …, b_{q²-1}` be the `q²` nodes listed by `C` at `v` (`listedNodes C (q * q) v`). For
`i < q`, the `i`-th set listed by `C` at `v` is the set `{b_{i q}, …, b_{i q + q - 1}}` of the
entries of the `i`-th group of `q` consecutive listed nodes.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
def listedSets (C : List (ℕ × ℕ × ℕ)) (q : ℕ) (v : List Bool) : List (Finset (List Bool)) :=
  (List.range q).map fun i => (((listedNodes C (q * q) v).drop (i * q)).take q).toFinset

open Classical in
/-- **Hyperedges of a LEAF_q instance.** For `q, n ∈ ℕ` and a circuit `C`, the hyperedges are the
sets `e` of exactly `q` nodes of `{0,1}ⁿ` such that, for every node `v ∈ e`, the set
`{List.ofFn w : w ∈ e}` of their bitstrings is one of the sets listed by `C` at `List.ofFn v`
(`listedSets C q`).

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def leafModEdges (q : ℕ) (C : List (ℕ × ℕ × ℕ)) (n : ℕ) :
    Finset (Finset (Fin n → Bool)) :=
  Finset.univ.filter fun e =>
    e.card = q ∧ ∀ v ∈ e, e.image List.ofFn ∈ listedSets C q (List.ofFn v)

/-- **Degrees in a LEAF_q instance.** The degree of a node `v` of `{0,1}ⁿ` is the number of
hyperedges of the instance (`leafModEdges q C n`) that contain `v`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def leafModDegree (q : ℕ) (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ((leafModEdges q C n).filter (v ∈ ·)).card

open Classical in
/-- **LEAF_q.** For `q ∈ ℕ` (LEAF_q is considered for `q ≥ 2`), the search relation in which a
bitstring `y` is a solution of an input `x` as follows. If `x` decodes to an instance `(s, C)`
(`LeafInstance`), with dimension `n = |s|` and designated vertex `v* = s`, then `y` is a solution
exactly when `y` is a node `v` of `{0,1}ⁿ` such that either `v = v*` and `deg v* ≡ 0 (mod q)`, or
`v ≠ v*` and `deg v ≢ 0 (mod q)`, where `deg v = leafModDegree q C v` is the number of hyperedges
that contain `v`. If `x` does not decode, its only solution is the empty bitstring.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
noncomputable def leafMod (q : ℕ) : SearchRel := fun x y =>
  match bitDecode (α := LeafInstance) x with
  | none => decide (y = [])
  | some (s, C) =>
    decide (∃ v : Fin s.length → Bool, List.ofFn v = y ∧
      ((y = s ∧ leafModDegree q C v ≡ 0 [MOD q]) ∨ (y ≠ s ∧ ¬leafModDegree q C v ≡ 0 [MOD q])))

/-! ### LEAF and the class `PPA` -/

/-- **Potential neighbours in a LEAF instance.** For a circuit `C` and a node `v` of `{0,1}ⁿ`, the
set `C(v)` of the nodes `u ≠ v` whose bitstrings are among the two nodes listed by `C` at `v`
(`listedNodes C 2`).

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE
(2019), arXiv:1912.03729. -/
def leafNeighbors (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun u => u ≠ v ∧ List.ofFn u ∈ listedNodes C 2 (List.ofFn v)

open Classical in
/-- **LEAF.** The search relation in which a bitstring `y` is a solution of an input `x` as
follows. Suppose that `x` decodes to a pair `(d, C)` of a bitstring `d`, whose length is the
dimension `n`, and a circuit `C`, a list of CIRCUIT SAT gates, and write `C(v)` for the set
`leafNeighbors C v` of potential neighbours of a node `v` of `{0,1}ⁿ`. If `|C(0ⁿ)| = 1`, then
`y` is a solution exactly when either `y` is a node `v ≠ 0ⁿ` with `|C(v)| = 1` (another leaf), or
`y` is the concatenation `u ++ v` of the bitstrings of two nodes `u` and `v` with `u ∈ C(v)` and
`v ∉ C(u)` (an inconsistent edge). If `|C(0ⁿ)| ≠ 1`, or `x` does not decode, its only solution is
the empty bitstring.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE
(2019), arXiv:1912.03729. -/
noncomputable def leaf : SearchRel := fun x y =>
  match bitDecode (α := List Bool × List (ℕ × ℕ × ℕ)) x with
  | none => decide (y = [])
  | some (d, C) =>
    if (leafNeighbors C (fun _ : Fin d.length => false)).card = 1 then
      decide ((∃ v : Fin d.length → Bool, List.ofFn v = y ∧ v ≠ (fun _ => false) ∧
          (leafNeighbors C v).card = 1) ∨
        ∃ u v : Fin d.length → Bool, List.ofFn u ++ List.ofFn v = y ∧
          u ∈ leafNeighbors C v ∧ v ∉ leafNeighbors C u)
    else decide (y = [])

/-- **The class PPA.** `PPA` is the class of total search problems many-one reducible to LEAF:
`PPA = syntacticClass leaf = {R | R ∈ TFNP ∧ SearchRed R leaf}`.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE
(2019), arXiv:1912.03729. -/
noncomputable def PPA : Set SearchRel :=
  syntacticClass leaf

/-! ### The Buss–Johnson operator `&` -/

/-- **The Buss–Johnson operator on two search problems.** For search relations `S₀` and `S₁`, the
search relation `S₀ & S₁` on inputs `(x, b) ∈ {0,1}* × {0,1}`: an input that decodes to a pair
`(x, b)` of a bitstring `x` and a bit `b` has as solutions the solutions of `x` viewed as an
instance of `S_b`, that is, of `S₀` when `b = 0` (`false`) and of `S₁` when `b = 1` (`true`). An
input that does not decode has exactly the empty bitstring as a solution. This is the form that
Göös, Kamath, Sotiraki and Zampetakis give; Buss and Johnson's takes an instance of each problem
and a bit.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467; Samuel
R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems",
Annals of Pure and Applied Logic 163(9) (2012). -/
def andProblem (S₀ S₁ : SearchRel) : SearchRel := fun x y =>
  match bitDecode (α := List Bool × Bool) x with
  | none => decide (y = [])
  | some (x', b) => if b then S₁ x' y else S₀ x' y

/-- **The class `M₀ & M₁`.** For search relations `S₀` and `S₁`, the class of total search
problems many-one reducible to `S₀ & S₁` (`andProblem S₀ S₁`):
`andClass S₀ S₁ = {R | R ∈ TFNP ∧ SearchRed R (andProblem S₀ S₁)}`. For the classes `M₀` and
`M₁` with complete problems `S₀` and `S₁`, it is the class `M₀ & M₁`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467; Samuel
R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems",
Annals of Pure and Applied Logic 163(9) (2012). -/
def andClass (S₀ S₁ : SearchRel) : Set SearchRel :=
  syntacticClass (andProblem S₀ S₁)

/-- **The Buss–Johnson operator on finitely many search problems.** For a finite set `I ⊆ ℕ` of
indices and search relations `Sᵢ` (`i ∈ ℕ`), the search relation `&_{i ∈ I} Sᵢ` on inputs
`(x, i) ∈ {0,1}* × ℕ`: an input that decodes to a pair `(x, i)` of a bitstring `x` and an index
`i ∈ I` has as solutions the solutions of `x` viewed as an instance of `Sᵢ`. An input that does
not decode, or that decodes to a pair `(x, i)` with `i ∉ I`, has exactly the empty bitstring as
a solution.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467; Samuel
R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems",
Annals of Pure and Applied Logic 163(9) (2012). -/
def bigAndProblem (I : Finset ℕ) (S : ℕ → SearchRel) : SearchRel := fun x y =>
  match bitDecode (α := List Bool × ℕ) x with
  | none => decide (y = [])
  | some (x', i) => if i ∈ I then S i x' y else decide (y = [])

/-- **The class `&_{i ∈ I} Mᵢ`.** For a finite set `I ⊆ ℕ` of indices and search relations `Sᵢ`
(`i ∈ ℕ`), the class of total search problems many-one reducible to `&_{i ∈ I} Sᵢ`
(`bigAndProblem I S`): `bigAndClass I S = {R | R ∈ TFNP ∧ SearchRed R (bigAndProblem I S)}`. For
the classes `Mᵢ` (`i ∈ I`) with complete problems `Sᵢ`, it is the class `&_{i ∈ I} Mᵢ`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467; Samuel
R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems",
Annals of Pure and Applied Logic 163(9) (2012). -/
def bigAndClass (I : Finset ℕ) (S : ℕ → SearchRel) : Set SearchRel :=
  syntacticClass (bigAndProblem I S)

end Cslib.Complexity.ModularTotalSearch
