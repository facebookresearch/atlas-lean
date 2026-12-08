/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EulerianTurningCost
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Decision problems for Eulerian circuits with turning costs

This module encodes the decision problems of Ellis-Monaghan, McDowell, Moffatt and Pangborn as
languages of bitstrings, decoded with the canonical `MetaMathlibExt.BitstringEncoding`.

An instance `(n, E, C, a, b)` has vertices `0, ..., n - 1`, the list `E` of edges (the `k`-th
entry `(u, v)` is edge `k`, with endpoints `u` and `v`), a list `C` of turning-cost entries
`(v, i, j, p, q)` giving the pairing of edges `i` and `j` at vertex `v` the cost `p / q`
(pairings without an entry cost `0`; a well-formed instance has at most one entry for each
pairing), and the cost bound `a / b`. A plane instance adds, for each
vertex, the list of its edges in cyclic order around it.

* `eulerianTurningCostDec`: the graph is a loopless Eulerian multigraph and has an Eulerian
  circuit of turning cost at most `a / b` (Problem 2);
* `zeroOneEulerianTurningCostDec`: moreover every listed cost is `0` or `1` and the bound is `0`,
  so the question is whether a zero-cost Eulerian circuit exists (Problem 3);
* `zeroOneEulerianTurningCostMaxDegreeEightDec`: moreover every vertex has degree at most `8`;
* `planeATrailTurningCostDec`: the multigraph is connected and has an edge, the cyclic orders
  form a rotation system with `n + F = |E| + 2` faces `F`, every vertex has four incident edges,
  and there is an Eulerian circuit of turning cost at most `a / b` all of whose consecutive edges
  occur, and are consecutive, in the cyclic order at their common vertex.

Undecodable bitstrings, and bitstrings decoding to malformed instances, are rejected.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problems 2 and 3
(Section 2) and Section 5.
-/

@[expose] public section

open scoped NNRat

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-- **Encoded turning-cost instance.** An encoded instance of EULERIAN CIRCUIT WITH TURNING COSTS is
a tuple $(n, E, C, a, b)$ of natural numbers and lists: $n$ is the number of vertices
$0, \dots, n - 1$; the $k$-th entry $(u, v)$ of the list $E$ is edge $k$, with endpoints $u$ and
$v$; each entry $(v, i, j, p, q)$ of the list $C$ assigns the cost $p / q$ to the pairing of edges
$i$ and $j$ at vertex $v$; and $a / b$ is the cost bound.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 2 (Section 2).
-/
abbrev TurningCostInstance : Type := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ

namespace TurningCostInstance

variable (i : TurningCostInstance)

/-- **Edges of an instance within range and without loops.** The edges of an instance
$(n, E, C, a, b)$ are valid when every entry $(u, v)$ of $E$ satisfies $u < n$, $v < n$ and
$u \ne v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def EdgesValid : Prop :=
  ∀ p ∈ i.2.1, p.1 < i.1 ∧ p.2 < i.1 ∧ p.1 ≠ p.2

/-- **Well-formed turning-cost instance.** An instance $(n, E, C, a, b)$ is well formed when its
edges are valid, no two entries of $C$ have the same vertex and the same unordered pair of edges
(the triples $(v, \min(i, j), \max(i, j))$ of the entries $(v, i, j, p, q)$ of $C$ are pairwise
distinct), every entry $(v, i, j, p, q)$ of $C$ has $q > 0$, and $b > 0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 2 (Section 2).
-/
def WellFormed : Prop :=
  i.EdgesValid ∧ (i.2.2.1.map fun c => (c.1, min c.2.1 c.2.2.1, max c.2.1 c.2.2.1)).Nodup ∧
    (∀ c ∈ i.2.2.1, 0 < c.2.2.2.2) ∧ 0 < i.2.2.2.2

/-- **Multigraph of an instance.** For an instance $(n, E, C, a, b)$ whose edges are valid, its
multigraph is the edge-indexed multigraph with vertices $0, \dots, n - 1$ and edges
$0, \dots, m - 1$, where $m$ is the length of $E$, in which edge $k$ has the two entries of the
$k$-th element of $E$ as endpoints.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def multigraph (h : i.EdgesValid) : EdgeIndexedMultigraph (Fin i.1) (Fin i.2.1.length) where
  ends k := s(⟨(i.2.1.get k).1, (h _ (List.get_mem _ _)).1⟩,
    ⟨(i.2.1.get k).2, (h _ (List.get_mem _ _)).2.1⟩)
  loopless := by
    intro k v hk
    have hne := (h _ (List.get_mem i.2.1 k)).2.2
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hne (congrArg Fin.val (h1.trans h2.symm))

/-- **Turning cost of a pairing in an instance.** For an instance $(n, E, C, a, b)$ and natural
numbers $v$, $e$, $f$, if some entry $(v', i, j, p, q)$ of $C$ has $v' = v$ and $(i, j) = (e, f)$ or
$(i, j) = (f, e)$, the cost is $p / q$ for the first such entry, computed in the non-negative
rationals with $p / 0 = 0$; otherwise the cost is $0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Definition 1 (Section
2). -/
def pairCost (v e f : ℕ) : ℚ≥0 :=
  match i.2.2.1.find? (fun c => c.1 = v ∧ ((c.2.1 = e ∧ c.2.2.1 = f) ∨
      (c.2.1 = f ∧ c.2.2.1 = e))) with
  | some c => (c.2.2.2.1 : ℚ≥0) / c.2.2.2.2
  | none => 0

/-- **The turning cost of a pairing does not depend on its order.** For every instance and all
natural numbers $v$, $e$ and $f$, the turning cost of the pairing of $e$ and $f$ at $v$ equals the
turning cost of the pairing of $f$ and $e$ at $v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Definition 1 (Section
2). -/
theorem pairCost_comm (v e f : ℕ) : i.pairCost v e f = i.pairCost v f e := by
  unfold pairCost
  have : (fun c : ℕ × ℕ × ℕ × ℕ × ℕ => decide (c.1 = v ∧ ((c.2.1 = e ∧ c.2.2.1 = f) ∨
      (c.2.1 = f ∧ c.2.2.1 = e)))) = (fun c => decide (c.1 = v ∧ ((c.2.1 = f ∧ c.2.2.1 = e) ∨
      (c.2.1 = e ∧ c.2.2.1 = f)))) := by
    funext c
    exact decide_eq_decide.mpr (and_congr_right fun _ => or_comm)
  rw [this]

/-- **Turning costs of an instance.** The turning costs of an instance are
$w_v(\{e, f\}) = c(v, e, f)$, where $c$ is the turning cost of a pairing in the instance, for every
vertex $v < n$ and all edge indices $e$ and $f$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Definition 1 (Section
2). -/
def costs : TurningCosts (Fin i.1) (Fin i.2.1.length) := fun v =>
  Sym2.lift ⟨fun e f => i.pairCost v e f, fun e f => i.pairCost_comm v e f⟩

/-- **Cost bound of an instance.** The cost bound of an instance $(n, E, C, a, b)$ is $a / b$ in the
non-negative rationals, with $a / 0 = 0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 2 (Section 2).
-/
def bound : ℚ≥0 := (i.2.2.2.1 : ℚ≥0) / i.2.2.2.2

/-- **Yes-instance of EULERIAN CIRCUIT WITH TURNING COSTS.** An instance is a yes-instance when it
is well formed, its multigraph is Eulerian, and its multigraph has a closed indexed walk that is
Eulerian and whose turning cost for the turning costs of the instance is at most the cost bound.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 2 (Section 2).
-/
def IsYes : Prop :=
  ∃ h : i.WellFormed, (i.multigraph h.1).IsEulerianGraph ∧
    ∃ (u : Fin i.1) (p : (i.multigraph h.1).IndexedWalk u u),
      p.IsEulerian ∧ p.turningCost i.costs ≤ i.bound

/-- **Zero-one instance.** An instance $(n, E, C, a, b)$ is a zero-one instance when every entry
$(v, i, j, p, q)$ of $C$ has $p = 0$ or $p = q$, and $a = 0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 3 (Section 2).
-/
def IsZeroOne : Prop :=
  (∀ c ∈ i.2.2.1, c.2.2.2.1 = 0 ∨ c.2.2.2.1 = c.2.2.2.2) ∧ i.2.2.2.1 = 0

/-- **Instance of maximum degree at most eight.** An instance has maximum degree at most eight when
its edges are valid and the maximum degree of its multigraph is at most $8$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 4 (Section 5).
-/
def MaxDegreeLeEight : Prop :=
  ∃ h : i.EdgesValid, (i.multigraph h).maxDegree ≤ 8

end TurningCostInstance

open MetaMathlibExt.BitstringEncoding in
open Classical in
/-- **EULERIAN CIRCUIT WITH TURNING COSTS as a decision problem.** The decision problem accepts a
bitstring exactly when it decodes, with the canonical bitstring encoding, to a yes-instance of
EULERIAN CIRCUIT WITH TURNING COSTS; undecodable bitstrings are rejected.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 2 (Section 2).
-/
noncomputable def eulerianTurningCostDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match bitDecode (α := TurningCostInstance) x with
    | some i => decide i.IsYes
    | none => false

open MetaMathlibExt.BitstringEncoding in
open Classical in
/-- **ZERO-COST EULERIAN CIRCUIT WITH 0/1 TURNING COSTS as a decision problem.** The decision
problem accepts a bitstring exactly when it decodes, with the canonical bitstring encoding, to a
zero-one instance that is a yes-instance of EULERIAN CIRCUIT WITH TURNING COSTS; undecodable
bitstrings are rejected.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 3 (Section 2).
-/
noncomputable def zeroOneEulerianTurningCostDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match bitDecode (α := TurningCostInstance) x with
    | some i => decide (i.IsZeroOne ∧ i.IsYes)
    | none => false

open MetaMathlibExt.BitstringEncoding in
open Classical in
/-- **ZERO-COST EULERIAN CIRCUIT WITH 0/1 TURNING COSTS on maximum degree 8.** The decision problem
accepts a bitstring exactly when it decodes, with the canonical bitstring encoding, to a zero-one
instance of maximum degree at most eight that is a yes-instance of EULERIAN CIRCUIT WITH TURNING
COSTS; undecodable bitstrings are rejected.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 4 (Section 5).
-/
noncomputable def zeroOneEulerianTurningCostMaxDegreeEightDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match bitDecode (α := TurningCostInstance) x with
    | some i => decide (i.IsZeroOne ∧ i.MaxDegreeLeEight ∧ i.IsYes)
    | none => false

/-- **Encoded plane turning-cost instance.** An encoded plane turning-cost instance is a pair
$(I, R)$ of a turning-cost instance $I$ and a list $R$ whose $v$-th entry lists edge indices,
intended as the cyclic order of the edges around vertex $v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
abbrev PlaneTurningCostInstance : Type := TurningCostInstance × List (List ℕ)

namespace PlaneTurningCostInstance

variable (i : PlaneTurningCostInstance)

/-- **Rotation at a vertex.** For a plane instance $(I, R)$ and a natural number $v$, the rotation
at $v$ is the $v$-th entry of $R$, and the empty list when $R$ has at most $v$ entries.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def rotation (v : ℕ) : List ℕ := i.2.getD v []

/-- **Endpoint pair of an encoded edge.** For a plane instance whose turning-cost instance has edge
list $E$, the endpoint pair of edge $k$ is the $k$-th entry of $E$, and $(0, 0)$ when $E$ has at
most $k$ entries.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def edge (k : ℕ) : ℕ × ℕ := i.1.2.1.getD k (0, 0)

/-- **Rotation system of an instance.** A plane instance with $n$ vertices and $m$ edges has a
rotation system when, for every vertex $v < n$, the rotation at $v$ has no repeated entry, every
entry $k$ of it satisfies $k < m$ and has $v$ as an endpoint of edge $k$, and every $k < m$ such
that $v$ is an endpoint of edge $k$ occurs in it.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def IsRotationSystem : Prop :=
  ∀ v < i.1.1, (i.rotation v).Nodup ∧
    (∀ k ∈ i.rotation v, k < i.1.2.1.length ∧ ((i.edge k).1 = v ∨ (i.edge k).2 = v)) ∧
    ∀ k < i.1.2.1.length, ((i.edge k).1 = v ∨ (i.edge k).2 = v) → k ∈ i.rotation v

/-- **Four-regular rotation system.** A plane instance with $n$ vertices is four-regular when the
rotation at every vertex $v < n$ has length $4$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 3 (Section 5).
-/
def IsFourRegular : Prop :=
  ∀ v < i.1.1, (i.rotation v).length = 4

/-- **Successor of an edge in the rotation at a vertex.** For a plane instance, a vertex $v$ and an
edge index $k$, let $\rho$ be the rotation at $v$, of length $r$, and let $t$ be the position of $k$
in $\rho$, with $t = r$ when $k$ does not occur. The successor is the entry of $\rho$ at position
$(t + 1) \bmod r$, and $0$ when that position is out of range.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def next (v k : ℕ) : ℕ :=
  (i.rotation v).getD (((i.rotation v).idxOf k + 1) % (i.rotation v).length) 0

/-- **Tail vertex of a dart.** Darts of a plane instance are natural numbers $d = 2k + s$ with
$s \in \{0, 1\}$, standing for edge $k = \lfloor d / 2 \rfloor$ seen from its first endpoint when
$s = 0$ and from its second endpoint when $s = 1$. The tail of $d$ is that endpoint of edge
$\lfloor d / 2 \rfloor$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def tail (d : ℕ) : ℕ :=
  if d % 2 = 0 then (i.edge (d / 2)).1 else (i.edge (d / 2)).2

/-- **Face successor of a dart.** For a dart $d$ of a plane instance, let $d'$ be the dart of the
same edge seen from the other side ($d + 1$ for even $d$ and $d - 1$ for odd $d$), let $v$ be the
tail of $d'$, and let $k$ be the successor of edge $\lfloor d' / 2 \rfloor$ in the rotation at $v$.
The face successor of $d$ is $2k$ when the first endpoint of edge $k$ is $v$, and $2k + 1$
otherwise.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def faceStep (d : ℕ) : ℕ :=
  let d' := if d % 2 = 0 then d + 1 else d - 1
  let v := i.tail d'
  let k := i.next v (d' / 2)
  2 * k + if (i.edge k).1 = v then 0 else 1

/-- **Number of faces of a rotation system.** For a plane instance with $m$ edges, the number of
faces is the number of darts $d < 2m$ such that $d \le \varphi^j(d)$ for every $j < 2m$, where
$\varphi$ is the face successor.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def numFaces : ℕ :=
  ((List.range (2 * i.1.2.1.length)).filter fun d =>
    (List.range (2 * i.1.2.1.length)).all fun n => d ≤ (i.faceStep)^[n] d).length

/-- **Connected plane rotation system.** A plane instance $(I, R)$ with $n$ vertices and $m$ edges
is a connected plane rotation system when it has a rotation system, $m \ge 1$, the edges of $I$ are
valid, the underlying simple graph of the multigraph of $I$ is connected, and the number of faces
$F$ satisfies Euler's relation $n + F = m + 2$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2 and Theorem 3
(Section 5). -/
def IsConnectedPlane : Prop :=
  i.IsRotationSystem ∧ 0 < i.1.2.1.length ∧
    (∃ h : i.1.EdgesValid, (i.1.multigraph h).underlying.Connected) ∧
    i.1.1 + i.numFaces = i.1.2.1.length + 2

/-- **Edges consecutive in the rotation at a vertex.** For a plane instance and a vertex $v$, edges
$k$ and $k'$ are consecutive at $v$ when both occur in the rotation at $v$, and $k'$ is the
successor of $k$ in the rotation at $v$ or $k$ is the successor of $k'$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def AdjacentAt (v k k' : ℕ) : Prop :=
  k ∈ i.rotation v ∧ k' ∈ i.rotation v ∧ (i.next v k = k' ∨ i.next v k' = k)

/-- **Yes-instance of the plane A-trail turning-cost problem.** A plane instance $(I, R)$ is a
yes-instance when $I$ is well formed, the multigraph of $I$ is Eulerian, the plane instance is a
connected plane rotation system and four-regular, and the multigraph has a closed indexed walk that
is Eulerian, whose every turn $(v, \{e, f\})$ has $e$ and $f$ consecutive at $v$, and whose turning
cost for the turning costs of $I$ is at most the cost bound of $I$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 3 (Section 5).
-/
def IsYes : Prop :=
  ∃ h : i.1.WellFormed, (i.1.multigraph h.1).IsEulerianGraph ∧ i.IsConnectedPlane ∧
    i.IsFourRegular ∧
    ∃ (u : Fin i.1.1) (p : (i.1.multigraph h.1).IndexedWalk u u), p.IsEulerian ∧
      (∀ t ∈ p.turns, ∃ a b : Fin i.1.2.1.length, t.2 = s(a, b) ∧ i.AdjacentAt t.1 a b) ∧
      p.turningCost i.1.costs ≤ i.1.bound

end PlaneTurningCostInstance

open MetaMathlibExt.BitstringEncoding in
open Classical in
/-- **Minimum-cost A-trails in four-regular plane graphs as a decision problem.** The decision
problem accepts a bitstring exactly when it decodes, with the canonical bitstring encoding, to a
yes-instance of the plane A-trail turning-cost problem; undecodable bitstrings are rejected.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 3 (Section 5).
-/
noncomputable def planeATrailTurningCostDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match bitDecode (α := PlaneTurningCostInstance) x with
    | some i => decide i.IsYes
    | none => false

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
