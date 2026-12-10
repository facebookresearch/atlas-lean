/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetworkDAGDecomposition
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import Mathlib.Tactic.Linarith

/-!
# Flow decompositions of s–t DAGs and the k-Flow Decomposition problem

Kloster, Kuinke, O'Brien, Reidl, Sánchez Villaamil, Sullivan and van der Poel study the following
problem for transcript assembly. A flow decomposition of a flow `f` on a directed acyclic graph
with a single source `s` and a single sink `t` is a family of `s`–`t` paths `p₁, …, p_k` with
positive integer weights `w₁, …, w_k` such that every arc `e` carries
`f e = ∑ {wᵢ | e ∈ pᵢ}`. **k-Flow Decomposition** asks whether a decomposition into at most `k`
paths exists. Their dynamic program scans a topological ordering `v₁, …, vₙ` and, for each
prefix `Sᵢ = {v₁, …, vᵢ}`, enumerates the *routings* of the `k` paths over the cut `A⁺(Sᵢ)` of
arcs leaving `Sᵢ`, each an *extension* of a routing of the previous cut.

Networks are arc networks `tail head : E → V` with parallel arcs told apart by identity; paths are
arc lists that are walks from `s` to `t` (`IsArcWalk`), and the weighted arc load is the edge volume
`edgeVolume` of `MathlibExt.Combinatorics.Graph.ArcNetwork`.

The results proved here, for an arc network on a finite arc type with a vertex numbering `ord`
that increases strictly along every arc, a flow `f`, and a flow decomposition `(p, w)` of `f`
into `k` walks from `s` to `t`:

* exactly one entry `e` of a walk from `o` to `d` satisfies `ord (tail e) < i ≤ ord (head e)`,
  whenever `ord o < i ≤ ord d` (`countP_cross_eq_one`);
* for `ord s < i ≤ ord t`, the flows on the arcs of the top-cut `topCut tail head ord i`, the arcs
  `e` with `ord (tail e) < i ≤ ord (head e)`, add up to the total weight `∑ⱼ wⱼ`
  (`sum_topCut_flow_eq`);
* for `ord s < i ≤ ord t` and a flow that is positive on every arc, the arcs the paths use on
  `topCut tail head ord i` form a routing (`exists_isRouting`), so that top-cut has at most `k`
  arcs (`card_topCut_le`); for `ord s < i` and `i + 1 ≤ ord t`, the arcs a family of `s`–`t`
  walks uses on two consecutive top-cuts form an extension (`isExtension_of_mem`);
* every weight is at most the flow on each arc of its path (`weight_le_flow`), and the flow takes
  at most `2 ^ k` values (`card_image_flow_le`);
* for any arc network on a finite arc type and any vertex numbering, there are at most `k ^ k`
  routings of `k` paths over any top-cut (`card_routings_le`).

The module also states the decision problems of the source, as functions of canonically encoded
bitstrings: k-Flow Decomposition (`kfdParam`), k-Flow Weight Assignment (`kfwaDec`), and the
restricted-weight variants U-k-Flow Decomposition (`weightSetKfdParam`) and U-k-Flow Routing
(`weightSetKfrParam`).

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Sections 1–3 (problem k-Flow Decomposition, Definition 2, Lemmas 3–5),
Section 4.1 (the top-cut lower bound on `k`), Section 6 (problems U-k-FD and U-k-FR) and
Section 7 (problem k-Flow Weight Assignment), <https://doi.org/10.48550/arXiv.1706.07851>.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlowDecomposition

open MathlibExt.Combinatorics.Graph.ArcNetwork

variable {V E : Type*}

/-! ## Networks, decompositions and the problems of the source -/

/-- **s–t DAGs.** The arc network `tail head : E → V` is an `s`–`t` DAG when some rank
`r : V → ℕ` satisfies `r (tail e) < r (head e)` for every arc `e`, no arc enters `s`, no arc leaves
`t`, the tail of every arc is `s` or the head of some arc, and the head of every arc is `t` or the
tail of some arc.

Parallel arcs are allowed, and vertices on no arc are unconstrained.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 2, "Notation" (a DAG with a single source `s` and a
single sink `t`). -/
def IsSTDag (tail head : E → V) (s t : V) : Prop :=
  (∃ r : V → ℕ, ∀ e, r (tail e) < r (head e)) ∧ (∀ e, head e ≠ s) ∧ (∀ e, tail e ≠ t) ∧
    (∀ e, tail e ≠ s → ∃ e', head e' = tail e) ∧ (∀ e, head e ≠ t → ∃ e', tail e' = head e)

/-- **Flow decompositions.** Let `tail head : E → V` be an arc network with vertices `s` and `t`,
`f : E → ℕ` an arc flow, `p : Fin k → List E` a family of arc lists and `w : Fin k → ℕ` a family of
weights. The pair `(p, w)` is a flow decomposition of `f` when every `p i` is a walk from `s` to
`t` (`IsArcWalk tail head s t (p i)`), every weight `w i` is positive, and every arc `e` satisfies
`f e = ∑ i, w i * (p i).count e`, written as the edge volume `edgeVolume p w e` over `ℝ`.

Occurrence counts take the place of the source's indicator `𝟏_{pᵢ}(e)`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (displayed definition of a flow decomposition) and
Section 3 (positive integer weights). -/
def IsFlowDecomposition [DecidableEq E] (tail head : E → V) (s t : V) (f : E → ℕ) {k : ℕ}
    (p : Fin k → List E) (w : Fin k → ℕ) : Prop :=
  (∀ i, IsArcWalk tail head s t (p i)) ∧ (∀ i, 0 < w i) ∧
    ∀ e, (f e : ℝ) = edgeVolume p (fun i => (w i : ℝ)) e

/-- **Flow decompositions into at most `k` paths.** The flow `f` has a flow decomposition into at
most `k` paths when `IsFlowDecomposition tail head s t f p w` holds for some `j ≤ k`, some arc lists
`p : Fin j → List E` and some weights `w : Fin j → ℕ`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1, problem k-Flow Decomposition. -/
def HasFlowDecomposition [DecidableEq E] (tail head : E → V) (s t : V) (f : E → ℕ) (k : ℕ) :
    Prop :=
  ∃ j ≤ k, ∃ (p : Fin j → List E) (w : Fin j → ℕ), IsFlowDecomposition tail head s t f p w

/-- **Weight assignments for prescribed paths.** The arc lists `p : Fin k → List E` have a weight
assignment for the flow `f` when `IsFlowDecomposition tail head s t f p w` holds for some weights
`w : Fin k → ℕ`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 7, problem k-Flow Weight Assignment. -/
def HasWeightAssignment [DecidableEq E] (tail head : E → V) (s t : V) (f : E → ℕ) {k : ℕ}
    (p : Fin k → List E) : Prop :=
  ∃ w : Fin k → ℕ, IsFlowDecomposition tail head s t f p w

/-- **Flow decompositions with weights in a set.** For `U : Set ℕ`, the flow `f` has a flow
decomposition into `k` paths with weights in `U` when `IsFlowDecomposition tail head s t f p w`
holds for some arc lists `p : Fin k → List E` and some weights `w : Fin k → ℕ` with `w i ∈ U` for
every `i`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Decomposition. -/
def HasDecompositionWithWeightsIn [DecidableEq E] (tail head : E → V) (s t : V) (f : E → ℕ)
    (U : Set ℕ) (k : ℕ) : Prop :=
  ∃ (p : Fin k → List E) (w : Fin k → ℕ), IsFlowDecomposition tail head s t f p w ∧ ∀ i, w i ∈ U

/-- **Paths for prescribed weights.** The weights `w : Fin k → ℕ` have paths for the flow `f` when
`IsFlowDecomposition tail head s t f p w` holds for some arc lists `p : Fin k → List E`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Routing. -/
def HasPathsForWeights [DecidableEq E] (tail head : E → V) (s t : V) (f : E → ℕ) {k : ℕ}
    (w : Fin k → ℕ) : Prop :=
  ∃ p : Fin k → List E, IsFlowDecomposition tail head s t f p w

/-- **Flow decompositions with natural-number arc identities.** Let `tail head : E → V` be an arc
network with decidable equality on arcs, `s` and `t` vertices, `f : E → ℕ` a flow,
`p : Fin k → List E` a family of arc lists and `w : Fin k → ℕ` a family of weights. Then `(p, w)`
is a flow decomposition of `f` if and only if every `p i` is a walk from `s` to `t`, every `w i` is
positive, and `f e = ∑ i, w i * (p i).count e` holds in `ℕ` for every arc `e`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (displayed definition of a flow decomposition). -/
theorem isFlowDecomposition_iff [DecidableEq E] {tail head : E → V} {s t : V} {f : E → ℕ}
    {k : ℕ} {p : Fin k → List E} {w : Fin k → ℕ} :
    IsFlowDecomposition tail head s t f p w ↔ (∀ i, IsArcWalk tail head s t (p i)) ∧
      (∀ i, 0 < w i) ∧ ∀ e, f e = ∑ i, w i * (p i).count e := by
  unfold IsFlowDecomposition edgeVolume
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun e => ?_
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast
  rfl

/-! ## Top-cuts, routings and extensions -/

/-- **Topological ordering cuts.** For a vertex numbering `ord : V → ℕ` and `i : ℕ`, the top-cut
`topCut tail head ord i` is the finite set of arcs `e` with `ord (tail e) < i ≤ ord (head e)`, the
arcs leaving `{v | ord v < i}`.

With `ord vⱼ = j - 1` along a topological ordering `v₁, …, vₙ` this is the source's cut
`A⁺(Sᵢ)` of arcs leaving `Sᵢ = {v₁, …, vᵢ}`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 2, "Terminology". -/
def topCut [Fintype E] (tail head : E → V) (ord : V → ℕ) (i : ℕ) : Finset E :=
  Finset.univ.filter fun e => ord (tail e) < i ∧ i ≤ ord (head e)

/-- **Routings.** A routing of `k` paths out of `{v | ord v < i}` is a map `g : Fin k → E` whose
values lie in `topCut tail head ord i` and which takes every arc of that cut as a value.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Definition 2 (a surjective map from `[k]` onto
`A⁺(Sᵢ)`). -/
def IsRouting [Fintype E] (tail head : E → V) (ord : V → ℕ) (i : ℕ) {k : ℕ} (g : Fin k → E) :
    Prop :=
  (∀ j, g j ∈ topCut tail head ord i) ∧ ∀ e ∈ topCut tail head ord i, ∃ j, g j = e

/-- **Extensions of routings.** The map `g' : Fin k → E` extends `g : Fin k → E` at number `i`
when, for every `j`, `g' j = g j` if the tail of `g' j` is not numbered `i`, and the head of `g j`
is numbered `i` if the tail of `g' j` is numbered `i`.

For routings `g` out of `Sᵢ` and `g'` out of `S_{i+1}`, with `ord vⱼ = j - 1`, the added vertex
`v_{i+1}` is the one numbered `i`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Definition 2. -/
def IsExtension (tail head : E → V) (ord : V → ℕ) (i : ℕ) {k : ℕ} (g g' : Fin k → E) : Prop :=
  ∀ j, (ord (tail (g' j)) ≠ i → g' j = g j) ∧ (ord (tail (g' j)) = i → ord (head (g j)) = i)

/-! ## Encoded instances and decision problems -/

/-- **Encoded flow networks.** A triple `(s, t, A)` of natural numbers `s` and `t` and a list `A`
of arcs `((u, v), c)`, each from vertex `u` to vertex `v` with flow value `c`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (the input `(G, f)` of k-Flow Decomposition). -/
abbrev NetworkCode := ℕ × ℕ × List ((ℕ × ℕ) × ℕ)

/-- **Tails of encoded arcs.** In a list `A` of arcs `((u, v), c)`, the tail of the arc at
position `e` is its `u`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (the input `(G, f)` of k-Flow Decomposition). -/
def arcTail (A : List ((ℕ × ℕ) × ℕ)) (e : Fin A.length) : ℕ := (A.get e).1.1

/-- **Heads of encoded arcs.** In a list `A` of arcs `((u, v), c)`, the head of the arc at
position `e` is its `v`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (the input `(G, f)` of k-Flow Decomposition). -/
def arcHead (A : List ((ℕ × ℕ) × ℕ)) (e : Fin A.length) : ℕ := (A.get e).1.2

/-- **Flows of encoded arcs.** In a list `A` of arcs `((u, v), c)`, the flow on the arc at
position `e` is its `c`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (the input `(G, f)` of k-Flow Decomposition). -/
def arcFlow (A : List ((ℕ × ℕ) × ℕ)) (e : Fin A.length) : ℕ := (A.get e).2

open Classical in
/-- **The k-Flow Decomposition problem.** On a bitstring `x` and a parameter `k`, the answer is
true exactly when `x` decodes, under the canonical bitstring encoding, to a network `(s, t, A)` such
that the arcs of `A` (the positions of `A`, with `arcTail A`, `arcHead A` and `arcFlow A`) form an
`s`–`t` DAG whose flow has a flow decomposition into at most `k` paths. A bitstring that decodes to
no network is answered false.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1, problem k-Flow Decomposition, parameterized by
`k`. -/
noncomputable def kfdParam (x : List Bool) (k : ℕ) : Bool :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := NetworkCode) x with
  | some (s, t, A) => decide (IsSTDag (arcTail A) (arcHead A) s t ∧
      HasFlowDecomposition (arcTail A) (arcHead A) s t (arcFlow A) k)
  | none => false

open Classical in
/-- **The k-Flow Weight Assignment problem.** On a bitstring `x`, the answer is true exactly when
`x` decodes, under the canonical bitstring encoding, to a pair of a network `(s, t, A)` and a list
`P` of lists of natural numbers such that the arcs of `A` form an `s`–`t` DAG and, for the arc
lists `p j : List (Fin A.length)` whose positions are the entries of the `j`-th list of `P`, the
family `p` has a weight assignment for the flow `arcFlow A`. A bitstring that decodes to no such
pair, or a list of `P` with an entry that is not a position of `A`, is answered false.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 7, problem k-Flow Weight Assignment. -/
noncomputable def kfwaDec (x : List Bool) : Bool :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := NetworkCode × List (List ℕ)) x with
  | some ((s, t, A), P) => decide (IsSTDag (arcTail A) (arcHead A) s t ∧
      ∃ p : Fin P.length → List (Fin A.length), (∀ j, (p j).map Fin.val = P.get j) ∧
        HasWeightAssignment (arcTail A) (arcHead A) s t (arcFlow A) p)
  | none => false

open Classical in
/-- **The U-k-Flow Decomposition problem.** On a bitstring `x` and a parameter `k`, the answer is
true exactly when `x` decodes, under the canonical bitstring encoding, to a pair of a network
`(s, t, A)` and a list `U` of natural numbers such that the arcs of `A` form an `s`–`t` DAG whose
flow has a flow decomposition into `k` paths with weights in the set of entries of `U`. A bitstring
that decodes to no such pair is answered false.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Decomposition, parameterized by
`k`. -/
noncomputable def weightSetKfdParam (x : List Bool) (k : ℕ) : Bool :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := NetworkCode × List ℕ) x with
  | some ((s, t, A), U) => decide (IsSTDag (arcTail A) (arcHead A) s t ∧
      HasDecompositionWithWeightsIn (arcTail A) (arcHead A) s t (arcFlow A) {u | u ∈ U} k)
  | none => false

open Classical in
/-- **The U-k-Flow Routing problem.** On a bitstring `x` and a parameter `k`, the answer is true
exactly when `x` decodes, under the canonical bitstring encoding, to a triple of a network
`(s, t, A)` and lists `U` and `w` of natural numbers such that the arcs of `A` form an `s`–`t` DAG,
`w` has length `k`, every entry of `w` is an entry of `U`, and the weights `w` (the `j`-th path
weighted by the `j`-th entry) have paths for the flow `arcFlow A`. A bitstring that decodes to no
such triple is answered false.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Routing, parameterized by `k`. -/
noncomputable def weightSetKfrParam (x : List Bool) (k : ℕ) : Bool :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := NetworkCode × List ℕ × List ℕ) x with
  | some ((s, t, A), U, w) => decide (IsSTDag (arcTail A) (arcHead A) s t ∧ w.length = k ∧
      (∀ u ∈ w, u ∈ U) ∧
      HasPathsForWeights (arcTail A) (arcHead A) s t (arcFlow A) (fun j : Fin w.length => w.get j))
  | none => false

/-! ## Paths crossing top-cuts -/

section Crossing

variable {tail head : E → V} {ord : V → ℕ}

/-- **Membership in a top-cut.** An arc `e` lies in `topCut tail head ord i` exactly when
`ord (tail e) < i ≤ ord (head e)`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 2, "Terminology". -/
@[simp] theorem mem_topCut [Fintype E] {i : ℕ} {e : E} :
    e ∈ topCut tail head ord i ↔ ord (tail e) < i ∧ i ≤ ord (head e) := by
  simp [topCut]

private theorem rank_le_tail_of_mem (hr : ∀ e, ord (tail e) < ord (head e)) {o d : V}
    {l : List E} (hl : IsArcWalk tail head o d l) : ∀ e ∈ l, ord o ≤ ord (tail e) := by
  induction l generalizing o with
  | nil => simp
  | cons a l ih =>
    have hta : tail a = o := arcWalk_tail_head hl
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [hta]
    · exact (hta ▸ (hr a).le).trans (ih (walk_tail hl) e he)

private theorem exists_pred_of_mem {o d : V} {l : List E} (hl : IsArcWalk tail head o d l)
    {e : E} (he : e ∈ l) (hne : tail e ≠ o) : ∃ e' ∈ l, head e' = tail e := by
  induction l generalizing o with
  | nil => simp at he
  | cons a l ih =>
    have hta : tail a = o := arcWalk_tail_head hl
    rcases List.mem_cons.mp he with rfl | he'
    · exact absurd hta hne
    · by_cases h : tail e = head a
      · exact ⟨a, List.mem_cons_self, h.symm⟩
      · obtain ⟨e', he'l, h'⟩ := ih (walk_tail hl) he' h
        exact ⟨e', List.mem_cons_of_mem _ he'l, h'⟩

private theorem eq_of_countP_eq_one {l : List E} {P : E → Bool} (h : l.countP P = 1) {a b : E}
    (ha : a ∈ l) (hb : b ∈ l) (hPa : P a) (hPb : P b) : a = b := by
  rw [List.countP_eq_length_filter, List.length_eq_one_iff] at h
  obtain ⟨x, hx⟩ := h
  have ha' : a ∈ l.filter P := List.mem_filter.mpr ⟨ha, hPa⟩
  have hb' : b ∈ l.filter P := List.mem_filter.mpr ⟨hb, hPb⟩
  rw [hx, List.mem_singleton] at ha' hb'
  rw [ha', hb']

/-- **Every walk crosses each top-cut exactly once.** Let `tail head : E → V` be an arc network and
`ord : V → ℕ` a vertex numbering with `ord (tail e) < ord (head e)` for every arc `e`. If `l` is a
walk from `o` to `d` and `ord o < i ≤ ord d`, then exactly one entry `e` of `l` satisfies
`ord (tail e) < i ≤ ord (head e)`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), proof of Lemma 3 (the incidence of the paths on a top-cut is a
routing). -/
theorem countP_cross_eq_one (hr : ∀ e, ord (tail e) < ord (head e)) {i : ℕ}
    {o d : V} {l : List E} (hl : IsArcWalk tail head o d l) (ho : ord o < i) (hd : i ≤ ord d) :
    l.countP (fun e => decide (ord (tail e) < i ∧ i ≤ ord (head e))) = 1 := by
  induction l generalizing o with
  | nil =>
    have hod : o = d := hl.1 rfl
    subst hod
    omega
  | cons a l ih =>
    have hta : tail a = o := arcWalk_tail_head hl
    have hw := walk_tail hl
    by_cases hia : i ≤ ord (head a)
    · have hrest : l.countP (fun e => decide (ord (tail e) < i ∧ i ≤ ord (head e))) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hmem
        have h1 := rank_le_tail_of_mem hr hw e he
        simp only [decide_eq_true_eq] at hmem
        omega
      rw [List.countP_cons, hrest]
      have hcross : ord (tail a) < i ∧ i ≤ ord (head a) := ⟨hta ▸ ho, hia⟩
      simp [hcross]
    · rw [List.countP_cons, ih hw (by omega)]
      have hcross : ¬(ord (tail a) < i ∧ i ≤ ord (head a)) := fun h => hia h.2
      simp [hcross]

private theorem mem_of_mem_topCut_of_unique [Fintype E] (hr : ∀ e, ord (tail e) < ord (head e))
    {i : ℕ} {o d : V} {l : List E} (hl : IsArcWalk tail head o d l) (ho : ord o < i)
    (hd : i ≤ ord d) {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hai : a ∈ topCut tail head ord i)
    (hbi : b ∈ topCut tail head ord i) : a = b :=
  eq_of_countP_eq_one (countP_cross_eq_one hr hl ho hd) ha hb (by simpa using hai)
    (by simpa using hbi)

private theorem sum_count_eq_countP [DecidableEq E] (C : Finset E) (l : List E) :
    ∑ e ∈ C, l.count e = l.countP (fun e => decide (e ∈ C)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ← ih]
    simp only [List.count_cons, Finset.sum_add_distrib, beq_iff_eq]
    congr 1
    rw [Finset.sum_ite_eq]
    simp

/-- **The flow across each top-cut is the total weight.** Let `tail head : E → V` be an arc network
on a finite arc type with decidable equality, `ord : V → ℕ` a vertex numbering with
`ord (tail e) < ord (head e)` for every arc `e`, and `(p, w)` a flow decomposition of the flow
`f : E → ℕ` into `k` walks from `s` to `t`. If `ord s < i ≤ ord t`, then the flows on the arcs of
`topCut tail head ord i` add up to `∑ j, w j`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 2, "Notation" (the total flow `F`), and Section 3 (the
row `∑ᵢ wᵢ = F` of every linear system). -/
theorem sum_topCut_flow_eq [Fintype E] [DecidableEq E] {s t : V} {f : E → ℕ} {k : ℕ}
    {p : Fin k → List E} {w : Fin k → ℕ} (hpw : IsFlowDecomposition tail head s t f p w)
    (hr : ∀ e, ord (tail e) < ord (head e)) {i : ℕ} (hs : ord s < i) (ht : i ≤ ord t) :
    ∑ e ∈ topCut tail head ord i, f e = ∑ j, w j := by
  have key : (∑ e ∈ topCut tail head ord i, (f e : ℝ)) = ∑ j, (w j : ℝ) := by
    simp_rw [hpw.2.2, edgeVolume]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    have hc : (∑ e ∈ topCut tail head ord i, ((p j).count e : ℝ)) = 1 := by
      have h1 := sum_count_eq_countP (topCut tail head ord i) (p j)
      have h2 : (p j).countP (fun e => decide (e ∈ topCut tail head ord i)) = 1 := by
        rw [← countP_cross_eq_one hr (hpw.1 j) hs ht]
        exact List.countP_congr fun x _ => by simp
      rw [h2] at h1
      exact_mod_cast h1
    rw [hc, mul_one]
  exact_mod_cast key

/-- **Path incidence on a top-cut is a routing.** Let `tail head : E → V` be an arc network on a
finite arc type with decidable equality, `ord : V → ℕ` a vertex numbering with
`ord (tail e) < ord (head e)` for every arc `e`, `f : E → ℕ` a flow with `0 < f e` for every arc
`e`, and `(p, w)` a flow decomposition of `f` into `k` walks from `s` to `t`. If
`ord s < i ≤ ord t`, then some routing `g` of `k` paths out of `{v | ord v < i}` has `g j` on the
walk `p j` for every `j`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), proof of Lemma 3, reverse direction. -/
theorem exists_isRouting [Fintype E] [DecidableEq E] {s t : V} {f : E → ℕ} {k : ℕ}
    {p : Fin k → List E} {w : Fin k → ℕ} (hpw : IsFlowDecomposition tail head s t f p w)
    (hr : ∀ e, ord (tail e) < ord (head e)) (hf : ∀ e, 0 < f e) {i : ℕ} (hs : ord s < i)
    (ht : i ≤ ord t) :
    ∃ g : Fin k → E, IsRouting tail head ord i g ∧ ∀ j, g j ∈ p j := by
  have hex : ∀ j, ∃ e ∈ p j, e ∈ topCut tail head ord i := by
    intro j
    have h1 := countP_cross_eq_one hr (hpw.1 j) hs ht
    have h2 : 0 < (p j).countP (fun e => decide (ord (tail e) < i ∧ i ≤ ord (head e))) := by
      rw [h1]
      exact Nat.one_pos
    obtain ⟨e, he, hec⟩ := List.countP_pos_iff.mp h2
    exact ⟨e, he, by simpa using hec⟩
  choose g hgp hgc using hex
  refine ⟨g, ⟨hgc, fun e he => ?_⟩, hgp⟩
  have hfe : (f e : ℝ) ≠ 0 := by exact_mod_cast (hf e).ne'
  rw [hpw.2.2, edgeVolume] at hfe
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfe
  have hcount : (p j).count e ≠ 0 := by
    intro h0
    apply hj
    simp [h0]
  have hej : e ∈ p j := List.count_pos_iff.mp (Nat.pos_of_ne_zero hcount)
  exact ⟨j, mem_of_mem_topCut_of_unique hr (hpw.1 j) hs ht (hgp j) hej (hgc j) he⟩

/-- **A decomposition into `k` paths puts at most `k` arcs on each top-cut.** Let
`tail head : E → V` be an arc network on a finite arc type with decidable equality,
`ord : V → ℕ` a vertex numbering with `ord (tail e) < ord (head e)` for every arc `e`,
`f : E → ℕ` a flow with `0 < f e` for every arc `e`, and `(p, w)` a flow decomposition of `f` into
`k` walks from `s` to `t`. If `ord s < i ≤ ord t`, then `topCut tail head ord i` has at most `k`
arcs.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), proof of Lemma 4 (a routing of `k` paths requires every top-cut
to have at most `k` arcs) and Section 4.1 (the largest top-cut is a lower bound on `k`). -/
theorem card_topCut_le [Fintype E] [DecidableEq E] {s t : V} {f : E → ℕ} {k : ℕ}
    {p : Fin k → List E} {w : Fin k → ℕ} (hpw : IsFlowDecomposition tail head s t f p w)
    (hr : ∀ e, ord (tail e) < ord (head e)) (hf : ∀ e, 0 < f e) {i : ℕ} (hs : ord s < i)
    (ht : i ≤ ord t) : (topCut tail head ord i).card ≤ k := by
  obtain ⟨g, hg, -⟩ := exists_isRouting hpw hr hf hs ht
  calc (topCut tail head ord i).card ≤ (Finset.univ.image g).card := by
        apply Finset.card_le_card
        intro e he
        obtain ⟨j, rfl⟩ := hg.2 e he
        exact Finset.mem_image_of_mem g (Finset.mem_univ j)
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := Finset.card_fin k

/-- **Path incidence on consecutive top-cuts is an extension.** Let `tail head : E → V` be an arc
network on a finite arc type, `ord : V → ℕ` a vertex numbering with `ord (tail e) < ord (head e)`
for every arc `e`, and `p : Fin k → List E` a family of walks from `s` to `t`, with `ord s < i` and
`i + 1 ≤ ord t`. If `g j` is an entry of `p j` lying in `topCut tail head ord i` and `g' j` is an
entry of `p j` lying in `topCut tail head ord (i + 1)`, for every `j`, then `g'` extends `g` at
number `i`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), proof of Lemma 3, reverse direction (the routing out of `Sᵢ`
is an extension of the routing out of `S_{i-1}`). -/
theorem isExtension_of_mem [Fintype E] {s t : V} {k : ℕ} {p : Fin k → List E}
    (hp : ∀ j, IsArcWalk tail head s t (p j)) (hr : ∀ e, ord (tail e) < ord (head e)) {i : ℕ}
    (hs : ord s < i) (ht : i + 1 ≤ ord t) {g g' : Fin k → E}
    (hg : ∀ j, g j ∈ p j ∧ g j ∈ topCut tail head ord i)
    (hg' : ∀ j, g' j ∈ p j ∧ g' j ∈ topCut tail head ord (i + 1)) :
    IsExtension tail head ord i g g' := by
  intro j
  obtain ⟨hgp, hgc⟩ := hg j
  obtain ⟨hgp', hgc'⟩ := hg' j
  rw [mem_topCut] at hgc'
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hmem : g' j ∈ topCut tail head ord i := by
      rw [mem_topCut]
      omega
    exact mem_of_mem_topCut_of_unique hr (hp j) hs (by omega) hgp' hgp hmem hgc
  · have hne : tail (g' j) ≠ s := by
      intro h
      rw [h] at heq
      omega
    obtain ⟨e, he, hhe⟩ := exists_pred_of_mem (hp j) hgp' hne
    have hei : e ∈ topCut tail head ord i := by
      rw [mem_topCut, hhe, heq]
      have := hr e
      rw [hhe, heq] at this
      omega
    have := mem_of_mem_topCut_of_unique hr (hp j) hs (by omega) he hgp hei hgc
    rw [← this, hhe, heq]

/-- **Weights are bounded by the flow on their paths.** Let `tail head : E → V` be an arc network
with decidable equality on arcs, and `(p, w)` a flow decomposition of the flow `f : E → ℕ` into `k`
walks from `s` to `t`. If the arc `e` is an entry of `p j`, then `w j ≤ f e`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 1 (the defining identity
`f(a) = ∑ᵢ wᵢ 𝟏_{pᵢ}(a)`). -/
theorem weight_le_flow [DecidableEq E] {s t : V} {f : E → ℕ} {k : ℕ} {p : Fin k → List E}
    {w : Fin k → ℕ} (hpw : IsFlowDecomposition tail head s t f p w) {j : Fin k} {e : E}
    (he : e ∈ p j) : w j ≤ f e := by
  have hle : (w j : ℝ) ≤ (f e : ℝ) := by
    rw [hpw.2.2, edgeVolume]
    have hc : (1 : ℝ) ≤ ((p j).count e : ℝ) := by
      exact_mod_cast List.count_pos_iff.mpr he
    calc (w j : ℝ) ≤ (w j : ℝ) * ((p j).count e : ℝ) :=
          le_mul_of_one_le_right (by positivity) hc
      _ ≤ ∑ i, (w i : ℝ) * ((p i).count e : ℝ) :=
          Finset.single_le_sum (f := fun i => (w i : ℝ) * ((p i).count e : ℝ))
            (fun i _ => by positivity) (Finset.mem_univ j)
  exact_mod_cast hle

/-- **A decomposition into `k` paths leaves at most `2 ^ k` flow values.** Let `tail head : E → V`
be an arc network on a finite arc type with decidable equality, `ord : V → ℕ` a vertex numbering
with `ord (tail e) < ord (head e)` for every arc `e`, and `(p, w)` a flow decomposition of the
flow `f : E → ℕ` into `k` walks from `s` to `t`. Then `f` takes at most `2 ^ k` distinct values.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), proof of Lemma 5 (with more than `2 ^ k` flow values there is
no flow decomposition of size `k`). -/
theorem card_image_flow_le [Fintype E] [DecidableEq E] {s t : V} {f : E → ℕ} {k : ℕ}
    {p : Fin k → List E} {w : Fin k → ℕ} (hpw : IsFlowDecomposition tail head s t f p w)
    (hr : ∀ e, ord (tail e) < ord (head e)) :
    (Finset.univ.image f).card ≤ 2 ^ k := by
  classical
  have hval : ∀ e, f e = ∑ j ∈ Finset.univ.filter (fun j => e ∈ p j), w j := by
    intro e
    have h := hpw.2.2 e
    rw [edgeVolume] at h
    have hcnt : ∀ j, (p j).count e = if e ∈ p j then 1 else 0 := fun j => by
      split_ifs with hm
      · exact List.count_eq_one_of_mem (IsArcWalk.nodup_of_rank ord hr (hpw.1 j)) hm
      · exact List.count_eq_zero.mpr hm
    have : (f e : ℝ) = ((∑ j ∈ Finset.univ.filter (fun j => e ∈ p j), w j : ℕ) : ℝ) := by
      rw [h, Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcnt j]
      split_ifs <;> simp
    exact_mod_cast this
  calc (Finset.univ.image f).card
      ≤ ((Finset.univ : Finset (Finset (Fin k))).image fun S => ∑ j ∈ S, w j).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
        rw [hval e]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_image_le
    _ = 2 ^ k := by simp [Finset.card_univ, Fintype.card_finset]

open Classical in
/-- **At most `k ^ k` routings over a top-cut.** Let `tail head : E → V` be an arc network on a
finite arc type and `ord : V → ℕ` a vertex numbering. For every `i` and `k`, there are at most
`k ^ k` routings `g : Fin k → E` of `k` paths out of `{v | ord v < i}`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), proof of Lemma 4 (a routing is a surjection from `[k]` onto a
top-cut of at most `k` arcs). -/
theorem card_routings_le [Fintype E] (tail head : E → V) (ord : V → ℕ) (i k : ℕ) :
    (Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g).card ≤ k ^ k := by
  by_cases h : ∃ g₀ : Fin k → E, IsRouting tail head ord i g₀
  · obtain ⟨g₀, hg₀⟩ := h
    have hC : (topCut tail head ord i).card ≤ k := by
      calc (topCut tail head ord i).card ≤ (Finset.univ.image g₀).card := by
            apply Finset.card_le_card
            intro e he
            obtain ⟨j, rfl⟩ := hg₀.2 e he
            exact Finset.mem_image_of_mem g₀ (Finset.mem_univ j)
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := Finset.card_fin k
    calc (Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g).card
        ≤ (Fintype.piFinset fun _ : Fin k => topCut tail head ord i).card := by
          apply Finset.card_le_card
          intro g hg
          rw [Finset.mem_filter] at hg
          exact Fintype.mem_piFinset.mpr hg.2.1
      _ = (topCut tail head ord i).card ^ k := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ k ^ k := Nat.pow_le_pow_left hC k
  · push Not at h
    have : (Finset.univ.filter fun g : Fin k → E => IsRouting tail head ord i g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun g _ => h g
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

end Crossing

end Domains.Biology.ComputationalBiology.FlowDecomposition
