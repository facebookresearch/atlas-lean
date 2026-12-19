/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.EdgeCostPotential
public import MathlibExt.Combinatorics.Digraph.SuppressThrough
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Edge-sum parsimony on phylogenetic networks

Retain the parent visited first for each reticulation. These distinguished edges carry a
subtree cost; the second incoming edges carry an independent terminal state. A post-order
minimum computes a lower bound, and a pre-order traceback tells us exactly which edge charges
to replace to obtain the cost of a single extension. Costs are real, need not be symmetric,
and are always evaluated from parent to child. Infeasible leaf states are excluded from each
minimum, equivalently assigned infinite cost. No inheritance probabilities are involved.

## References

* L. Kannan and W. C. Wheeler, *Maximum Parsimony on Phylogenetic networks*, Algorithms for
  Molecular Biology 7:9 (2012), https://doi.org/10.1186/1748-7188-7-9.
-/

@[expose] public section

namespace Phylogenetics.EdgeSumParsimony

/-- A rooted finite network with root `none`, non-root vertices `some w`, one designated parent
for each `w` and a distinct second parent exactly at the vertices in `retic`. Ranks strictly
increase on all edges. For Algorithms 1–2 take the designated parent to be the first parent
visited in the chosen pre-order. The bounds work for any designation and need no outdegree or
time restriction; the binary networks of the source are included.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks” and “Traversing a
phylogenetic network”; parent-indexed representation here. -/
structure Network (V : Type*) [Fintype V] where
  /-- Tail of the designated incoming edge.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  parent : V → Option V
  /-- Non-root vertices with two incoming edges.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  retic : Finset V
  /-- Tail of the other incoming edge.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  other : retic → Option V
  /-- A second parent is different from the designated parent.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  different : ∀ r, other r ≠ parent r
  /-- A bounded topological rank; unrelated vertices can have equal ranks.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  rank : Option V → Fin (Fintype.card V + 1)
  /-- Designated edges point forward.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  parent_lt : ∀ w, rank (parent w) < rank (some w)
  /-- Other incoming edges also point forward.
Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
  other_lt : ∀ r, rank (other r) < rank (some r.val)

namespace Network

variable {V S : Type*} [Fintype V] [DecidableEq V] (N : Network V)

/-- A leaf is a vertex which is the tail of neither a designated nor a second incoming edge.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
def IsLeaf (v : Option V) : Prop := (∀ w, N.parent w ≠ v) ∧ ∀ r, N.other r ≠ v

/-- After choosing one bit per reticulation, select its designated parent for `false` and its
other parent for `true`; at each non-reticulation the unique parent is unchanged.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
def switchedParent (s : N.retic → Bool) (w : V) : Option V :=
  if h : w ∈ N.retic then if s ⟨w, h⟩ then N.other ⟨w, h⟩ else N.parent w else N.parent w

private theorem switched_lt (s : N.retic → Bool) (w : V) :
    N.rank (N.switchedParent s w) < N.rank (some w) := by
  unfold switchedParent
  split
  · split
    · exact N.other_lt _
    · exact N.parent_lt _
  · exact N.parent_lt _

/-- The switched spanning digraph has exactly the edges `switchedParent s w → some w`, for a
choice `s` of one incoming edge at each reticulation.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
def switching (s : N.retic → Bool) : Digraph (Option V) where
  Adj u v := ∃ w, v = some w ∧ N.switchedParent s w = u

private theorem reaches (s : N.retic → Bool) (v : Option V) :
    Relation.ReflTransGen (N.switching s).Adj none v := by
  cases v with
  | none => exact .refl
  | some w => exact (reaches s (N.switchedParent s w)).tail ⟨w, rfl, rfl⟩
termination_by (N.rank v).val
decreasing_by exact N.switched_lt s w

/-- Selecting one incoming edge per reticulation gives a spanning rooted tree before any
pruning or suppression, for every finite ranked network and every switching `s`.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”; derived here. -/
theorem switching_isRootedTree (s : N.retic → Bool) : (N.switching s).IsRootedTree none := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨?_, ?_, N.reaches s⟩
  · rintro _ ⟨_, h, _⟩; cases h
  · rintro (_ | w) h
    · exact (h rfl).elim
    · refine ⟨N.switchedParent s w, ⟨w, rfl, rfl⟩, ?_⟩
      rintro _ ⟨w', heq, rfl⟩
      cases heq
      rfl

/-- If every nonleaf has a non-reticulate child, selecting a parent at each reticulation
preserves exactly the original leaves, even before unary vertices are suppressed.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
theorem switching_leaf_iff (s : N.retic → Bool)
    (hchild : ∀ v, ¬ N.IsLeaf v → ∃ w, w ∉ N.retic ∧ N.parent w = v) (v : Option V) :
    (∀ u, ¬ (N.switching s).Adj v u) ↔ N.IsLeaf v := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨w, hw, hp⟩ := hchild v hn
    exact h (some w) ⟨w, rfl, by simpa [switchedParent, hw] using hp⟩
  · rintro hl _ ⟨w, rfl, hw⟩
    unfold switchedParent at hw
    split at hw
    · split at hw
      · exact hl.2 _ hw
      · exact hl.1 w hw
    · exact hl.1 w hw

/-- A switched vertex is live when some original leaf is reachable from it, including by a path
of length zero.

Sources: Leaf-set restriction in Kannan and Wheeler (2012), “Definition of
phylogenetic networks”. -/
def live (s : N.retic → Bool) (v : Option V) : Prop :=
  ∃ l, N.IsLeaf l ∧ Relation.ReflTransGen (N.switching s).Adj v l

/-- Retain a live vertex if it is the root or if it does not have exactly one live child.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”, suppression step. -/
def kept (s : N.retic → Bool) (v : Option V) : Prop :=
  N.live s v ∧ (v = none ∨ ¬ ∃! w, (N.switching s).Adj v w ∧ N.live s w)

/-- The edges of the displayed tree for a switching `s`. Keep paths to original leaves; retain
the root and the live vertices not having exactly one live child. Join two retained endpoints
when a nonempty switched path between them has only suppressed internal vertices. Thus the cost
on a contracted edge uses its two endpoints, not an arbitrarily labeled subdividing vertex.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”; pruning to the leaf
set extends their full-leaf switching convention to networks with sister reticulations. -/
noncomputable def displayedEdges (s : N.retic → Bool) : Finset (Option V × Option V) := by
  classical
  exact Finset.univ.filter fun (u, v) => N.kept s u ∧ N.kept s v ∧ ∃ t,
    (N.switching s).Adj u t ∧ Relation.ReflTransGen
      (fun a b => ¬ N.kept s a ∧ (N.switching s).Adj a b) t v

private lemma leaf_no_switched {l : Option V} (hl : N.IsLeaf l) (s : N.retic → Bool) :
    ∀ w, ¬ (N.switching s).Adj l w := by
  rintro _ ⟨w, rfl, hw⟩
  unfold switchedParent at hw
  split at hw
  · split at hw
    · exact hl.2 _ hw
    · exact hl.1 w hw
  · exact hl.1 w hw

/-- Every original leaf survives pruning and suppression, for every choice of reticulate edges.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”; derived here. -/
theorem kept_of_isLeaf (s : N.retic → Bool) {l : Option V} (hl : N.IsLeaf l) : N.kept s l := by
  refine ⟨⟨l, hl, .refl⟩, Or.inr ?_⟩
  rintro ⟨w, ⟨edge, _⟩, _⟩
  exact N.leaf_no_switched hl s w edge

/-- The root is retained for every switching: it reaches an original leaf of maximal rank.

Sources: Derived here from the ranked network and the switching construction of Kannan and
Wheeler (2012). -/
theorem kept_root (s : N.retic → Bool) : N.kept s none := by
  obtain ⟨l, hl⟩ := Finite.exists_max N.rank
  have leaf : N.IsLeaf l := by
    constructor
    · rintro w rfl
      exact (not_lt_of_ge (hl (some w))) (N.parent_lt w)
    · rintro r rfl
      exact (not_lt_of_ge (hl (some r.val))) (N.other_lt r)
  exact ⟨⟨l, leaf, N.reaches s l⟩, Or.inl rfl⟩

/-- The displayed digraph has exactly the retained vertices and the edges of `displayedEdges`.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”. -/
noncomputable def displayedTree (s : N.retic → Bool) : Digraph {v // N.kept s v} where
  Adj u v := (u.val, v.val) ∈ N.displayedEdges s

private lemma displayed_eq (s : N.retic → Bool) :
    N.displayedTree s = (N.switching s).suppressThrough (N.kept s) := by
  ext u v
  simp [displayedTree, displayedEdges, Digraph.suppressThrough, u.property, v.property]

/-- After pruning to the original leaf set and suppressing live non-root vertices with only
one live child, the displayed edges form a rooted tree on the retained vertices, with the
original root. This holds for every switching, including when there are sister reticulations.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”; the extension
using pruning when a switching creates extra leaves is derived here. -/
theorem displayedTree_isRootedTree (s : N.retic → Bool) :
    (N.displayedTree s).IsRootedTree ⟨none, N.kept_root s⟩ := by
  rw [N.displayed_eq]
  exact Digraph.IsRootedTree.suppressThrough _ _ (N.switching_isRootedTree s) (N.kept_root s)

/-- A retained vertex is a leaf of the displayed tree exactly when it was an original leaf.
Every original leaf is retained, and no new leaf survives pruning and suppression.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”; the pruning case
with sister reticulations is derived here. -/
theorem displayedTree_leaf_iff (s : N.retic → Bool) (v : {v // N.kept s v}) :
    (∀ w, ¬ (N.displayedTree s).Adj v w) ↔ N.IsLeaf v.val := by
  rw [N.displayed_eq]
  constructor
  · intro sink
    obtain ⟨l, hl, hvl⟩ := v.property.1
    let t : {v // N.kept s v} := ⟨l, N.kept_of_isLeaf s hl⟩
    have path := (N.switching s).reach_suppressThrough (N.kept s) v t hvl
    have eq := (Relation.reflTransGen_iff_eq sink).mp path
    exact (congrArg Subtype.val eq : l = v.val) ▸ hl
  · rintro hl w ⟨t, e, _⟩
    exact N.leaf_no_switched hl s t e

/-- A network with `r` reticulations has at most `2 ^ r` different displayed edge sets:
different choices of incoming edges may yield the same tree after suppression.

Sources: Kannan and Wheeler (2012), “Definition of phylogenetic networks”; the bound counts
distinct edge sets rather than counting switching witnesses with multiplicity. -/
theorem card_displayedEdges_le : (Finset.univ.image N.displayedEdges).card ≤ 2 ^ N.retic.card := by
  classical
  simpa using (Finset.card_image_le (s := Finset.univ) (f := N.displayedEdges))

variable (χ : {v // N.IsLeaf v} → S)

/-- Admissible states at `v`: at a leaf the state must be the observed character `χ`, and at
other vertices it is unrestricted. A dependent function choosing such a state at each vertex
is exactly an extension of `χ`.

Sources: Kannan and Wheeler (2012), “Maximum Parsimony”, Algorithm 1, step 2. -/
abbrev State (v : Option V) := {i : S // ∀ h : N.IsLeaf v, i = χ ⟨v, h⟩}

/-- With a nonempty alphabet there is an admissible state at every vertex for every character.

Sources: Derived here from the character and extension definitions of Kannan and Wheeler (2012). -/
instance [Nonempty S] (v : Option V) : Nonempty (N.State χ v) := by
  classical
  by_cases h : N.IsLeaf v
  · exact ⟨χ ⟨v, h⟩, fun _ => rfl⟩
  · exact ⟨Classical.choice ‹Nonempty S›, fun h' => (h h').elim⟩

/-- For an extension `x` of `χ`, the softwired criterion `P₁(x)` minimizes the total
parent-to-child cost `C` on the *suppressed* displayed tree over all binary switchings.

Sources: Kannan and Wheeler (2012), “Maximum Parsimony”, criterion P₁. -/
noncomputable def softwiredCost (C : S → S → ℝ) (x : ∀ v, N.State χ v) : ℝ :=
  ⨅ s, ∑ e ∈ N.displayedEdges s, C (x e.1).val (x e.2).val

local notation "argminₛ " f:arg => Classical.choose (Finite.exists_min f)

/-- On a finite nonempty alphabet, the softwired score is the minimum of `P₁(x)` over
extensions `x` of the leaf character, with real edge costs `C`.

Sources: Kannan and Wheeler (2012), “Maximum Parsimony”, optimization of P₁. -/
noncomputable def softwiredScore [Finite S] [Nonempty S] (C : S → S → ℝ) : ℝ :=
  N.softwiredCost χ C (argminₛ (N.softwiredCost χ C))

/-- The relaxed edge sum for an extension `x` and a second state `d r` at every reticulation
`r`: charge `C` from the actual parent state to `x` on each designated incoming edge and to
`d r` on each other edge. Identifying the two states recovers the full network edge sum.

Sources: Kannan and Wheeler (2012), Lemma 1, equations (3)–(4). -/
noncomputable def splitCost (C : S → S → ℝ) (x : ∀ v, N.State χ v) (d : N.retic → S) : ℝ :=
  (∑ w, C (x (N.parent w)).val (x (some w)).val) + ∑ r, C (x (N.other r)).val (d r)

/-- For an extension `x` the hardwired criterion `P₂(x)` charges the cost matrix `C` once
on every network edge, including both edges into each reticulation, using the same child state.

Sources: Kannan and Wheeler (2012), “Maximum Parsimony”, criterion P₂. -/
noncomputable def hardwiredCost (C : S → S → ℝ) (x : ∀ v, N.State χ v) : ℝ :=
  N.splitCost χ C x fun r => (x (some r.val)).val

/-- On a finite nonempty alphabet, the hardwired score is the minimum of the all-edge sum
`P₂(x)` over extensions `x` of the leaf character, with real costs `C`.

Sources: Kannan and Wheeler (2012), “Maximum Parsimony”, optimization of P₂. -/
noncomputable def hardwiredScore [Finite S] [Nonempty S] (C : S → S → ℝ) : ℝ :=
  N.hardwiredCost χ C (argminₛ (N.hardwiredCost χ C))

private lemma min_eq_pick {I : Type*} [Finite I] [Nonempty I] (f : I → ℝ) :
    (⨅ j, f j) = f (argminₛ f) :=
  le_antisymm (Finite.ciInf_le f _) (le_ciInf (Finite.exists_min f).choose_spec)

variable [Finite S] [Nonempty S] (C : S → S → ℝ)

/-- For finite nonempty alphabets the softwired and hardwired scores are both attained by
extensions of the leaf character; the minimizing extensions may differ. For the softwired
minimizer, a switching attains its displayed-tree edge sum as well.

Sources: Kannan and Wheeler (2012), “Maximum Parsimony”; attainment by finiteness. -/
theorem parsimony_minima_attained :
    (∃ x s, N.softwiredScore χ C = N.softwiredCost χ C x ∧
      N.softwiredCost χ C x = ∑ e ∈ N.displayedEdges s, C (x e.1).val (x e.2).val) ∧
      ∃ y, N.hardwiredScore χ C = N.hardwiredCost χ C y := by
  let x := argminₛ (N.softwiredCost χ C)
  exact ⟨⟨x, _, rfl, min_eq_pick _⟩, ⟨_, rfl⟩⟩

/-- Post-order Sankoff table at an admissible state `i` of `v`. For a designated child minimize
`C i j + S_child(j)` over its admissible states; for every other outgoing edge minimize `C i j`
over the entire alphabet. Sum these minima (zero at a leaf). Leaf states other than the observed
one are excluded, equivalently given infinite cost. The alphabet is finite and nonempty.

Sources: Kannan and Wheeler (2012), Algorithm 1, equations (1) and (2). -/
noncomputable def sankoff (v : Option V) (i : N.State χ v) : ℝ :=
  (∑ w : {w // N.parent w = v}, ⨅ j : N.State χ (some w.val),
    C i.val j.val + sankoff (some w.val) j) +
    ∑ _ : {r : N.retic // N.other r = v}, ⨅ j : S, C i.val j
termination_by (N.rank v).rev.val
decreasing_by
  apply Fin.rev_lt_rev.mpr
  exact (congrArg N.rank w.property).symm.trans_lt (N.parent_lt w.val)

/-- The lower bound `S` is the minimum of the root Sankoff table over its admissible states
for a finite nonempty alphabet, leaf character `χ`, and real cost matrix `C`.

Sources: Kannan and Wheeler (2012), Algorithm 2, step 2, and Lemma 1. -/
noncomputable def lowerBound : ℝ := ⨅ i, N.sankoff χ C none i

/-- Traceback for a finite nonempty alphabet: choose a minimizing root state; along every
designated edge from a parent in state `i`, choose a minimizer of `C i j + S_child(j)`. Ties
may be broken arbitrarily. The state at a reticulation comes from its designated parent; it
is not optimized again against the other parent. In the source this is the pre-order's first
parent. The result agrees with `χ` at leaves by construction.

Sources: Kannan and Wheeler (2012), equation (2) and Algorithm 2, steps 2–4. -/
noncomputable def traceback : (v : Option V) → N.State χ v
  | none => argminₛ (N.sankoff χ C none)
  | some w => argminₛ (fun j => C (traceback (N.parent w)).val j.val + N.sankoff χ C (some w) j)
termination_by v => (N.rank v).val
decreasing_by exact N.parent_lt w

/-- For each reticulation choose the minimizing second copy `j'` for the row of `C` indexed by
its non-designated parent's traceback state. The alphabet is finite and nonempty.

Sources: Kannan and Wheeler (2012), equation (2) and Algorithm 2. -/
noncomputable def secondState (r : N.retic) : S := argminₛ (C (N.traceback χ C (N.other r)).val)

private noncomputable def potential (x : ∀ v, N.State χ v) (v : Option V) : ℝ :=
  N.sankoff χ C v (x v)

private noncomputable def outgoing (x : ∀ v, N.State χ v) (d : N.retic → S) (v : Option V) : ℝ :=
  (∑ w : {w // N.parent w = v}, (C (x (N.parent w.val)).val (x (some w.val)).val +
    N.potential χ C x (some w.val))) + ∑ r : {r : N.retic // N.other r = v},
      C (x (N.other r.val)).val (d r.val)

omit [Finite S] [Nonempty S] in
private lemma gap (x : ∀ v, N.State χ v) (d : N.retic → S) :
    (∑ v, (N.outgoing χ C x d v - N.potential χ C x v)) =
      N.splitCost χ C x d - N.potential χ C x none :=
  Digraph.sum_outgoing_sub_potential N.parent N.other
    (fun w => C (x (N.parent w)).val (x (some w)).val) (fun r => C (x (N.other r)).val (d r)) _

omit [Nonempty S] in
private lemma local_le (x : ∀ v, N.State χ v) (d : N.retic → S) (v : Option V) :
    N.potential χ C x v ≤ N.outgoing χ C x d v := by
  unfold potential outgoing
  rw [sankoff]
  apply add_le_add <;> apply Finset.sum_le_sum
  · rintro ⟨w, hw⟩ _
    subst v
    exact Finite.ciInf_le _ (x (some w))
  · rintro ⟨r, hr⟩ _
    subst v
    exact Finite.ciInf_le _ (d r)

omit [Nonempty S] in
/-- For every extension `x` and independent second states `d` at the reticulations, the
minimum root table is at most their split cost, for any real cost matrix on a finite nonempty
alphabet. In particular the same holds for a single state at each reticulation.

Sources: Kannan and Wheeler (2012), Lemma 1, equations (3)–(4). -/
theorem lowerBound_le_splitCost (x : ∀ v, N.State χ v) (d : N.retic → S) :
    N.lowerBound χ C ≤ N.splitCost χ C x d := by
  apply (Finite.ciInf_le (N.sankoff χ C none) (x none)).trans
  apply sub_nonneg.mp
  change 0 ≤ N.splitCost χ C x d - N.potential χ C x none
  rw [← N.gap χ C x d]
  exact Finset.sum_nonneg fun v _ => sub_nonneg.mpr (N.local_le χ C x d v)

private lemma local_trace (v : Option V) :
    N.potential χ C (N.traceback χ C) v =
      N.outgoing χ C (N.traceback χ C) (N.secondState χ C) v := by
  unfold potential outgoing
  rw [sankoff]
  congr 1
  · apply Finset.sum_congr rfl
    rintro ⟨w, hw⟩ _
    subst v
    let f (j : N.State χ (some w)) :=
      C (N.traceback χ C (N.parent w)).val j.val + N.sankoff χ C (some w) j
    change (⨅ j, f j) = f (N.traceback χ C (some w))
    rw [min_eq_pick, traceback]
  · apply Finset.sum_congr rfl
    rintro ⟨r, hr⟩ _
    subst v
    exact min_eq_pick _

/-- The split assignment produced by both sets of back-pointers attains the minimum root
table for a finite nonempty alphabet, any character and any real matrix. The two states of
a reticulation are not required to agree.

Sources: Kannan and Wheeler (2012), equation (3), Lemma 1. -/
theorem lowerBound_eq_traceback_splitCost : N.lowerBound χ C =
    N.splitCost χ C (N.traceback χ C) (N.secondState χ C) := by
  have h := N.gap χ C (N.traceback χ C) (N.secondState χ C)
  simp only [← N.local_trace χ C, sub_self, Finset.sum_const_zero] at h
  have hr : N.lowerBound χ C = N.potential χ C (N.traceback χ C) none := by
    unfold lowerBound potential
    rw [traceback]
    exact min_eq_pick _
  rw [hr]
  linarith

/-- The minimum root Sankoff value is a lower bound on the optimal hardwired score, which in
turn is at most the hardwired cost of *any* extension `x` of the character on a finite nonempty
alphabet, for every real cost matrix `C`.

Sources: Kannan and Wheeler (2012), Lemma 1 and Algorithm 2. -/
theorem sankoff_bounds (x : ∀ v, N.State χ v) :
    N.lowerBound χ C ≤ N.hardwiredScore χ C ∧ N.hardwiredScore χ C ≤ N.hardwiredCost χ C x := by
  rw [hardwiredScore, ← min_eq_pick (N.hardwiredCost χ C)]
  exact ⟨le_ciInf fun y => N.lowerBound_le_splitCost χ C y _, Finite.ciInf_le _ x⟩

/-- For a finite nonempty alphabet, the exact hardwired cost of the designated-parent
traceback equals `S` plus the sum of `C i' j - C i' j'` over reticulations, where `i'` is the
other parent's traceback state, `j` the retained state and `j'` its second back-pointer. Hence
Algorithm 2's successive replacements give the cost of an actual extension, not just an estimate.

Sources: Kannan and Wheeler (2012), Algorithm 2, step 5, and equation (3). -/
theorem traceback_cost_eq_corrected : N.hardwiredCost χ C (N.traceback χ C) = N.lowerBound χ C +
    ∑ r : N.retic, (C (N.traceback χ C (N.other r)).val (N.traceback χ C (some r.val)).val -
      C (N.traceback χ C (N.other r)).val (N.secondState χ C r)) := by
  rw [N.lowerBound_eq_traceback_splitCost, hardwiredCost, splitCost, splitCost,
    Finset.sum_sub_distrib]
  abel

/-- If the retained and second back-pointer states agree at every reticulation, the lower bound
is the hardwired optimum and the traceback realizes it, for a finite nonempty alphabet and real
cost matrix `C`.

Sources: Kannan and Wheeler (2012), Lemma 1 and Algorithm 2. -/
theorem optimal_of_no_conflict
    (h : ∀ r : N.retic, (N.traceback χ C (some r.val)).val = N.secondState χ C r) :
    N.lowerBound χ C = N.hardwiredScore χ C ∧
      N.hardwiredCost χ C (N.traceback χ C) = N.hardwiredScore χ C := by
  have hc := N.traceback_cost_eq_corrected χ C
  simp only [h, sub_self, Finset.sum_const_zero, add_zero] at hc
  obtain ⟨hl, hu⟩ := N.sankoff_bounds χ C (N.traceback χ C)
  rw [hc] at hu ⊢
  exact ⟨le_antisymm hl hu, le_antisymm hl hu⟩

/-- Every conflict-free minimizer of the split problem, not only the one selected by a
particular tie-breaking rule, attains the hardwired optimum. Here `x` is an extension of the
character, `d` are second states agreeing with `x` at every reticulation, and their split
cost is the minimum root table, for a finite nonempty alphabet and real costs.

Sources: Kannan and Wheeler (2012), Lemma 1, equations (3)–(4). -/
theorem optimal_of_split_minimizer (x : ∀ v, N.State χ v) (d : N.retic → S)
    (hmin : N.splitCost χ C x d = N.lowerBound χ C)
    (agree : ∀ r : N.retic, d r = (x (some r.val)).val) :
    N.hardwiredCost χ C x = N.hardwiredScore χ C := by
  obtain rfl : d = fun r : N.retic => (x (some r.val)).val := funext agree
  change N.hardwiredCost χ C x = _ at hmin
  obtain ⟨hl, hu⟩ := N.sankoff_bounds χ C x
  exact le_antisymm (hmin.le.trans hl) hu

/-- For one choice of incoming edges `s`, sum the costs from each selected parent to its
child in extension `x`. This is the spanning tree before unary vertices are suppressed;
it is not `P₁(x)` on the contracted edges.

Sources: Kannan and Wheeler (2012), “Minimizing the number of mutations on a phylogenetic
network”. -/
noncomputable def switchingCost (s : N.retic → Bool) (x : ∀ v, N.State χ v) : ℝ :=
  ∑ w, C (x (N.switchedParent s w)).val (x (some w)).val

omit [Finite S] [Nonempty S] in
/-- For a choice `s` of one incoming edge at each reticulation and an extension `x`, the
network cost is its switching-tree cost plus the cost of the omitted edge at each reticulation.
This identity uses the original, unsuppressed network edges, with no triangle inequality on `C`.

Sources: Kannan and Wheeler (2012), paragraph after Algorithm 3; real-cost identity derived here. -/
theorem hardwiredCost_eq_switching_add (s : N.retic → Bool) (x : ∀ v, N.State χ v) :
    N.hardwiredCost χ C x = N.switchingCost χ C s x +
      ∑ r : N.retic, C (x (if s r then N.parent r else N.other r)).val (x (some r.val)).val := by
  let a (w : V) := C (x (N.parent w)).val (x (some w)).val
  let b (r : N.retic) := C (x (N.other r)).val (x (some r.val)).val
  change (∑ w, a w) + (∑ r, b r) = _
  rw [← Digraph.sum_selected_add_unselected N.retic s a b, switchingCost]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    let label (v : Option V) : S := (x v).val
    change _ = C (label (N.switchedParent s w)) (label (some w))
    by_cases hw : w ∈ N.retic
    · cases hs : s ⟨w, hw⟩ <;> simp [hw, hs, switchedParent, a, b] <;> rfl
    · simp [hw, switchedParent, a]
      rfl
  · apply Finset.sum_congr rfl
    intro r _
    cases hs : s r <;> rfl

/-- Under unit costs (zero for equal states and one otherwise), the minimum number of changes
on any chosen spanning switching is a lower bound for the hardwired optimum. A minimizing tree
extension exists, and adding its changes on the omitted edges gives an upper bound. In the
no-sister case the switching already has the full leaf set: the tree minimum is the Fitch
objective, with unary vertices retained. This proves the tree-based variant, not an identity
between a Fitch set and the network's set of optimal states. The alphabet is finite nonempty.

Sources: Kannan and Wheeler (2012), “Minimizing the number of mutations on a phylogenetic
network”, paragraph after Algorithm 3. -/
theorem unit_switching_bounds [DecidableEq S] (s : N.retic → Bool) :
    let c := fun a b : S => if a = b then (0 : ℝ) else 1
    let m := ⨅ y, N.switchingCost χ c s y
    ∃ x, N.switchingCost χ c s x = m ∧ m ≤ N.hardwiredScore χ c ∧
      N.hardwiredScore χ c ≤ m +
        ∑ r : N.retic, c (x (if s r then N.parent r else N.other r)).val (x (some r.val)).val := by
  intro c m
  rw [hardwiredScore, ← min_eq_pick (N.hardwiredCost χ c)]
  obtain ⟨x, hx⟩ := Finite.exists_min (N.switchingCost χ c s)
  have hm : m = N.switchingCost χ c s x := le_antisymm (Finite.ciInf_le _ x) (le_ciInf hx)
  refine ⟨x, hm.symm, le_ciInf (fun y => (Finite.ciInf_le _ y).trans ?_), ?_⟩
  · rw [N.hardwiredCost_eq_switching_add χ c s]
    apply le_add_of_nonneg_right
    have hn (i j : S) : 0 ≤ c i j := by
      change 0 ≤ if i = j then (0 : ℝ) else 1
      split <;> norm_num
    exact Finset.sum_nonneg fun _ _ => hn _ _
  · rw [hm, ← N.hardwiredCost_eq_switching_add]
    exact Finite.ciInf_le _ x

end Network
end Phylogenetics.EdgeSumParsimony
