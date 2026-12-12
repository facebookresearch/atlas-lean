/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

/-!
# Dollo parsimony and the subtree spanning the positive leaves

We use a drawing `PlaneTree α` of a rooted binary phylogenetic tree. On a tree on a taxon set
`X`, its leaves are labeled bijectively by `X`; the arguments work on any drawing, even with
repeated labels. A character `f : α → Bool` fixes the states at the leaves. The extra ancestor
above the root is in state zero; its edge is included when counting Dollo transitions.

The bottom-up pass records whether each subtree has a positive leaf. The top-down pass marks a
vertex precisely when positive leaves occur in two incident directions (at a leaf, precisely
when that leaf is positive). Thus it constructs the minimal connecting subtree in two traversals.
The minimality proof uses an edge balance: losses plus positive leaves equal gains plus positive
internal vertices plus the incoming state. Containment of the connecting subtree then forces
uniqueness, not just equality of the optimal scores.

## References

* R. Bouckaert, M. Fischer and K. Wicke, *Combinatorial perspectives on Dollo-k characters in
  phylogenetics*, [arXiv:2011.13479v2](https://arxiv.org/abs/2011.13479v2), §§2–3 and §4.1.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.Dollo

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

variable {α : Type*}

/-- For a drawing `t` of a rooted binary tree, an extension of the fixed leaf states assigns one
Boolean to each internal vertex: no choice at a leaf, and a root state and two child extensions at
a fork. The state at the extra ancestor is fixed separately.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definitions 1, 4 and 5. -/
def Extension : PlaneTree α → Type
  | .leaf _ => Unit
  | .node l r => Bool × Extension l × Extension r

/-- For a binary character `f`, an extension on a rooted binary tree `t`, and an incoming state
`p`, count edges changing **to** `s`, including the edge into the root of `t`.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definitions 5–7. -/
def transitions (f : α → Bool) (s : Bool) : (t : PlaneTree α) → Bool → Extension t → ℕ
  | .leaf a, p, _ => if p != f a && f a == s then 1 else 0
  | .node l r, p, (q, x, y) => (if p != q && q == s then 1 else 0) +
      transitions f s l q x + transitions f s r q y

/-- For a rooted binary tree and binary character `f`, the number of leaf occurrences in state
one is the sum of their Boolean indicators.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Theorem 2. -/
def positiveLeaves (f : α → Bool) : PlaneTree α → ℕ
  | .leaf a => (f a).toNat
  | .node l r => positiveLeaves f l + positiveLeaves f r

/-- Given the mark on a parent `p` and the positive-leaf indicators `a,b` of the children, a
fork belongs to the connecting paths if both children are positive or the marked parent connects
to a positive child.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 10 and Theorem 1. -/
def joinState (p a b : Bool) : Bool := (a && b) || (p && (a || b))

/-- For a binary character on a rooted binary tree, synthesize whether any leaf is positive and
a function producing the connecting-path labels given the incoming mark. Each child summary is
computed once and its labeling function is applied once during reconstruction.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Algorithm 1; recursion derived here. -/
def scan (f : α → Bool) : (t : PlaneTree α) → Bool × (Bool → Extension t)
  | .leaf a => (f a, fun _ => ())
  | .node l r =>
    let a := scan f l
    let b := scan f r
    (a.1 || b.1, fun p =>
      let q := joinState p a.1 b.1
      (q, a.2 q, b.2 q))

private abbrev hasOne (f : α → Bool) (t : PlaneTree α) := (scan f t).1
private abbrev paint (f : α → Bool) (t : PlaneTree α) (p : Bool) := (scan f t).2 p

/-- For a rooted binary tree and binary character `f`, mark the induced subtree spanning the
state-one leaves (empty if there are none). A fork is marked if both children contain a positive
leaf, or if the parent is marked and at least one child contains a positive leaf. A leaf keeps
its observed state. The parent of the root is unmarked.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 10 and Theorem 1. -/
def oneTree (f : α → Bool) (t : PlaneTree α) : Extension t := (scan f t).2 false

/-- A run of the two-pass 1-tree algorithm on a rooted binary tree for binary character `f`.
Its indices are the inherited parent mark, the synthesized positive-leaf flag, the output
extension, and the number of vertex visits. Charge one visit in each pass per vertex: a leaf
returns its observed flag, and a fork combines the two child summaries and passes their joined
mark to both children. Reading a leaf state and Boolean operations have unit cost.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Algorithm 1 and Corollary 1;
visit accounting derived here. -/
inductive ScanRun (f : α → Bool) : (t : PlaneTree α) → Bool → Bool → Extension t → ℕ → Prop
  /-- A leaf is visited once in each pass and keeps its observed state.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Algorithm 1. -/
  | leaf (a : α) (p : Bool) : ScanRun f (.leaf a) p (f a) () 2
  /-- A fork adds two visits to its child runs; both inherit its mark, computed from their
  positive-leaf indicators and its own parent mark.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Algorithm 1. -/
  | node {l r : PlaneTree α} {p a b : Bool} {x : Extension l} {y : Extension r} {i j : ℕ}
      (left : ScanRun f l (joinState p a b) a x i) (right : ScanRun f r (joinState p a b) b y j) :
      ScanRun f (.node l r) p (a || b) (joinState p a b, x, y) (i + j + 2)

/-- For any rooted binary tree with `n` leaves, binary character and incoming parent mark, the
executable scan produces its positive-leaf flag and its connecting-path extension in exactly
`4n − 2` vertex visits (two visits per vertex). Taking the incoming mark false computes the
1-tree labeling in linear time, with constant-time character lookup and Boolean operations.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Corollary 1; visit count derived here. -/
theorem scan_linear (f : α → Bool) (t : PlaneTree α) (p : Bool) :
    ScanRun f t p (scan f t).1 ((scan f t).2 p) (4 * t.leaves.card - 2) := by
  induction t generalizing p with
  | leaf a => simpa [scan, PlaneTree.leaves] using ScanRun.leaf (f := f) a p
  | node l r hl hr =>
    have pl := Multiset.card_pos.mpr l.leaves_ne_zero
    have pr := Multiset.card_pos.mpr r.leaves_ne_zero
    have eqn : 4 * (PlaneTree.node l r).leaves.card - 2 =
        (4 * l.leaves.card - 2) + (4 * r.leaves.card - 2) + 2 := by
      simp only [PlaneTree.leaves, Multiset.card_add]; omega
    rw [eqn]; exact .node (hl _) (hr _)

private theorem hasOne_pos (f : α → Bool) (t : PlaneTree α) :
    hasOne f t = true ↔ 0 < positiveLeaves f t := by
  induction t with
  | leaf a => cases h : f a <;> simp [hasOne, scan, positiveLeaves, h]
  | node l r hl hr =>
    change (hasOne f l || hasOne f r) = true ↔ 0 < positiveLeaves f l + positiveLeaves f r
    simp only [Bool.or_eq_true, hl, hr]; omega

private theorem paint_gains (f : α → Bool) (t : PlaneTree α) (p : Bool) :
    transitions f true t p (paint f t p) = ((!p) && hasOne f t).toNat := by
  induction t generalizing p with
  | leaf a => cases p <;> cases h : f a <;> simp [transitions, hasOne, scan, h]
  | node l r hl hr =>
    let a := hasOne f l
    let b := hasOne f r
    let q := joinState p a b
    change (if p != q && q == true then 1 else 0) + _ + _ = ((!p) && (a || b)).toNat
    rw [hl, hr]
    change (if p != q && q == true then 1 else 0) + ((!q) && a).toNat +
      ((!q) && b).toNat = ((!p) && (a || b)).toNat
    dsimp only [q]
    rcases Bool.dichotomy a with ha | ha <;> rcases Bool.dichotomy b with hb | hb <;>
      cases p <;> simp [ha, hb, joinState]

private theorem needs_gain (f : α → Bool) (t : PlaneTree α) (p : Bool) (x : Extension t) :
    (hasOne f t).toNat ≤ p.toNat + transitions f true t p x := by
  induction t generalizing p with
  | leaf a => cases p <;> cases h : f a <;> simp [hasOne, scan, transitions, h]
  | node l r hl hr =>
    obtain ⟨q, x, y⟩ := x
    specialize hl q x; specialize hr q y
    change (hasOne f l || hasOne f r).toNat ≤ p.toNat +
      ((if p != q && q == true then 1 else 0) + _ + _)
    cases p <;> cases q <;> rcases Bool.dichotomy (hasOne f l) with ha | ha <;>
        rcases Bool.dichotomy (hasOne f r) with hb | hb <;>
      simp_all <;> omega

/-- For two extensions of the same binary character on the same rooted binary tree, `Included`
means every internal vertex marked one by the first is marked one by the second. Leaves agree
by construction, so this is inclusion of their induced state-one vertex sets.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 10. -/
def Included : (t : PlaneTree α) → Extension t → Extension t → Prop
  | .leaf _, _, _ => True
  | .node l r, (p, a, b), (q, x, y) => p.toNat ≤ q.toNat ∧ Included l a x ∧ Included r b y

private theorem paint_included (f : α → Bool) (t : PlaneTree α) (b p : Bool) (x : Extension t)
    (hp : b.toNat ≤ p.toNat) (h : transitions f true t p x + p.toNat ≤ 1) :
    Included t (paint f t b) x := by
  induction t generalizing b p with
  | leaf => trivial
  | node l r hl hr =>
    obtain ⟨q, x, y⟩ := x
    let c := joinState b (hasOne f l) (hasOne f r)
    change (if p != q && q == true then 1 else 0) + transitions f true l q x +
      transitions f true r q y + p.toNat ≤ 1 at h
    have needL := needs_gain f l q x
    have needR := needs_gain f r q y
    have hc : c.toNat ≤ q.toNat := by
      dsimp only [c, joinState]
      cases b <;> cases p <;> cases q <;> rcases Bool.dichotomy (hasOne f l) with ha | ha <;>
        rcases Bool.dichotomy (hasOne f r) with hb | hb <;>
        simp_all; omega
    refine ⟨hc, hl c q x hc ?_, hr c q y hc ?_⟩ <;>
      cases p <;> cases q <;> simp at * <;> omega

/-- For any binary character on a rooted binary tree, the 1-tree is an extension with at most
one gain from an ancestral state zero, and is contained in every such extension.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 10 and Lemma 4 for optimal
labelings. Containment for every extension with at most one gain is derived here. -/
theorem oneTree_least (f : α → Bool) (t : PlaneTree α) :
    transitions f true t false (oneTree f t) ≤ 1 ∧
      ∀ x : Extension t, transitions f true t false x ≤ 1 → Included t (oneTree f t) x := by
  constructor
  · rw [oneTree, paint_gains]; cases hasOne f t <;> decide
  · intro x hx
    exact paint_included f t false false x (by decide) (by simpa using hx)

private def internalOnes : (t : PlaneTree α) → Extension t → ℕ
  | .leaf _, _ => 0
  | .node l r, (q, x, y) => q.toNat + internalOnes l x + internalOnes r y

private theorem balance (f : α → Bool) (t : PlaneTree α) (p : Bool) (x : Extension t) :
    transitions f false t p x + positiveLeaves f t =
      transitions f true t p x + internalOnes t x + p.toNat := by
  induction t generalizing p with
  | leaf a => cases p <;> cases h : f a <;> simp [transitions, positiveLeaves, internalOnes, h]
  | node l r hl hr =>
    obtain ⟨q, x, y⟩ := x
    specialize hl q x; specialize hr q y
    cases p <;> cases q <;> simp [transitions, positiveLeaves, internalOnes] <;> simp at * <;> omega

private theorem count_included (t : PlaneTree α) (a b : Extension t) (h : Included t a b) :
    internalOnes t a ≤ internalOnes t b ∧ (internalOnes t a = internalOnes t b → a = b) := by
  induction t with
  | leaf => exact ⟨le_rfl, fun _ => @Subsingleton.elim Unit inferInstance a b⟩
  | node l r hl hr =>
    obtain ⟨p, al, ar⟩ := a; obtain ⟨q, bl, br⟩ := b
    obtain ⟨hp, h₁, h₂⟩ := h
    obtain ⟨hl, el⟩ := hl al bl h₁; obtain ⟨hr, er⟩ := hr ar br h₂
    simp only [internalOnes]
    refine ⟨by omega, fun he => ?_⟩
    have eqn : p.toNat = q.toNat := by omega
    have ep := (by decide : ∀ i j : Bool, i.toNat = j.toNat → i = j) p q eqn
    have eqL := el (by omega); have eqR := er (by omega)
    rw [ep, eqL, eqR]

/-- The Dollo score of a binary character `f` on a rooted binary tree `t` is the minimum number
of losses over leaf-compatible extensions with at most one gain, including the root edge from
state zero. The minimum exists because the 1-tree is feasible.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definitions 6 and 7. -/
noncomputable def score (f : α → Bool) (t : PlaneTree α) : ℕ := by
  classical
  exact Nat.find (p := fun k => ∃ x : Extension t,
    transitions f true t false x ≤ 1 ∧ transitions f false t false x = k)
    ⟨_, oneTree f t, (oneTree_least f t).1, rfl⟩

private theorem score_spec (f : α → Bool) (t : PlaneTree α) : ∃ x : Extension t,
    transitions f true t false x ≤ 1 ∧ transitions f false t false x = score f t := by
  classical
  unfold score
  exact Nat.find_spec (p := fun k => ∃ x : Extension t,
    transitions f true t false x ≤ 1 ∧ transitions f false t false x = k) _

private theorem score_le (f : α → Bool) (t : PlaneTree α) (x : Extension t)
    (h : transitions f true t false x ≤ 1) : score f t ≤ transitions f false t false x := by
  classical
  unfold score
  exact Nat.find_min' _ ⟨x, h, rfl⟩

private theorem optimal (f : α → Bool) (t : PlaneTree α) (x : Extension t)
    (h : transitions f true t false x ≤ 1) :
    transitions f false t false (oneTree f t) ≤ transitions f false t false x ∧
      (transitions f false t false (oneTree f t) = transitions f false t false x →
        oneTree f t = x) := by
  obtain ⟨hi, he⟩ := count_included _ _ _ ((oneTree_least f t).2 x h)
  have hl := balance f t false (oneTree f t)
  have hr := balance f t false x
  have hn := needs_gain f t false x
  have hg : transitions f true t false (oneTree f t) = (hasOne f t).toNat := by
    simp [oneTree, paint_gains]
  simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_add] at hl hr hn
  exact ⟨by omega, fun e => he (by omega)⟩

/-- For any binary character on a rooted binary tree with ancestor in state zero, its Dollo
score is exactly the number of losses of the extension marking the 1-tree.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Theorem 1 and Corollary 2. -/
theorem score_eq_oneTree_losses (f : α → Bool) (t : PlaneTree α) :
    score f t = transitions f false t false (oneTree f t) := by
  obtain ⟨x, hx, he⟩ := score_spec f t
  exact le_antisymm (score_le f t _ (oneTree_least f t).1) (he ▸ (optimal f t x hx).1)

/-- For any binary character on a rooted binary tree, an extension has at most one gain and
attains the minimum number of losses from ancestral state zero if and only if it marks exactly
the 1-tree. In particular the minimum-loss labeling is unique.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Theorem 1. -/
theorem isOptimal_iff_eq_oneTree (f : α → Bool) (t : PlaneTree α) (x : Extension t) :
    (transitions f true t false x ≤ 1 ∧ transitions f false t false x = score f t) ↔
      x = oneTree f t := by
  rw [score_eq_oneTree_losses]
  exact ⟨fun ⟨h, e⟩ => ((optimal f t x h).2 e.symm).symm,
    fun e => by subst x; exact ⟨(oneTree_least f t).1, rfl⟩⟩

/-- For a binary character on a rooted binary tree and an extension to its internal vertices,
read the state at the root: the observed character at a leaf or the assigned state at a fork.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 5. -/
def rootState (f : α → Bool) : (t : PlaneTree α) → Extension t → Bool
  | .leaf a, _ => f a
  | .node _ _, (q, _, _) => q

/-- For a binary character `f`, extension of a rooted binary tree and parent state `p`, count
marked vertices having exactly two marked neighbors. Only neighbors inside the induced marked
subtree count; the external ancestor is unmarked for the 1-tree.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Theorem 2. -/
def degreeTwo (f : α → Bool) : (t : PlaneTree α) → Bool → Extension t → ℕ
  | .leaf _, _, _ => 0
  | .node l r, p, (q, x, y) =>
    (if q && decide (p.toNat + (rootState f l x).toNat + (rootState f r y).toNat = 2)
      then 1 else 0) + degreeTwo f l q x + degreeTwo f r q y

private theorem root_paint_true (f : α → Bool) (t : PlaneTree α) :
    rootState f t (paint f t true) = hasOne f t := by
  cases t with
  | leaf => rfl
  | node l r =>
    change joinState true (hasOne f l) (hasOne f r) = (hasOne f l || hasOne f r)
    rcases Bool.dichotomy (hasOne f l) with hl | hl <;>
      rcases Bool.dichotomy (hasOne f r) with hr | hr <;> simp [hl, hr, joinState]

private theorem degree_balance (f : α → Bool) (t : PlaneTree α) (p : Bool) :
    degreeTwo f t p (paint f t p) + (p && !hasOne f t).toNat =
      transitions f false t p (paint f t p) +
        (if p = false ∧ 2 ≤ positiveLeaves f t then 1 else 0) := by
  induction t generalizing p with
  | leaf a =>
    cases p <;> cases h : f a <;> simp [degreeTwo, transitions, hasOne, scan, positiveLeaves, h]
  | node l r hl hr =>
    let a := hasOne f l; let b := hasOne f r; let q := joinState p a b
    specialize hl q; specialize hr q
    have ha : a = true ↔ 0 < positiveLeaves f l := hasOne_pos f l
    have hb : b = true ↔ 0 < positiveLeaves f r := hasOne_pos f r
    change (if q && decide (p.toNat + (rootState f l (paint f l q)).toNat +
      (rootState f r (paint f r q)).toNat = 2) then 1 else 0) + _ + _ +
      (p && !(a || b)).toNat = (if p != q && q == false then 1 else 0) + _ + _ +
      (if p = false ∧ 2 ≤ positiveLeaves f l + positiveLeaves f r then 1 else 0)
    dsimp only [q, a, b] at *
    cases p <;> rcases Bool.dichotomy (hasOne f l) with al | al <;>
      rcases Bool.dichotomy (hasOne f r) with ar | ar <;>
      by_cases hL : 2 ≤ positiveLeaves f l <;> by_cases hR : 2 ≤ positiveLeaves f r <;>
      by_cases hT : 2 ≤ positiveLeaves f l + positiveLeaves f r <;>
      simp_all [joinState, root_paint_true, paint] <;> omega

private theorem small_cost (f : α → Bool) (t : PlaneTree α) (h : positiveLeaves f t ≤ 1) :
    transitions f false t false (paint f t false) = 0 := by
  induction t with
  | leaf a => cases ha : f a <;> simp [transitions, ha]
  | node l r hl hr =>
    change positiveLeaves f l + positiveLeaves f r ≤ 1 at h
    specialize hl (by omega); specialize hr (by omega)
    have zl := hasOne_pos f l; have zr := hasOne_pos f r
    have hj : joinState false (hasOne f l) (hasOne f r) = false := by
      rcases Bool.dichotomy (hasOne f l) with al | al <;>
      rcases Bool.dichotomy (hasOne f r) with ar | ar <;> simp_all [joinState]; omega
    change (if false != joinState false (hasOne f l) (hasOne f r) && _ then 1 else 0) + _ + _ = 0
    rw [hj]; simpa using Nat.add_eq_zero_iff.mpr ⟨hl, hr⟩

/-- For any binary character on a rooted binary tree, at most one positive leaf gives Dollo
score zero. With at least two positive leaves, the number of degree-two vertices of its
1-tree equals the score plus one (the extra vertex is the root of the 1-tree).

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Theorem 2. -/
theorem score_via_oneTree (f : α → Bool) (t : PlaneTree α) :
    (positiveLeaves f t ≤ 1 → score f t = 0) ∧
      (2 ≤ positiveLeaves f t → degreeTwo f t false (oneTree f t) = score f t + 1) := by
  rw [score_eq_oneTree_losses]
  refine ⟨small_cost f t, fun h => ?_⟩
  simpa [oneTree, h] using degree_balance f t false

/-- For any binary character on a rooted binary tree with ancestral state zero, there is an
extension with at most one gain and at most one loss if and only if the 1-tree has at most two
vertices of degree two.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Corollary 3. -/
theorem persistent_iff_degreeTwo_le_two (f : α → Bool) (t : PlaneTree α) :
    (∃ x : Extension t, transitions f true t false x ≤ 1 ∧ transitions f false t false x ≤ 1) ↔
      degreeTwo f t false (oneTree f t) ≤ 2 := by
  have hd := degree_balance f t false
  change degreeTwo f t false (oneTree f t) + _ = transitions f false t false (oneTree f t) + _ at hd
  rw [← score_eq_oneTree_losses] at hd
  have hs := (score_via_oneTree f t).1
  have iffScore : (∃ x : Extension t, transitions f true t false x ≤ 1 ∧
      transitions f false t false x ≤ 1) ↔ score f t ≤ 1 :=
    ⟨fun ⟨x, hx, hl⟩ => (score_le f t x hx).trans hl, fun h =>
      ⟨_, (oneTree_least f t).1, (score_eq_oneTree_losses f t) ▸ h⟩⟩
  rw [iffScore]; simp at hd; split_ifs at hd <;> omega

private theorem loss_leaf_bound (f : α → Bool) (t : PlaneTree α) (p : Bool) :
    transitions f false t p (paint f t p) + positiveLeaves f t ≤ t.leaves.card := by
  induction t generalizing p with
  | leaf a => cases p <;> cases h : f a <;> simp [transitions, positiveLeaves, PlaneTree.leaves, h]
  | node l r hl hr =>
    let q := joinState p (hasOne f l) (hasOne f r)
    specialize hl q; specialize hr q
    have zl := hasOne_pos f l; have zr := hasOne_pos f r
    have sl := small_cost f l; have sr := small_cost f r
    have sz := Multiset.card_pos.mpr l.leaves_ne_zero
    change (if p != q && q == false then 1 else 0) + transitions f false l q (paint f l q) +
      transitions f false r q (paint f r q) + (positiveLeaves f l + positiveLeaves f r) ≤
      (l.leaves + r.leaves).card
    rw [Multiset.card_add]; dsimp only [q] at *
    cases p <;> rcases Bool.dichotomy (hasOne f l) with al | al <;>
      rcases Bool.dichotomy (hasOne f r) with ar | ar <;>
      simp_all [joinState] <;> omega

/-- For any binary character on a rooted binary tree with at least two leaves, the Dollo score
lies between zero and the number of leaves minus two (equivalently, the score plus two is at most
the leaf count). The lower bound is implicit in the natural-number score.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Proposition 1. -/
theorem score_add_two_le_leaves (f : α → Bool) (t : PlaneTree α) (h : 2 ≤ t.leaves.card) :
    score f t + 2 ≤ t.leaves.card := by
  by_cases hsmall : positiveLeaves f t ≤ 1
  · rw [(score_via_oneTree f t).1 hsmall]; exact h
  · have hb := loss_leaf_bound f t false
    change transitions f false t false (oneTree f t) + _ ≤ _ at hb
    rw [← score_eq_oneTree_losses] at hb; omega

/-- For a binary character on a rooted binary tree, count maximal all-zero clades below the
birth node. Start with `p = false`. A subtree contributes its root when its parent is on a
connecting path (`p = true`) but it has no positive leaf. Propagate the marked-parent flag into
both children exactly when their parent lies on the connecting paths.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 11 and Corollary 2. -/
def maximalZeroRoots (f : α → Bool) : PlaneTree α → Bool → ℕ
  | .leaf a, p => (p && !f a).toNat
  | .node l r, p =>
    let a := (scan f l).1
    let b := (scan f r).1
    let q := joinState p a b
    (p && !(a || b)).toNat + maximalZeroRoots f l q + maximalZeroRoots f r q

private theorem zeroRoots_eq_losses (f : α → Bool) (t : PlaneTree α) (p : Bool) :
    maximalZeroRoots f t p = transitions f false t p (paint f t p) := by
  induction t generalizing p with
  | leaf a => cases p <;> cases h : f a <;> simp [maximalZeroRoots, transitions, h]
  | node l r hl hr =>
    let a := hasOne f l; let b := hasOne f r; let q := joinState p a b
    change (p && !(a || b)).toNat + maximalZeroRoots f l q + maximalZeroRoots f r q =
      (if p != q && q == false then 1 else 0) + _ + _
    rw [hl, hr]; congr 2
    dsimp only [q]
    rcases Bool.dichotomy a with ha | ha <;> rcases Bool.dichotomy b with hb | hb <;>
      cases p <;> simp [ha, hb, joinState]

/-- For every binary character on a rooted binary tree, its minimum number of losses is the
number of maximal zero clades strictly below the most recent common ancestor of the positive
leaves; the count is zero if there are no positive leaves.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Corollary 2. -/
theorem score_eq_maximalZeroRoots (f : α → Bool) (t : PlaneTree α) :
    score f t = maximalZeroRoots f t false :=
  (score_eq_oneTree_losses f t).trans (zeroRoots_eq_losses f t false).symm

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning (Tree)
open Cslib.Bioinformatics.Phylogenetics.Parsimony (Cost unitCost fitch)

/-- Equip each edge of a drawing of a rooted binary phylogenetic tree with unit substitution
cost (zero for equal states, one for unequal states), for the binary Fitch algorithm. The
external stem is not an edge of the Fitch tree.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Definition 8. -/
def fitchTree : PlaneTree α → Tree α Bool Cost
  | .leaf a => .leaf a
  | .node l r => .node unitCost (fitchTree l) unitCost (fitchTree r)

private def changeCount (f : α → Bool) : (t : PlaneTree α) → Bool → Extension t → ℕ
  | .leaf a, p, _ => if p = f a then 0 else 1
  | .node l r, p, (q, x, y) => (if p = q then 0 else 1) +
      changeCount f l q x + changeCount f r q y

private theorem changeCount_eq (f : α → Bool) (t : PlaneTree α) (p : Bool) (x : Extension t) :
    changeCount f t p x = transitions f true t p x + transitions f false t p x := by
  induction t generalizing p with
  | leaf a => cases p <;> cases h : f a <;> simp [transitions, changeCount, h]
  | node l r hl hr =>
    obtain ⟨q, x, y⟩ := x
    cases p <;> cases q <;> simp [transitions, changeCount, hl, hr] <;> omega

private def penalty (A : Finset Bool) (p : Bool) : ℕ := if p ∈ A then 0 else 1

-- The cost of the Fitch merge plus disagreement with an incoming state is bounded by the
-- two child disagreements at any proposed fork state and the cost of changing to that state.
private theorem merge_penalty (A B : Finset Bool) (p q : Bool) :
    (if (A ∩ B).Nonempty then 0 else 1) +
      penalty (if (A ∩ B).Nonempty then A ∩ B else A ∪ B) p ≤
      penalty A q + penalty B q + (if p = q then 0 else 1) := by
  by_cases hi : (A ∩ B).Nonempty
  · simp only [hi, ite_true, Nat.zero_add, penalty, Finset.mem_inter]
    split_ifs <;> grind
  · have hq : ¬(q ∈ A ∧ q ∈ B) := fun h => hi ⟨q, Finset.mem_inter.mpr h⟩
    simp only [hi, ite_false, penalty, Finset.mem_union]
    split_ifs <;> grind

private theorem fitch_bound (f : α → Bool) (u : Bool → Bool) (t : PlaneTree α)
    (p : Bool) (x : Extension t) :
    (fitch (u ∘ f) (fitchTree t)).2 + penalty (fitch (u ∘ f) (fitchTree t)).1 (u p) ≤
      changeCount f t p x := by
  induction t generalizing p with
  | leaf a =>
    simp only [fitchTree, fitch, penalty, Finset.mem_singleton, Function.comp_apply,
      Nat.zero_add, changeCount]
    split_ifs <;> grind
  | node l r hl hr =>
    obtain ⟨q, x, y⟩ := x
    specialize hl q x; specialize hr q y
    let L := fitch (u ∘ f) (fitchTree l); let R := fitch (u ∘ f) (fitchTree r)
    change L.2 + penalty L.1 (u q) ≤ _ at hl
    change R.2 + penalty R.1 (u q) ≤ _ at hr
    have hm := merge_penalty L.1 R.1 (u p) (u q)
    have he : (if u p = u q then 0 else 1 : ℕ) ≤ (if p = q then 0 else 1) := by
      split_ifs <;> grind
    change (if (L.1 ∩ R.1).Nonempty then (L.1 ∩ R.1, L.2 + R.2) else
      (L.1 ∪ R.1, L.2 + R.2 + 1)).2 + penalty (if (L.1 ∩ R.1).Nonempty then
        (L.1 ∩ R.1, L.2 + R.2) else (L.1 ∪ R.1, L.2 + R.2 + 1)).1 (u p) ≤
      (if p = q then 0 else 1) + changeCount f l q x + changeCount f r q y
    by_cases hi : (L.1 ∩ R.1).Nonempty <;> simp only [hi, ite_true, ite_false] at hm ⊢ <;> omega

private theorem fitch_le_score (f : α → Bool) (u : Bool → Bool) (t : PlaneTree α) :
    (fitch (u ∘ f) (fitchTree t)).2 ≤ score f t + 1 := by
  have h := fitch_bound f u t false (oneTree f t)
  rw [changeCount_eq, ← score_eq_oneTree_losses] at h
  have hg := (oneTree_least f t).1
  omega

/-- For a binary character on any rooted binary tree, its Fitch parsimony score (unit edge
costs, ignoring the root edge) is at most one more than the smaller of its Dollo score and the
Dollo score of the character with zero and one exchanged.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Proposition 2. -/
theorem fitch_le_min_score (f : α → Bool) (t : PlaneTree α) :
    (fitch f (fitchTree t)).2 ≤ min (score f t) (score (fun a => !f a) t) + 1 := by
  have a := fitch_le_score f id t
  have b := fitch_le_score (fun a => !f a) (!·) t
  have e : ((!·) ∘ fun a => !f a) = f := funext fun x => Bool.not_not _
  rw [e] at b
  change (fitch f (fitchTree t)).2 ≤ _ at a
  omega

-- Two caterpillars, each ending in a cherry of opposite states. Every label is a distinct taxon.
private def spine (b : Bool) : ℕ → PlaneTree (Bool × ℕ)
  | 0 => .leaf (b, 0)
  | n + 1 => .node (.leaf (b, n + 1)) (spine b n)

private theorem spine_labels (b : Bool) (n : ℕ) :
    (spine b n).leaves.Nodup ∧ ∀ z ∈ (spine b n).leaves, z.1 = b ∧ z.2 ≤ n := by
  induction n with
  | zero => simp [spine, PlaneTree.leaves]
  | succ n ih =>
    obtain ⟨hd, hm⟩ := ih
    simp only [spine, PlaneTree.leaves, Multiset.singleton_add, Multiset.nodup_cons,
      Multiset.mem_cons]
    refine ⟨⟨fun h => ?_, hd⟩, ?_⟩
    · have := (hm _ h).2; omega
    · rintro z (rfl | hz)
      · exact ⟨rfl, le_rfl⟩
      · exact ⟨(hm _ hz).1, (hm _ hz).2.trans (Nat.le_succ n)⟩

private theorem spine_zeros (f : Bool × ℕ → Bool) (b c : Bool) (h₀ : f (b, 0) = !c)
    (h₁ : ∀ i, f (b, i + 1) = c) (n : ℕ) :
    (scan f (spine b (n + 1))).1 = true ∧
      maximalZeroRoots f (spine b (n + 1)) true = (if c then 1 else n + 1) := by
  induction n with
  | zero => cases c <;> simp [spine, scan, maximalZeroRoots, h₀, h₁, joinState]
  | succ n ih =>
    obtain ⟨hp, hz⟩ := ih
    change (f (b, n + 2) || (scan f (spine b (n + 1))).1) = true ∧
      (true && !(f (b, n + 2) || (scan f (spine b (n + 1))).1)).toNat +
        maximalZeroRoots f (.leaf (b, n + 2))
          (joinState true (f (b, n + 2)) (scan f (spine b (n + 1))).1) +
        maximalZeroRoots f (spine b (n + 1))
          (joinState true (f (b, n + 2)) (scan f (spine b (n + 1))).1) = _
    cases c <;> simp [hp, hz, h₁, maximalZeroRoots, joinState, Nat.add_comm]

private theorem twin_score (f : Bool × ℕ → Bool) (c : Bool) (n : ℕ)
    (h₀ : f (false, 0) = !c) (h₁ : ∀ i, f (false, i + 1) = c)
    (h₂ : f (true, 0) = !(!c)) (h₃ : ∀ i, f (true, i + 1) = !c) :
    score f (.node (spine false (n + 1)) (spine true (n + 1))) = n + 2 := by
  obtain ⟨al, hl⟩ := spine_zeros f false c h₀ h₁ n
  obtain ⟨ar, hr⟩ := spine_zeros f true (!c) h₂ h₃ n
  rw [score_eq_maximalZeroRoots, maximalZeroRoots]
  cases c <;> simp [al, ar, hl, hr, joinState]; omega

private def solid (q : Bool) : (t : PlaneTree α) → Extension t
  | .leaf _ => ()
  | .node l r => (q, solid q l, solid q r)

private theorem spine_changes (f : Bool × ℕ → Bool) (b : Bool) (h₀ : f (b, 0) = !b)
    (h₁ : ∀ i, f (b, i + 1) = b) (n : ℕ) :
    changeCount f (spine b n) b (solid b _) = 1 := by
  induction n with
  | zero => cases b <;> simp [spine, changeCount, h₀]
  | succ n ih => simpa [spine, solid, changeCount, h₁] using ih

private theorem change_parent (f : α → Bool) (t : PlaneTree α) (x : Extension t) (p q : Bool) :
    changeCount f t p x ≤ 1 + changeCount f t q x := by
  cases t with
  | leaf a => simp only [changeCount]; split_ifs <;> omega
  | node l r => obtain ⟨s, a, b⟩ := x; simp only [changeCount]; split_ifs <;> omega

/-- For every natural bound there is a rooted binary tree on distinct taxa with at least two
leaves, and a binary character, such that *both* its Dollo score and its complement's Dollo
score exceed its Fitch score by at least the given bound, on the very same tree.

Sources: Bouckaert, Fischer and Wicke, arXiv:2011.13479v2, Proposition 3; the two-caterpillar
witness here is an alternative construction. -/
theorem exists_simultaneous_fitch_gap (m : ℕ) :
    ∃ (t : PlaneTree (Bool × ℕ)) (f : Bool × ℕ → Bool), t.leaves.Nodup ∧ 2 ≤ t.leaves.card ∧
      (fitch f (fitchTree t)).2 + m ≤ score f t ∧
      (fitch f (fitchTree t)).2 + m ≤ score (fun a => !f a) t := by
  let n := m + 1
  let l := spine false (n + 1); let r := spine true (n + 1)
  let t := PlaneTree.node l r
  let f : Bool × ℕ → Bool := fun z => if z.2 = 0 then !z.1 else z.1
  have sl : score f t = n + 2 := twin_score f false n rfl (fun _ => rfl) rfl (fun _ => rfl)
  have sr : score (fun a => !f a) t = n + 2 :=
    twin_score _ true n rfl (fun _ => rfl) rfl (fun _ => rfl)
  have hL := spine_changes f false rfl (fun _ => rfl) (n + 1)
  have hR := spine_changes f true rfl (fun _ => rfl) (n + 1)
  have hP := change_parent f r (solid true r) false true
  have hf := fitch_bound f id t false (false, solid false l, solid true r)
  change (fitch f (fitchTree t)).2 + _ ≤ 0 + changeCount f l false (solid false l) +
    changeCount f r false (solid true r) at hf
  change changeCount f l false (solid false l) = 1 at hL
  change changeCount f r true (solid true r) = 1 at hR
  have dl := spine_labels false (n + 1); have dr := spine_labels true (n + 1)
  have hdis : Disjoint l.leaves r.leaves := Multiset.disjoint_left.mpr fun hx hy =>
    Bool.noConfusion ((dl.2 _ hx).1.symm.trans (dr.2 _ hy).1)
  have cl := Multiset.card_pos.mpr l.leaves_ne_zero
  have cr := Multiset.card_pos.mpr r.leaves_ne_zero
  refine ⟨t, f, Multiset.nodup_add.mpr ⟨dl.1, dr.1, hdis⟩, ?_, ?_, ?_⟩
  · change 2 ≤ (l.leaves + r.leaves).card; rw [Multiset.card_add]; omega
  · rw [sl]; dsimp only [n]; omega
  · rw [sr]; dsimp only [n]; omega

end Domains.Biology.Phylogenetics.Dollo
