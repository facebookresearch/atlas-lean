/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Fibonacci counts of convex characters

Subdivide an edge of the unrooted binary tree and draw its two branches below the subdivision
vertex. The taxa are the distinct leaf positions, not the interior vertex labels. A character
is an unordered partition of these positions. It is convex precisely when its blocks can be
separated by cutting edges. The choice of cuts is *not* part of the character.

At most one block can meet both children: its connecting subtree uses their common parent.
Keep either a partition, or a partition with a distinguished block that can reach the parent.
The latter stores its distinguished block separately. This gives a disjoint decomposition of
actual leaf partitions, including when singleton states are forbidden. In the generating
polynomial a completed state has weight `X`; an unfinished state passing through the parent
has weight `e`, with multiplication rule `e² = X + e`.

## Reference

S. Kelk and G. Stamoulis, *A note on convex characters, Fibonacci numbers and exponential-time
algorithms*, Advances in Applied Mathematics 84 (2017), 34–46.
https://doi.org/10.1016/j.aam.2016.10.003
-/

@[expose] public section

namespace Phylogenetics.ConvexCharacter

open Finset Polynomial

/-- A nonempty set of leaf addresses: `tip` is the singleton empty address, `left` and `right`
prefix every address by one child direction, and `both` takes the union of two such prefixed
sets. The type is independent of a tree; only blocks on the given leaves occur in a character.
Sources: Kelk and Stamoulis (2017), §2 (states as blocks of a taxon partition). -/
inductive Block where
  /-- The unique leaf at this position.
  Sources: Kelk and Stamoulis (2017), §2 (taxa). -/
  | tip
  /-- A nonempty leaf set wholly in the left child.
  Sources: Kelk and Stamoulis (2017), §4 (edge-rooted representation). -/
  | left (a : Block)
  /-- A nonempty leaf set wholly in the right child.
  Sources: Kelk and Stamoulis (2017), §4 (edge-rooted representation). -/
  | right (b : Block)
  /-- The union of the nonempty left and right leaf sets.
  Sources: Kelk and Stamoulis (2017), §4, equation (4). -/
  | both (a b : Block)
  deriving DecidableEq

/-- The number of leaf taxa in a block: a tip contributes one, either one-sided embedding
preserves the size, and a block meeting both children has the sum of their sizes.
Sources: Kelk and Stamoulis (2017), §§2 and 4 (cardinality of a state). -/
def Block.numTaxa : Block → ℕ
  | .tip => 1
  | .left a | .right a => a.numTaxa
  | .both a b => a.numTaxa + b.numTaxa

/-- On a child edge, `keep = true` preserves the root component of a cut subtree. Cutting
that edge instead completes the root component if it contains any leaves and leaves no
component attached to the parent.
Sources: Kelk and Stamoulis (2017), §2 (connected state subtrees); edge-cut representation. -/
def cutComponents.attach (keep : Bool) (p : Multiset Block × Option Block) :
    Multiset Block × Option Block :=
  if keep then p else (p.2.elim p.1 (· ::ₘ p.1), none)

/-- If every pair of Boolean labels at a branch specifies which of its two child edges are
retained, these are the nonempty leaf sets of the components after the cuts. The component
containing the root is kept separately if it contains any leaves. An empty component makes
no contribution. Leaf positions are distinguished by their left and right addresses.
Sources: Kelk and Stamoulis (2017), §2 (connected state subtrees); edge-cut representation. -/
def cutComponents : BinaryTree (Bool × Bool) → Multiset Block × Option Block
  | .nil => (0, some .tip)
  | .node (a, b) l r =>
    let (p, i) := cutComponents.attach a (cutComponents l)
    let (q, j) := cutComponents.attach b (cutComponents r)
    (p.map .left + q.map .right, match i, j with
      | none, none => none
      | some x, none => some (.left x)
      | none, some y => some (.right y)
      | some x, some y => some (.both x y))

/-- The character induced by cutting the edges with false labels in an edge-rooted tree
`d`: take the nonempty taxon sets of all surviving connected components, forgetting the
root and disregarding components with no taxa. This retains no information about the
colors of interior vertices that do not affect the leaf partition.
Sources: Kelk and Stamoulis (2017), §2, definition of a convex character. -/
def cutPartition (d : BinaryTree (Bool × Bool)) : Multiset Block :=
  let p := cutComponents d
  p.2.elim p.1 (· ::ₘ p.1)

private abbrev Parts := Multiset Block
private abbrev Marked := Parts × Block
private abbrev Tables := Finset Parts × Finset Marked

private def apart (p : Parts × Parts) : Parts := p.1.map Block.left + p.2.map Block.right

private def join (p : Marked × Marked) : Parts :=
  .both p.1.2 p.2.2 ::ₘ apart (p.1.1, p.2.1)

private def leftMark (p : Marked × Parts) : Marked := (apart (p.1.1, p.2), .left p.1.2)
private def rightMark (p : Parts × Marked) : Marked := (apart (p.1, p.2.1), .right p.2.2)
private def bothMark (p : Marked × Marked) : Marked := (apart (p.1.1, p.2.1), .both p.1.2 p.2.2)

private def pairs {α β γ : Type} [DecidableEq γ] (f : α × β → γ)
    (s : Finset α) (t : Finset β) : Finset γ := (s ×ˢ t).image f

private def combine (l r : Tables) : Tables :=
  (pairs apart l.1 r.1 ∪ pairs join l.2 r.2,
    pairs leftMark l.2 r.1 ∪ pairs rightMark l.1 r.2 ∪ pairs bothMark l.2 r.2)

private def tables (singletons : Bool) : BinaryTree Unit → Tables
  | .nil => (if singletons then {{Block.tip}} else ∅, {(0, .tip)})
  | .node _ l r => combine (tables singletons l) (tables singletons r)

/-- All ways of cutting edges of the given binary drawing: label the two child edges of
each internal node independently with Booleans (`true` keeps that edge). No cuts are needed
at a leaf.
Sources: Kelk and Stamoulis (2017), §2 (connected state subtrees); edge-cut representation. -/
def edgeCutDrawings : BinaryTree Unit → Finset (BinaryTree (Bool × Bool))
  | .nil => {.nil}
  | .node _ l r => (Finset.univ ×ˢ (edgeCutDrawings l ×ˢ edgeCutDrawings r)).image
      (fun (p : (Bool × Bool) × _ × _) => BinaryTree.node p.1 p.2.1 p.2.2)

/-- The distinct convex characters on the tree obtained by suppressing the degree-two root
of `t`: take the unordered leaf partition induced by each possible set of edge cuts, counting
equal partitions only once. If `singletons` is false, retain only partitions whose every block
contains at least two taxa. The one-leaf drawing is allowed as a boundary case.
Sources: Kelk and Stamoulis (2017), §2, definitions of convexity and of `g₁` and `g₂`. -/
def characters (t : BinaryTree Unit) (singletons : Bool) : Finset (Multiset Block) :=
  ((edgeCutDrawings t).image cutPartition).filter
    (fun p => singletons = true ∨ ∀ b ∈ p, 2 ≤ b.numTaxa)

/-! ### The partition tables enumerate exactly the images of edge cuts -/

private abbrev Packet := Parts × Option Block

private def finish (p : Packet) : Parts := p.2.elim p.1 (· ::ₘ p.1)

private def stitch (p q : Packet) : Packet :=
  (apart (p.1, q.1), match p.2, q.2 with
    | none, none => none
    | some a, none => some (.left a)
    | none, some b => some (.right b)
    | some a, some b => some (.both a b))

private lemma cut_node (a b : Bool) (l r : BinaryTree (Bool × Bool)) :
    cutComponents (.node (a, b) l r) = stitch (cutComponents.attach a (cutComponents l))
      (cutComponents.attach b (cutComponents r)) := rfl

@[simp] private lemma close_edge (t : BinaryTree (Bool × Bool)) :
    cutComponents.attach false (cutComponents t) = (cutPartition t, none) := rfl

@[simp] private lemma keep_edge (t : BinaryTree (Bool × Bool)) :
    cutComponents.attach true (cutComponents t) = cutComponents t := rfl

private lemma pair_mem {α β γ : Type} [DecidableEq γ] (f : α × β → γ)
    {s : Finset α} {t : Finset β} {a b} (ha : a ∈ s) (hb : b ∈ t) :
    f (a, b) ∈ pairs f s t := mem_image_of_mem _ (mem_product.2 ⟨ha, hb⟩)

private def Represented (s : Tables) (p : Packet) : Prop := finish p ∈ s.1 ∧
  ∀ b, p.2 = some b → (p.1, b) ∈ s.2

private lemma represented_attach {s : Tables} {p : Packet} (hp : Represented s p) (k : Bool) :
    Represented s (cutComponents.attach k p) := by
  cases k with
  | true => exact hp
  | false => exact ⟨hp.1, fun _ h => by cases h⟩

private lemma represented_stitch {s t : Tables} {p q : Packet} (hp : Represented s p)
    (hq : Represented t q) : Represented (combine s t) (stitch p q) := by
  obtain ⟨p, _ | a⟩ := p <;> obtain ⟨q, _ | b⟩ := q
  · exact ⟨mem_union_left _ (pair_mem apart hp.1 hq.1), fun _ h => by cases h⟩
  · constructor
    · apply mem_union_left
      simpa [stitch, finish, apart] using pair_mem apart hp.1 hq.1
    · intro v hv
      cases hv
      exact mem_union_left _ (mem_union_right _ (pair_mem rightMark hp.1 (hq.2 b rfl)))
  · constructor
    · apply mem_union_left
      simpa [stitch, finish, apart] using pair_mem apart hp.1 hq.1
    · intro v hv
      cases hv
      exact mem_union_left _ (mem_union_left _ (pair_mem leftMark (hp.2 a rfl) hq.1))
  · exact ⟨mem_union_right _ (pair_mem join (hp.2 a rfl) (hq.2 b rfl)),
      fun _ h => by cases h; exact mem_union_right _ (pair_mem bothMark (hp.2 a rfl) (hq.2 b rfl))⟩

private lemma cuts_represented (t : BinaryTree Unit) : ∀ d ∈ edgeCutDrawings t,
    Represented (tables true t) (cutComponents d) := by
  induction t with
  | nil =>
    intro d hd
    obtain rfl : d = .nil := mem_singleton.mp hd
    exact ⟨by decide, fun _ h => by cases h; decide⟩
  | node u l r hl hr =>
    intro d hd
    obtain ⟨⟨⟨a, b⟩, x, y⟩, h, rfl⟩ := mem_image.mp hd
    have hxy := mem_product.mp (mem_product.mp h).2
    rw [cut_node]
    exact represented_stitch (represented_attach (hl x hxy.1) a) (represented_attach (hr y hxy.2) b)

private lemma drawing_node {l r : BinaryTree Unit} {x y} (hx : x ∈ edgeCutDrawings l)
    (hy : y ∈ edgeCutDrawings r) (a b : Bool) :
    BinaryTree.node (a, b) x y ∈ edgeCutDrawings (.node () l r) := by
  apply mem_image.mpr
  exact ⟨((a, b), x, y), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hx, hy⟩⟩, rfl⟩

private lemma realize_tables (t : BinaryTree Unit) :
    (∀ p ∈ (tables true t).1, ∃ d ∈ edgeCutDrawings t, cutPartition d = p) ∧
    (∀ p ∈ (tables true t).2, ∃ d ∈ edgeCutDrawings t, cutComponents d = (p.1, some p.2)) := by
  induction t with
  | nil =>
    constructor <;> intro p hp <;> obtain rfl := mem_singleton.mp hp <;>
      exact ⟨.nil, Finset.mem_singleton_self _, rfl⟩
  | node u l r hl hr =>
    cases u
    constructor
    · intro p hp
      rcases mem_union.mp hp with h | h
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
        obtain ⟨x, hx, ha⟩ := hl.1 a (mem_product.mp hab).1
        obtain ⟨y, hy, hb⟩ := hr.1 b (mem_product.mp hab).2
        refine ⟨_, drawing_node hx hy false false, ?_⟩
        change finish (cutComponents _) = _
        rw [cut_node, close_edge, close_edge, ha, hb]
        rfl
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
        obtain ⟨x, hx, ha⟩ := hl.2 a (mem_product.mp hab).1
        obtain ⟨y, hy, hb⟩ := hr.2 b (mem_product.mp hab).2
        refine ⟨_, drawing_node hx hy true true, ?_⟩
        change finish (cutComponents _) = _
        rw [cut_node, keep_edge, keep_edge, ha, hb]
        rfl
    · intro p hp
      rcases mem_union.mp hp with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
          obtain ⟨x, hx, ha⟩ := hl.2 a (mem_product.mp hab).1
          obtain ⟨y, hy, hb⟩ := hr.1 b (mem_product.mp hab).2
          refine ⟨_, drawing_node hx hy true false, ?_⟩
          rw [cut_node, keep_edge, close_edge, ha, hb]
          rfl
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
          obtain ⟨x, hx, ha⟩ := hl.1 a (mem_product.mp hab).1
          obtain ⟨y, hy, hb⟩ := hr.2 b (mem_product.mp hab).2
          refine ⟨_, drawing_node hx hy false true, ?_⟩
          rw [cut_node, close_edge, keep_edge, ha, hb]
          rfl
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
        obtain ⟨x, hx, ha⟩ := hl.2 a (mem_product.mp hab).1
        obtain ⟨y, hy, hb⟩ := hr.2 b (mem_product.mp hab).2
        refine ⟨_, drawing_node hx hy true true, ?_⟩
        rw [cut_node, keep_edge, keep_edge, ha, hb]
        rfl

private lemma raw_eq_tables (t : BinaryTree Unit) :
    (edgeCutDrawings t).image cutPartition = (tables true t).1 := by
  ext p
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    exact (cuts_represented t d hd).1
  · exact fun h => mem_image.mpr ((realize_tables t).1 p h)

/-! ### Restricting completed states to at least two taxa -/

private def Good (p : Parts) : Prop := ∀ b ∈ p, 2 ≤ b.numTaxa
private instance (p : Parts) : Decidable (Good p) := inferInstanceAs (Decidable (∀ b ∈ p, _))

private lemma taxa_pos (b : Block) : 0 < b.numTaxa := by
  induction b <;> simp_all [Block.numTaxa]

private lemma good_apart (a b : Parts) : Good (apart (a, b)) ↔ Good a ∧ Good b := by
  simp [Good, apart, Multiset.mem_map, Block.numTaxa, or_imp, forall_and]

private lemma good_join (a b : Marked) : Good (join (a, b)) ↔ Good a.1 ∧ Good b.1 := by
  have ha := taxa_pos a.2
  have hb := taxa_pos b.2
  change Good (Block.both a.2 b.2 ::ₘ apart (a.1, b.1)) ↔ _
  have h : ∀ (x : Block) (m : Parts), Good (x ::ₘ m) ↔ 2 ≤ x.numTaxa ∧ Good m := by
    intro x m
    simp [Good, Multiset.mem_cons, or_imp, forall_and]
  rw [h, good_apart, Block.numTaxa, and_iff_right (by omega)]

private lemma pairs_filter {α β γ : Type} [DecidableEq γ] (f : α × β → γ)
    (s : Finset α) (t : Finset β) (P : α → Prop) (Q : β → Prop) (R : γ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (h : ∀ a b, R (f (a, b)) ↔ P a ∧ Q b) :
    (pairs f s t).filter R = pairs f (s.filter P) (t.filter Q) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hm, hr⟩ := mem_filter.mp hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hm
    exact pair_mem f (mem_filter.mpr ⟨(mem_product.mp hab).1, ((h a b).mp hr).1⟩)
      (mem_filter.mpr ⟨(mem_product.mp hab).2, ((h a b).mp hr).2⟩)
  · intro hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact mem_filter.mpr ⟨pair_mem _ (mem_filter.mp ha).1 (mem_filter.mp hb).1,
      (h a b).mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩

private def restrict (t : Tables) : Tables := (t.1.filter Good, t.2.filter (fun p => Good p.1))

private lemma restrict_combine (l r : Tables) : restrict (combine l r) =
    combine (restrict l) (restrict r) := by
  have h₁ := pairs_filter apart l.1 r.1 Good Good Good good_apart
  have h₂ := pairs_filter join l.2 r.2 _ _ Good good_join
  have h₃ := pairs_filter leftMark l.2 r.1 (fun p => Good p.1) Good (fun p => Good p.1)
    (fun a b => good_apart a.1 b)
  have h₄ := pairs_filter rightMark l.1 r.2 Good (fun p => Good p.1) (fun p => Good p.1)
    (fun a b => good_apart a b.1)
  have h₅ := pairs_filter bothMark l.2 r.2 (fun p => Good p.1) (fun p => Good p.1)
    (fun p => Good p.1) (fun a b => good_apart a.1 b.1)
  simp only [restrict, combine, Finset.filter_union, h₁, h₂, h₃, h₄, h₅]

private lemma tables_false (t : BinaryTree Unit) : restrict (tables true t) = tables false t := by
  induction t with
  | nil => decide
  | node u l r hl hr => rw [tables, tables, restrict_combine, hl, hr]

private lemma characters_eq (t : BinaryTree Unit) (s : Bool) :
    characters t s = (tables s t).1 := by
  cases s with
  | true => simp [characters, raw_eq_tables]
  | false =>
    rw [characters, raw_eq_tables, ← tables_false]
    ext p
    simp [restrict, Good]

/-! ### Unique recovery of child partitions from each entry at a branch -/

private def projL : Block → Option Block
  | .left a => some a
  | _ => none

private def projR : Block → Option Block
  | .right a => some a
  | _ => none

private def projPair : Block → Option (Block × Block)
  | .both a b => some (a, b)
  | _ => none

private lemma filterNone {α β : Type} (s : Multiset α) :
    s.filterMap (fun _ => (none : Option β)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih => simpa [Multiset.filterMap_cons] using ih

@[simp] private lemma projL_apart (p : Parts × Parts) : (apart p).filterMap projL = p.1 := by
  simp only [apart, Multiset.filterMap_add, Multiset.filterMap_map]
  change p.1.filterMap some + p.2.filterMap (fun _ => none) = _
  rw [Multiset.filterMap_some, filterNone, add_zero]

@[simp] private lemma projR_apart (p : Parts × Parts) : (apart p).filterMap projR = p.2 := by
  simp only [apart, Multiset.filterMap_add, Multiset.filterMap_map]
  change p.1.filterMap (fun _ => none) + p.2.filterMap some = _
  rw [Multiset.filterMap_some, filterNone, zero_add]

@[simp] private lemma projPair_apart (p : Parts × Parts) : (apart p).filterMap projPair = 0 := by
  simp only [apart, Multiset.filterMap_add, Multiset.filterMap_map]
  change p.1.filterMap (fun _ => none) + p.2.filterMap (fun _ => none) = _
  rw [filterNone, filterNone, add_zero]

private lemma apart_inj : Function.Injective apart := by
  intro x y h
  exact Prod.ext (by simpa using congrArg (Multiset.filterMap projL) h)
    (by simpa using congrArg (Multiset.filterMap projR) h)

private lemma apart_ne_join (x y) : apart x ≠ join y := by
  intro h
  simpa [join, Multiset.filterMap_cons, projPair] using congrArg (Multiset.filterMap projPair) h

private lemma join_inj : Function.Injective join := by
  rintro ⟨⟨a, b⟩,⟨c, d⟩⟩ ⟨⟨e, f⟩,⟨g, h⟩⟩ eq
  have hl : a = e := by
    simpa [join, Multiset.filterMap_cons, projL] using congrArg (Multiset.filterMap projL) eq
  have hr : c = g := by
    simpa [join, Multiset.filterMap_cons, projR] using congrArg (Multiset.filterMap projR) eq
  have hb : b = f ∧ d = h := by
    simpa [join, Multiset.filterMap_cons, projPair] using congrArg (Multiset.filterMap projPair) eq
  obtain ⟨rfl, rfl⟩ := hb
  cases hl
  cases hr
  rfl

private lemma leftMark_inj : Function.Injective leftMark := by
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨e, f⟩, g⟩ eq
  obtain ⟨h, rfl⟩ := (show apart (a, c) = apart (e, g) ∧ b = f by simpa [leftMark] using eq)
  simpa using apart_inj h

private lemma rightMark_inj : Function.Injective rightMark := by
  rintro ⟨a,⟨b, c⟩⟩ ⟨e,⟨f, g⟩⟩ eq
  obtain ⟨h, rfl⟩ := (show apart (a, b) = apart (e, f) ∧ c = g by simpa [rightMark] using eq)
  simpa using apart_inj h

private lemma bothMark_inj : Function.Injective bothMark := by
  rintro ⟨⟨a, b⟩,⟨c, d⟩⟩ ⟨⟨e, f⟩,⟨g, h⟩⟩ eq
  obtain ⟨hp, rfl, rfl⟩ := (show apart (a, c) = apart (e, g) ∧ b = f ∧ d = h by
    simpa [bothMark] using eq)
  simpa using apart_inj hp

private lemma disjoint_pairs {α β γ δ ε : Type} [DecidableEq ε] {f : α × β → ε}
    {g : γ × δ → ε} (h : ∀ x y, f x ≠ g y) (s t u v) :
    Disjoint (pairs f s t) (pairs g u v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hy
  exact h a b hb.symm

/-! ### State-count generating polynomials -/

private abbrev Poly := Polynomial ℕ
private noncomputable def mass {α : Type} (s : Finset α) (size : α → ℕ) : Poly :=
  ∑ a ∈ s, X ^ size a

private lemma mass_union {α : Type} [DecidableEq α] {s t : Finset α} (h : Disjoint s t)
    (w : α → ℕ) : mass (s ∪ t) w = mass s w + mass t w := Finset.sum_union h

private lemma mass_pairs {α β γ : Type} [DecidableEq γ] (f : α × β → γ)
    (hf : Function.Injective f) (s : Finset α) (t : Finset β) (w : γ → ℕ)
    (u : α → ℕ) (v : β → ℕ) (k : ℕ) (hw : ∀ a b, w (f (a, b)) = u a + v b + k) :
    mass (pairs f s t) w = mass s u * mass t v * X ^ k := by
  classical
  simp only [mass, pairs, Finset.sum_image (fun _ _ _ _ h => hf h), Finset.sum_product,
    hw, pow_add, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private noncomputable def polys (p : Tables) : Poly × Poly :=
  (mass p.1 Multiset.card, mass p.2 (fun a => a.1.card))

private noncomputable def times (p q : Poly × Poly) : Poly × Poly :=
  (p.1 * q.1 + X * p.2 * q.2, p.2 * q.1 + p.1 * q.2 + p.2 * q.2)

private lemma polys_combine (l r : Tables) : polys (combine l r) = times (polys l) (polys r) := by
  have hd₁ := disjoint_pairs apart_ne_join l.1 r.1 l.2 r.2
  have hd₂ := disjoint_pairs (f := leftMark) (g := rightMark)
    (fun _ _ h => by cases congrArg Prod.snd h) l.2 r.1 l.1 r.2
  have hd₃ := disjoint_pairs (f := leftMark) (g := bothMark)
    (fun _ _ h => by cases congrArg Prod.snd h) l.2 r.1 l.2 r.2
  have hd₄ := disjoint_pairs (f := rightMark) (g := bothMark)
    (fun _ _ h => by cases congrArg Prod.snd h) l.1 r.2 l.2 r.2
  have h₁ := mass_pairs apart apart_inj l.1 r.1 Multiset.card Multiset.card Multiset.card 0
    (by simp [apart])
  have h₂ := mass_pairs join join_inj l.2 r.2 Multiset.card (fun a => a.1.card)
    (fun a => a.1.card) 1 (by simp [join, apart])
  have h₃ := mass_pairs leftMark leftMark_inj l.2 r.1 (fun a => a.1.card) (fun a => a.1.card)
    Multiset.card 0 (by simp [leftMark, apart])
  have h₄ := mass_pairs rightMark rightMark_inj l.1 r.2 (fun a => a.1.card) Multiset.card
    (fun a => a.1.card) 0 (by simp [rightMark, apart])
  have h₅ := mass_pairs bothMark bothMark_inj l.2 r.2 (fun a => a.1.card) (fun a => a.1.card)
    (fun a => a.1.card) 0 (by simp [bothMark, apart])
  simp only [polys, combine, times, mass_union hd₁, mass_union hd₂,
    mass_union (Finset.disjoint_union_left.mpr ⟨hd₃, hd₄⟩), h₁, h₂, h₃, h₄, h₅,
    pow_zero, pow_one, mul_one]
  congr 2
  ring

private noncomputable def powers : ℕ → Poly × Poly
  | 0 => (1, 0)
  | n + 1 => (X * (powers n).2, (powers n).1 + (powers n).2)

private lemma powers_add (m n : ℕ) : powers (m + n) = times (powers m) (powers n) := by
  induction n with
  | zero => simp [times, powers]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [powers, ih, times]
    apply Prod.ext <;> dsimp <;> ring

private def width (singletons : Bool) : ℕ := if singletons then 2 else 1

private lemma polys_tables (s : Bool) (t : BinaryTree Unit) :
    polys (tables s t) = powers (width s * t.numLeaves) := by
  induction t with
  | nil => cases s <;> simp [tables, polys, mass, width, powers, BinaryTree.numLeaves]
  | node _ l r hl hr => rw [tables, polys_combine, hl, hr, BinaryTree.numLeaves,
      Nat.mul_add, powers_add]

private lemma eval_powers (n : ℕ) : (powers (n + 1)).1.eval 1 = Nat.fib n ∧
    (powers (n + 1)).2.eval 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    change (X * (powers (n + 1)).2).eval 1 = _ ∧
      ((powers (n + 1)).1 + (powers (n + 1)).2).eval 1 = _
    simp [ih.1, ih.2, Nat.fib_add_two]

private lemma total (s : Bool) (t : BinaryTree Unit) :
    (characters t s).card = Nat.fib (width s * t.numLeaves - 1) := by
  have h := congrArg (fun p : Poly × Poly => p.1.eval 1) (polys_tables s t)
  have hp : 0 < width s * t.numLeaves := Nat.mul_pos (by cases s <;> decide) t.numLeaves_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hm] at h ⊢
  rw [characters_eq]
  change (mass (tables s t).1 Multiset.card).eval 1 = _ at h
  rw [(eval_powers m).1] at h
  simpa [mass, Polynomial.eval_finsetSum] using h

private lemma coeff_powers (n j : ℕ) : ((powers (n + 1)).2).coeff j = (n - j).choose j := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero => cases j <;> simp [powers, Polynomial.coeff_one]
  | one => cases j with
    | zero => simp [powers]
    | succ j => simp [powers, Polynomial.coeff_one]
  | more n ih₀ ih₁ =>
    change (((X * (powers (n + 1)).2) + (powers (n + 2)).2) : Poly).coeff j = _
    rw [Polynomial.coeff_add, ih₁]
    cases j with
    | zero => simp
    | succ j =>
      rw [Polynomial.coeff_X_mul, ih₀]
      by_cases h : j ≤ n
      · rw [show n + 1 - (j + 1) = n - j by omega, show n + 2 - (j + 1) = (n - j) + 1 by omega,
          Nat.choose_succ_succ']
      · have hj : 0 < j := by omega
        rw [Nat.choose_eq_zero_of_lt (show n - j < j by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 - (j + 1) < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 2 - (j + 1) < j + 1 by omega)]

private lemma byStates (s : Bool) (t : BinaryTree Unit) (hn : 2 ≤ t.numLeaves) (r : ℕ)
    (hr : 1 ≤ r) : ((characters t s).filter (fun p => p.card = r)).card =
      (width s * t.numLeaves - r - 1).choose (r - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hw : 1 ≤ width s := by cases s <;> decide
  have hbig : 2 ≤ width s * t.numLeaves :=
    le_trans hn (Nat.le_mul_of_pos_left _ hw)
  obtain ⟨n, he⟩ : ∃ n, width s * t.numLeaves = n + 2 := ⟨_, (Nat.sub_add_cancel hbig).symm⟩
  have h := congrArg (fun p : Poly × Poly => p.1.coeff (j + 1)) (polys_tables s t)
  rw [he] at h ⊢
  rw [characters_eq]
  change (mass (tables s t).1 Multiset.card).coeff (j + 1) = (powers (n + 2)).1.coeff (j + 1) at h
  rw [show (powers (n + 2)).1 = X * (powers (n + 1)).2 from rfl, Polynomial.coeff_X_mul,
    coeff_powers] at h
  have heq : n + 2 - (j + 1) - 1 = n - j := by omega
  rw [heq]
  simpa [mass, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm] using h

/-- On an edge-rooted drawing `t` of a binary phylogenetic tree, the number of all convex
leaf partitions is `F(2n − 1)`, where `n` is its number of leaves. The formula also holds
for the one-leaf drawing, for which the only partition consists of one singleton.
Sources: Kelk and Stamoulis (2017), Theorem 3; the one-leaf case follows directly. -/
theorem card_characters (t : BinaryTree Unit) :
    (characters t true).card = Nat.fib (2 * t.numLeaves - 1) := total true t

/-- On an edge-rooted drawing `t` with `n` leaf taxa, the convex leaf partitions with each
state occurring at least twice number `F(n − 1)`. The formula includes the one-leaf case,
where there is no such partition and `F(0) = 0`.
Sources: Kelk and Stamoulis (2017), Theorem 3; the one-leaf case follows directly. -/
theorem card_characters_noSingletons (t : BinaryTree Unit) :
    (characters t false).card = Nat.fib (t.numLeaves - 1) := by simpa [width] using total false t

/-- On an edge-rooted drawing of an unrooted binary phylogenetic tree on `n ≥ 2` taxa, for
every `r ≥ 1` the number of convex leaf partitions with `r` states is `choose (2n−r−1) (r−1)`.
Natural subtraction truncates at zero, giving zero outside the feasible range `r ≤ n`.
Sources: M. Steel (1992), *The complexity of reconstructing trees from qualitative characters
and subtrees*; Kelk and Stamoulis (2017), §2, equation (1). -/
theorem card_characters_by_states (t : BinaryTree Unit) (hn : 2 ≤ t.numLeaves) (r : ℕ)
    (hr : 1 ≤ r) : ((characters t true).filter (fun p => p.card = r)).card =
      (2 * t.numLeaves - r - 1).choose (r - 1) := byStates true t hn r hr

/-- On an edge-rooted drawing of an unrooted binary phylogenetic tree on `n ≥ 2` taxa, for
`r ≥ 1` the convex leaf partitions with `r` states each occurring on at least two taxa number
`choose (n−r−1) (r−1)`. Natural subtraction truncates at zero.
Sources: Kelk and Stamoulis (2017), Theorem 1. -/
theorem card_characters_noSingletons_by_states (t : BinaryTree Unit) (hn : 2 ≤ t.numLeaves)
    (r : ℕ) (hr : 1 ≤ r) : ((characters t false).filter (fun p => p.card = r)).card =
      (t.numLeaves - r - 1).choose (r - 1) := by simpa [width] using byStates false t hn r hr

/-- If an edge-rooted binary phylogenetic tree `t` has twice as many taxa as another such
tree `u`, the number of convex characters without singleton states on `t` is the number of
unrestricted convex characters on `u`. No relationship between the two topologies is assumed.
Sources: Kelk and Stamoulis (2017), Corollary 2. -/
theorem card_noSingletons_eq_of_twice (t u : BinaryTree Unit)
    (h : t.numLeaves = 2 * u.numLeaves) : (characters t false).card = (characters u true).card := by
  rw [card_characters_noSingletons, card_characters, h]

end Phylogenetics.ConvexCharacter
