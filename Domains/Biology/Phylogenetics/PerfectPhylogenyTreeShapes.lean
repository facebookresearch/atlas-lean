/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counting tree shapes under binary perfect-phylogeny constraints

A weighted leaf permits every shape of its weight. At a fork the two child constraints are
unordered. Their overlap is the *intersection of their sets of shapes*: there need not be
a greatest common refinement to represent that intersection. For equal-sized ranked children
with an internal vertex, the earliest internal rank distinguishes one child. There is no such
rank for a pair of singleton children.

We index shapes by their number of internal vertices (one less than their leaf count).
The formulas concern unlabeled trees, not the labeled counts in the same paper.
-/

@[expose] public section

namespace Biology.Phylogenetics.PerfectPhylogeny

open Finset

/-- A binary perfect phylogeny is presented by leaves of positive sample multiplicity and
binary forks. The presentation may order siblings; both compatibility and cherry collapse allow
interchanging them.
Sources: Palacios, Bhaskar, Disanto and Rosenberg, arXiv:2108.04849, §§2.3 and 3.1. -/
inductive Phylogeny where
  | leaf (weight : ℕ+)
  | fork (left right : Phylogeny)
  deriving DecidableEq

/-- The sample size of a leaf is its positive weight; at a fork it is the sum of the two sizes.
Sources: Palacios et al., arXiv:2108.04849, §2.3. -/
def Phylogeny.weight : Phylogeny → ℕ+
  | .leaf w => w
  | .fork p q => p.weight + q.weight

/-- A set of coarsenings, including all sibling orderings: a leaf remains unchanged; a fork
can collapse to a leaf of its total weight, or retain its root and coarsen its children in either
order. Collapsing a whole subtree is accomplished by collapsing its cherries from the bottom up.
Sources: Palacios et al., arXiv:2108.04849, §3.1 (cherry-collapse refinement). -/
def Phylogeny.coarsenings : Phylogeny → Finset Phylogeny
  | .leaf w => {.leaf w}
  | .fork p q =>
    let pairs := p.coarsenings ×ˢ q.coarsenings
    insert (.leaf (p.weight + q.weight))
      (pairs.image (fun x => .fork x.1 x.2) ∪ pairs.image (fun x => .fork x.2 x.1))

/-- Cherry-collapse refinement with an adjoined bottom: bottom refines every tree, no tree
refines bottom, and a nonempty tree refines exactly its coarsenings up to sibling swaps.
Sources: Palacios et al., arXiv:2108.04849, §3.1 and Definition 1. -/
def Refines : Option Phylogeny → Option Phylogeny → Prop
  | none, _ => True
  | some _, none => False
  | some p, some q => q ∈ p.coarsenings

/-- Recursive shape records: a tip, or a root with the smaller child's number of internal nodes,
a set of rank positions, and two child shapes. The enumerators below use only canonical records:
size distinguishes unequal children; ties use increasing child order when unranked and the
earliest child rank when ranked. For the latter tie the earliest rank is implicit and omitted.
Sources: Palacios et al., arXiv:2108.04849, §§2.1 and 3; canonical representation derived here. -/
inductive Shape where
  | tip
  | root (small : ℕ) (positions : Finset ℕ) (first second : Shape)

/-- Zero encodes a tip; a root is one plus the pairing of its encoded tags and its recursively
encoded children. This is only a sorting key, not a tree count.
Sources: Encoding convention derived here for the unordered pairs of arXiv:2108.04849, §3. -/
def Shape.key : Shape → ℕ
  | .tip => 0
  | .root i s a b => Nat.pair (Nat.pair i (Encodable.encode s)) (Nat.pair a.key b.key) + 1

/-- Two shape records with the same natural-number key are equal, including their child order
and rank-position set.
Sources: Derived here from the injectivity of the pairing code used by `Shape.key`. -/
theorem Shape.key_injective : Function.Injective Shape.key := by
  intro x y
  induction x generalizing y with
  | tip => cases y <;> simp [Shape.key]
  | root i s a b iha ihb =>
    cases y with
    | tip => simp [Shape.key]
    | root j t c d =>
      intro h
      simp only [Shape.key, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
      obtain ⟨⟨rfl, rfl⟩, h₁, h₂⟩ := h
      rw [iha h₁, ihb h₂]

/-- Order records by their injective natural-number key to sort the two children of an
unranked equal-size fork.
Sources: Representation convention for Palacios et al., arXiv:2108.04849, §3.2. -/
instance : LinearOrder Shape := LinearOrder.lift' Shape.key Shape.key_injective

/-- Given two finite sets in a linear order, take the pairs with one member from each set,
putting the smaller member first and retaining an equal pair once.
Sources: Palacios et al., arXiv:2108.04849, Proposition 7; canonical ordering derived here. -/
def sortedPairs {α : Type*} [LinearOrder α] (A B : Finset α) : Finset (α × α) :=
  let D := A ×ˢ B
  D.filter (fun p => p.1 ≤ p.2) ∪
    (D.filter (fun p => ¬ p.1 ≤ p.2)).map (Equiv.prodComm α α).toEmbedding

private theorem card_sortedPairs {α : Type*} [LinearOrder α] (A B : Finset α) :
    (sortedPairs A B).card = A.card * B.card - (A ∩ B).card.choose 2 := by
  let D := A ×ˢ B
  let F := D.filter (fun p => p.1 ≤ p.2)
  let G := D.filter (fun p => ¬ p.1 ≤ p.2)
  let e := (Equiv.prodComm α α).toEmbedding
  have h : F ∩ G.map e = ((A ∩ B) ×ˢ (A ∩ B)).filter (fun p => p.1 < p.2) := by
    ext ⟨x, y⟩
    simp only [F, G, D, e, mem_inter, mem_filter, mem_product, mem_map_equiv]
    change ((x ∈ A ∧ y ∈ B) ∧ x ≤ y) ∧ ((y ∈ A ∧ x ∈ B) ∧ ¬ y ≤ x) ↔ _
    grind
  change (F ∪ G.map e).card = _
  rw [card_union, card_map, h, card_product_filter_lt]
  have hsum := D.card_filter_add_card_filter_not (fun p => p.1 ≤ p.2)
  change F.card + G.card = D.card at hsum
  rw [hsum, card_product]

/-- Embed a rank-position set and two child shapes into a root record with smaller-side index `i`.
Sources: Representation of the root decomposition of Palacios et al., arXiv:2108.04849, §3. -/
def pack (i : ℕ) : (Finset ℕ × (Shape × Shape)) ↪ Shape where
  toFun p := .root i p.1 p.2.1 p.2.2
  inj' := by rintro ⟨s, a, b⟩ ⟨t, c, d⟩ h; simpa using h

/-- For child internal-node counts `i ≤ j` and shape sets `A,B`, graft their elements in size
order when unequal, sorting unranked ties and distinguishing ranked ties by the earliest rank.
The shuffle is a subset of the available rank positions. At `i = j = 0` it is empty.
Sources: Palacios et al., arXiv:2108.04849, §3.2–3.3; tie conventions derived here. -/
def rootShapes (ranked : Bool) (i j : ℕ) (A B : Finset Shape) : Finset Shape :=
  if i = j then
    if ranked = true ∧ 0 < i then
      (((range (2 * i - 1)).powersetCard (i - 1)) ×ˢ ((A ×ˢ B) ∪ (B ×ˢ A))).map (pack i)
    else (({∅} : Finset (Finset ℕ)) ×ˢ sortedPairs A B).map (pack i)
  else
    let slots := if ranked then (range (i + j)).powersetCard i else {∅}
    (slots ×ˢ (A ×ˢ B)).map (pack i)

private theorem card_oriented (A B : Finset Shape) :
    ((A ×ˢ B) ∪ (B ×ˢ A)).card = 2 * (A.card * B.card) - (A ∩ B).card ^ 2 := by
  rw [card_union, product_inter_product, inter_comm B A]
  simp only [card_product, pow_two, mul_comm B.card A.card, two_mul]

private theorem card_root_unranked (i j : ℕ) (A B : Finset Shape) :
    (rootShapes false i j A B).card =
      if i = j then A.card * B.card - (A ∩ B).card.choose 2 else A.card * B.card := by
  by_cases h : i = j <;> simp [rootShapes, h, card_sortedPairs]

private theorem card_root_ranked (i j : ℕ) (A B : Finset Shape) :
    (rootShapes true i j A B).card =
      if i = j then
        if i = 0 then A.card * B.card - (A ∩ B).card.choose 2 else
          (2 * i - 1).choose (i - 1) * (2 * (A.card * B.card) - (A ∩ B).card ^ 2)
      else (i + j).choose i * (A.card * B.card) := by
  by_cases h : i = j
  · subst j
    cases i with
    | zero => simp [rootShapes, card_sortedPairs]
    | succ i => simp [rootShapes, -product_union, card_oriented, card_powersetCard]
  · simp [rootShapes, h, card_powersetCard]

/-- All canonical unlabeled binary shapes with `n` internal nodes (`n + 1` leaves), unranked
when `ranked = false` and ranked otherwise. Zero gives a tip. For `n + 1` internal nodes take
each root split `i ≤ n - i` and combine every pair of child shapes; in the ranked case interleave
their internal ranks, identifying exchanges of the children.
Sources: Palacios et al., arXiv:2108.04849, §2.4, equations (3)–(5). -/
def allShapes (ranked : Bool) : ℕ → Finset Shape
  | 0 => {.tip}
  | n + 1 => (univ : Finset (Fin (n / 2 + 1))).biUnion fun i =>
      rootShapes ranked i (n - i) (allShapes ranked i) (allShapes ranked (n - i))
termination_by n => n
decreasing_by all_goals have := i.isLt; omega

/-- The shapes compatible with a binary perfect phylogeny: for a leaf of weight `w`, all shapes
with `w` leaves; at a fork, graft one compatible child from each side, in the canonical order for
their sizes and with all admissible interleavings in the ranked case.
Sources: Palacios et al., arXiv:2108.04849, Definitions 5 and 8. -/
def compatibleShapes (ranked : Bool) : Phylogeny → Finset Shape
  | .leaf w => allShapes ranked (w.val - 1)
  | .fork p q =>
    let i := p.weight.val - 1
    let j := q.weight.val - 1
    if i ≤ j then rootShapes ranked i j (compatibleShapes ranked p) (compatibleShapes ranked q)
    else rootShapes ranked j i (compatibleShapes ranked q) (compatibleShapes ranked p)

private theorem sortedPairs_comm {α : Type*} [LinearOrder α] (A B : Finset α) :
    sortedPairs A B = sortedPairs B A := by
  ext ⟨x, y⟩
  simp only [sortedPairs, mem_union, mem_filter, mem_product, mem_map_equiv]
  change ((x ∈ A ∧ y ∈ B) ∧ x ≤ y ∨ (y ∈ A ∧ x ∈ B) ∧ ¬ y ≤ x) ↔
    ((x ∈ B ∧ y ∈ A) ∧ x ≤ y ∨ (y ∈ B ∧ x ∈ A) ∧ ¬ y ≤ x)
  grind

private theorem equal_root_comm (r : Bool) (i : ℕ) (A B : Finset Shape) :
    rootShapes r i i A B = rootShapes r i i B A := by
  simp only [rootShapes, ↓reduceIte]
  rw [union_comm (A ×ˢ B) (B ×ˢ A), sortedPairs_comm A B]

/-- For either ranking convention and all binary perfect phylogenies `p,q`, interchanging the
children of the root preserves the entire compatible set, not merely its cardinality.
Sources: Palacios et al., arXiv:2108.04849, §§3.1–3.3 (unordered children). -/
theorem compatibleShapes_fork_comm (r : Bool) (p q : Phylogeny) :
    compatibleShapes r (.fork p q) = compatibleShapes r (.fork q p) := by
  simp only [compatibleShapes]
  split_ifs with h₁ h₂ h₂
  · have he := le_antisymm h₁ h₂
    rw [he, equal_root_comm]
  · rfl
  · rfl
  · omega

private theorem root_tag {r i j A B t} (h : t ∈ rootShapes r i j A B) :
    ∃ s a b, t = Shape.root i s a b := by
  unfold rootShapes at h
  split at h
  · split at h <;> obtain ⟨⟨s, a, b⟩, _, rfl⟩ := mem_map.mp h <;> exact ⟨s, a, b, rfl⟩
  · obtain ⟨⟨s, a, b⟩, _, rfl⟩ := mem_map.mp h
    exact ⟨s, a, b, rfl⟩

/-- Drop the root size tags and rank interleavings, preserving each fork and giving each tip
sample weight one. For ranked shapes this is the underlying unranked perfect phylogeny.
Sources: Palacios et al., arXiv:2108.04849, Definitions 5 and 8. -/
def Shape.eraseRanks : Shape → Phylogeny
  | .tip => .leaf 1
  | .root _ _ a b => .fork a.eraseRanks b.eraseRanks

private abbrev index (p : Phylogeny) : ℕ := p.weight.val - 1

private theorem index_eq_iff {p q : Phylogeny} : index p = index q ↔ p.weight = q.weight := by
  constructor
  · intro h
    apply PNat.coe_injective
    apply Nat.pred_inj p.weight.property q.weight.property
    simpa only [Nat.pred_eq_sub_one, index] using h
  · intro h
    simp only [index, h]

private theorem index_fork (p q : Phylogeny) :
    index (.fork p q) = index p + index q + 1 := by
  have hp : 1 ≤ p.weight.val := p.weight.property
  have hq : 1 ≤ q.weight.val := q.weight.property
  change p.weight.val + q.weight.val - 1 = (p.weight.val - 1) + (q.weight.val - 1) + 1
  omega

private theorem coarsen_leaf {w : ℕ+} {t : Phylogeny} :
    .leaf w ∈ t.coarsenings ↔ w = t.weight := by
  cases t with
  | leaf u => simp [Phylogeny.coarsenings, Phylogeny.weight]
  | fork a b => simp [Phylogeny.coarsenings, Phylogeny.weight]

private theorem coarsen_fork {p q a b : Phylogeny} :
    .fork p q ∈ (Phylogeny.fork a b).coarsenings ↔
      (p ∈ a.coarsenings ∧ q ∈ b.coarsenings) ∨ (q ∈ a.coarsenings ∧ p ∈ b.coarsenings) := by
  simp [Phylogeny.coarsenings, mem_image, Prod.exists, and_assoc]

private theorem coarsen_index {t p : Phylogeny} (h : p ∈ t.coarsenings) : index p = index t := by
  induction t generalizing p with
  | leaf w => exact congrArg index (mem_singleton.mp h)
  | fork a b iha ihb =>
    cases p with
    | leaf w => exact index_eq_iff.mpr (coarsen_leaf.mp h)
    | fork p q =>
      rw [index_fork, index_fork]
      rcases coarsen_fork.mp h with ⟨hp, hq⟩ | ⟨hq, hp⟩
      · rw [iha hp, ihb hq]
      · rw [iha hq, ihb hp, Nat.add_comm (index b) (index a)]

private theorem pair_mem_sorted {α : Type*} [LinearOrder α] {A B : Finset α} {a b : α} :
    (a, b) ∈ sortedPairs A B ↔ a ≤ b ∧ ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) := by
  simp only [sortedPairs, mem_union, mem_filter, mem_product, mem_map_equiv]
  change ((a ∈ A ∧ b ∈ B) ∧ a ≤ b ∨ (b ∈ A ∧ a ∈ B) ∧ ¬ b ≤ a) ↔ _
  grind

private theorem mem_pack {i k s a b} {S : Finset (Finset ℕ)} {D : Finset (Shape × Shape)} :
    .root k s a b ∈ (S ×ˢ D).map (pack i) ↔ k = i ∧ s ∈ S ∧ (a, b) ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨u, x, y⟩, hm, he⟩ := mem_map.mp h
    change Shape.root i u x y = Shape.root k s a b at he
    cases he
    exact ⟨rfl, mem_product.mp hm⟩
  · rintro ⟨rfl, hs, hab⟩
    exact mem_map.mpr ⟨(s, a, b), mem_product.mpr ⟨hs, hab⟩, rfl⟩

-- The part of a root record that is independent of the two compatibility constraints.
private def rootFormat (r : Bool) (i j : ℕ) (s : Finset ℕ) (a b : Shape) : Prop :=
  if i = j then
    if r = true ∧ 0 < i then s ∈ (range (2 * i - 1)).powersetCard (i - 1)
    else s = ∅ ∧ a ≤ b
  else s ∈ (if r then (range (i + j)).powersetCard i else {∅})

private theorem mem_root {r i j A B k s a b} :
    Shape.root k s a b ∈ rootShapes r i j A B ↔ k = i ∧ rootFormat r i j s a b ∧
      ((a ∈ A ∧ b ∈ B) ∨ (i = j ∧ a ∈ B ∧ b ∈ A)) := by
  unfold rootShapes rootFormat
  split_ifs <;> simp_all only [mem_pack, mem_union, mem_product, mem_singleton,
    pair_mem_sorted, true_and, false_and, or_false]
  tauto

private theorem tip_not_root {r i j A B} : Shape.tip ∉ rootShapes r i j A B := by
  intro h
  obtain ⟨s, a, b, he⟩ := root_tag h
  cases he

private theorem root_view {r n k s a b} (ht : Shape.root k s a b ∈ allShapes r n) :
    ∃ i j : ℕ, i ≤ j ∧ n = i + j + 1 ∧ k = i ∧ rootFormat r i j s a b ∧
      a ∈ allShapes r i ∧ b ∈ allShapes r j := by
  cases n with
  | zero => simp [allShapes] at ht
  | succ n =>
    rw [allShapes] at ht
    obtain ⟨l, _, hm⟩ := mem_biUnion.mp ht
    obtain ⟨hk, hf, hc⟩ := mem_root.mp hm
    have hl := l.isLt
    refine ⟨l, n - l, by omega, by omega, hk, hf, ?_⟩
    rcases hc with h | ⟨he, ha, hb⟩
    · exact h
    · rw [← he] at ha ⊢
      exact ⟨ha, hb⟩

private theorem erased_index {r n t} (ht : t ∈ allShapes r n) : index t.eraseRanks = n := by
  induction t generalizing n with
  | tip =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [allShapes] at ht
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
      exact (tip_not_root hi).elim
  | root k s a b iha ihb =>
    obtain ⟨i, j, _, rfl, _, _, ha, hb⟩ := root_view ht
    exact (index_fork a.eraseRanks b.eraseRanks).trans (by rw [iha ha, ihb hb])

private theorem at_weighted_leaf {r n t} (ht : t ∈ allShapes r n) (w : ℕ+) :
    t ∈ compatibleShapes r (.leaf w) ↔ .leaf w ∈ t.eraseRanks.coarsenings := by
  change t ∈ allShapes r (index (.leaf w)) ↔ _
  rw [coarsen_leaf]
  constructor
  · intro h
    exact (index_eq_iff.mp (erased_index h)).symm
  · intro h
    have he : index (.leaf w) = index t.eraseRanks := index_eq_iff.mpr h
    rwa [he, erased_index ht]

private theorem enumeration_iff_collapse {r n t} (ht : t ∈ allShapes r n) (p : Phylogeny) :
    t ∈ compatibleShapes r p ↔ p ∈ t.eraseRanks.coarsenings := by
  induction t generalizing n p with
  | tip =>
    cases p with
    | leaf w => exact at_weighted_leaf ht w
    | fork p q =>
      simp only [compatibleShapes, Shape.eraseRanks, Phylogeny.coarsenings, mem_singleton]
      split <;> exact iff_of_false tip_not_root (by intro h; cases h)
  | root k s a b iha ihb =>
    cases p with
    | leaf w => exact at_weighted_leaf ht w
    | fork p q =>
      obtain ⟨i, j, hij, _, hk, hf, ha, hb⟩ := root_view ht
      have ia {v} (h : v ∈ a.eraseRanks.coarsenings) : index v = i :=
        (coarsen_index h).trans (erased_index ha)
      have ib {v} (h : v ∈ b.eraseRanks.coarsenings) : index v = j :=
        (coarsen_index h).trans (erased_index hb)
      have ordered (u v : Phylogeny) (h : index u ≤ index v) :
          Shape.root k s a b ∈ rootShapes r (index u) (index v)
            (compatibleShapes r u) (compatibleShapes r v) ↔
          (u ∈ a.eraseRanks.coarsenings ∧ v ∈ b.eraseRanks.coarsenings) ∨
            (v ∈ a.eraseRanks.coarsenings ∧ u ∈ b.eraseRanks.coarsenings) := by
        rw [mem_root, iha ha u, ihb hb v, iha ha v, ihb hb u]
        constructor
        · rintro ⟨_, _, h₁ | ⟨_, h₂⟩⟩
          · exact Or.inl h₁
          · exact Or.inr h₂
        · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
          · rw [ia hu, ib hv]
            exact ⟨hk, hf, Or.inl ⟨hu, hv⟩⟩
          · have hj := ib hu
            have hi := ia hv
            have he : i = j := by omega
            rw [hj.trans he.symm, hi]
            exact ⟨hk, by simpa only [← he] using hf, Or.inr ⟨rfl, hv, hu⟩⟩
      change _ ↔ Phylogeny.fork p q ∈ (Phylogeny.fork a.eraseRanks b.eraseRanks).coarsenings
      rw [coarsen_fork]
      simp only [compatibleShapes]
      split
      · exact ordered p q ‹_›
      · rename_i h
        exact (ordered q p (le_of_not_ge h)).trans or_comm

/-- For either ranking convention, a canonical tree shape `t` with `n` internal vertices
belongs to the shapes compatible with a binary perfect phylogeny `p` if and only if forgetting
its ranks and assigning every leaf weight one gives a cherry-collapse refinement of `p`.
The sizes need not be assumed equal: if `p` has other than `n+1` samples, both sides are false.
Sources: Palacios et al., arXiv:2108.04849, Definitions 5 and 8. -/
theorem mem_compatibleShapes_iff_refines {r n t} (ht : t ∈ allShapes r n) (p : Phylogeny) :
    t ∈ compatibleShapes r p ↔ Refines (some t.eraseRanks) (some p) :=
  enumeration_iff_collapse ht p

/-- Roots with distinct first supplied indices are disjoint, for arbitrary second indices,
child sets, and ranking conventions. On canonical inputs this tag is the smaller child's
internal-node count; the disjointness does not require that size convention.
Sources: Palacios et al., arXiv:2108.04849, §2.4, root decomposition by subtree size. -/
theorem disjoint_rootShapes {r s i j k l A B C D} (h : i ≠ k) :
    Disjoint (rootShapes r i j A B) (rootShapes s k l C D) := by
  apply disjoint_left.mpr
  intro t ha hb
  obtain ⟨u, a, b, hu⟩ := root_tag ha
  obtain ⟨v, c, d, hv⟩ := root_tag hb
  exact h (Shape.root.inj (hu.symm.trans hv)).1

private theorem card_all_succ (r : Bool) (n : ℕ) :
    (allShapes r (n + 1)).card = ∑ i : Fin (n / 2 + 1),
      (rootShapes r i (n - i) (allShapes r i) (allShapes r (n - i))).card := by
  rw [allShapes, card_biUnion]
  intro a _ b _ hab
  exact disjoint_rootShapes (fun he => hab (Fin.ext he))

private theorem triangle (d : ℕ) : d * d = (d + 1).choose 2 + d.choose 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    have h (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
      simpa using Nat.choose_succ_succ k 1
    have h₁ := h d
    have h₂ := h (d + 1)
    nlinarith

/-- The Wedderburn–Etherington recurrence indexed by internal nodes: for every `n ≥ 0`, sum
over the splits `0 ≤ i ≤ n/2` of the `n` non-root internal nodes. Unequal sides contribute the
product of their shape counts; equal sides of count `s` contribute `choose (s + 1) 2`.
Sources: Palacios et al., arXiv:2108.04849, §2.4, equations (4)–(5). -/
theorem wedderburnEtherington (n : ℕ) :
    (allShapes false (n + 1)).card = ∑ i : Fin (n / 2 + 1),
      if i.val = n - i then ((allShapes false i).card + 1).choose 2
      else (allShapes false i).card * (allShapes false (n - i)).card := by
  rw [card_all_succ]
  apply sum_congr rfl
  intro i _
  rw [card_root_unranked]
  split_ifs with h
  · rw [← h, inter_self, triangle]
    omega
  · rfl

/-- For every `n ≥ 0`, enumerate ranked shapes with `n+1` internal nodes by their smaller root
side `i ≤ n-i`. Unequal sides give a product times `choose n i`; on equal nontrivial sides,
fixing the first rank leaves `choose (2i-1) (i-1)` shuffles of any ordered pair. The equal
zero split contributes one, not one half.
Sources: Palacios et al., arXiv:2108.04849, §2.4, equation (3); grouped by unordered sizes here. -/
theorem rankedEnumeration (n : ℕ) :
    (allShapes true (n + 1)).card = ∑ i : Fin (n / 2 + 1),
      if i.val = n - i then
        if i.val = 0 then 1 else (2 * i.val - 1).choose (i.val - 1) * (allShapes true i).card ^ 2
      else n.choose i * ((allShapes true i).card * (allShapes true (n - i)).card) := by
  rw [card_all_succ]
  apply sum_congr rfl
  intro i _
  rw [card_root_ranked]
  have hi := i.isLt
  have hadd : i.val + (n - i.val) = n := by omega
  rw [hadd]
  split_ifs with h hz
  · rw [← h, hz, allShapes]
    simp
  · simp only [← h, inter_self, pow_two, two_mul, Nat.add_sub_cancel]
  · rfl

/-- Suppose `p` and `q` are binary perfect phylogenies and `p` has no more samples than `q`
(the children may be named in either order). Writing `A,B` for their compatible unranked shapes,
the number at their fork is `|A| |B| - choose |A ∩ B| 2` for equal sizes, and `|A| |B|` otherwise.
Sources: Palacios et al., arXiv:2108.04849, Propositions 6–7; the intersection formulation is
derived here and does not assume the existence of a meet. -/
theorem unranked_fork (p q : Phylogeny) (h : p.weight ≤ q.weight) :
    let A := compatibleShapes false p
    let B := compatibleShapes false q
    (compatibleShapes false (.fork p q)).card =
      if p.weight = q.weight then A.card * B.card - (A ∩ B).card.choose 2 else A.card * B.card := by
  have hp := p.weight.property
  have hq := q.weight.property
  change p.weight.val ≤ q.weight.val at h
  have he : p.weight.val - 1 = q.weight.val - 1 ↔ p.weight = q.weight := by
    constructor
    · intro he
      exact PNat.coe_injective (Nat.pred_inj hp hq (by simpa only [Nat.pred_eq_sub_one] using he))
    · rintro he
      rw [he]
  dsimp only
  change Finset.card (if p.weight.val - 1 ≤ q.weight.val - 1 then _ else _ : Finset Shape) = _
  simp only [Nat.sub_le_sub_right h 1, ↓reduceIte, card_root_unranked, he]

/-- Suppose `p` and `q` have positive sample sizes in nondecreasing order, with `i` and `j`
internal vertices in the respective subtrees (`weight - 1`). Let `A,B` be their respective sets
of compatible ranked shapes. For `i < j` the count is `choose (i+j) i · |A| · |B|`. For
`i = j > 0` it is `choose (2i-1) (i-1) · (2|A|·|B| - |A ∩ B|²)`: the child containing the
earliest rank takes `i-1` further rank positions. For `i = j = 0` the count is one.
Sources: Palacios et al., arXiv:2108.04849, Propositions 9–10; the singleton exception and
intersection formulation are derived here. -/
theorem ranked_fork (p q : Phylogeny) (h : p.weight ≤ q.weight) :
    let i := p.weight.val - 1
    let j := q.weight.val - 1
    let A := compatibleShapes true p
    let B := compatibleShapes true q
    (compatibleShapes true (.fork p q)).card =
      if i = j then if i = 0 then 1 else
        (2 * i - 1).choose (i - 1) * (2 * (A.card * B.card) - (A ∩ B).card ^ 2)
      else (i + j).choose i * (A.card * B.card) := by
  change p.weight.val ≤ q.weight.val at h
  dsimp only
  change Finset.card (if p.weight.val - 1 ≤ q.weight.val - 1 then _ else _ : Finset Shape) = _
  simp only [Nat.sub_le_sub_right h 1, ↓reduceIte, card_root_ranked]
  split_ifs with he hz
  · have one (t : Phylogeny) (ht : t.weight.val - 1 = 0) :
        compatibleShapes true t = {.tip} := by
      cases t with
      | leaf w =>
        change w.val - 1 = 0 at ht
        change allShapes true (w.val - 1) = _
        rw [ht, allShapes]
      | fork a b =>
        have ha : 1 ≤ a.weight.val := a.weight.property
        have hb : 1 ≤ b.weight.val := b.weight.property
        exfalso
        change a.weight.val + b.weight.val - 1 = 0 at ht
        have hh : 2 ≤ a.weight.val + b.weight.val := Nat.add_le_add ha hb
        exact (Nat.ne_of_gt (Nat.sub_pos_of_lt hh)) ht
    rw [one p hz, one q (he.symm.trans hz)]
    simp
  all_goals rfl

/-- For the cherry `(1,1)` the actual ranked compatible count is one. The equal-child expression
`choose 0 0 · R₁² / 2` in Propositions 9–10 is one half, not the actual count (`R₁ = 1`).
Sources: Palacios et al., arXiv:2108.04849, §2.4 equation (3) and §3.3 equations (8)–(9);
this counterexample to their stated range is derived here. -/
theorem singletonCherry_counterexample :
    let c := (compatibleShapes true (.fork (.leaf 1) (.leaf 1))).card
    let r := (allShapes true 0).card
    c = 1 ∧ (Nat.choose 0 0 * (r : ℚ) ^ 2 / 2 = 1 / 2) ∧
      Nat.choose 0 0 * (r : ℚ) ^ 2 / 2 ≠ c := by
  have hc := ranked_fork (.leaf 1) (.leaf 1) (le_refl _)
  change (compatibleShapes true (.fork (.leaf 1) (.leaf 1))).card = 1 at hc
  dsimp only
  rw [hc, allShapes, card_singleton]
  norm_num

private abbrev leftFive := Phylogeny.fork (.fork (.leaf 1) (.leaf 1)) (.leaf 3)
private abbrev rightFive := Phylogeny.fork (.leaf 2) (.fork (.leaf 1) (.leaf 2))
private abbrev commonFive := Phylogeny.fork (.fork (.leaf 1) (.leaf 1)) (.fork (.leaf 1) (.leaf 2))
private abbrev firstTen := Phylogeny.fork leftFive (.leaf 5)
private abbrev secondTen := Phylogeny.fork rightFive (.leaf 5)
private abbrev oneSide := Phylogeny.fork commonFive (.leaf 5)
private abbrev twoSides := Phylogeny.fork leftFive rightFive

set_option maxHeartbeats 4000000 in
-- The kernel enumerates all the sibling presentations of the two size-ten witnesses.
private theorem obstruction :
    firstTen ∈ oneSide.coarsenings ∧ secondTen ∈ oneSide.coarsenings ∧
    firstTen ∈ twoSides.coarsenings ∧ secondTen ∈ twoSides.coarsenings ∧
    ∀ z ∈ oneSide.coarsenings, z ∈ twoSides.coarsenings →
      ¬(firstTen ∈ z.coarsenings ∧ secondTen ∈ z.coarsenings) := by
  decide +kernel

/-- In the sample-size-ten cherry-collapse order, set `U=((1,1),3)`, `V=(2,(1,2))`.
The trees `P=(U,5)` and `Q=(V,5)` have no greatest common refinement, even with an adjoined
bottom: `(((1,1),(1,2)),5)` and `(U,V)` refine both, but none of their common coarsenings still
refines both `P` and `Q`.
Sources: Palacios et al., arXiv:2108.04849, §3.1, Theorem 4; the counterexample is derived here
for the cherry-collapse order defined there. -/
theorem no_meet_size_ten :
    let U := Phylogeny.fork (.fork (.leaf 1) (.leaf 1)) (.leaf 3)
    let V := Phylogeny.fork (.leaf 2) (.fork (.leaf 1) (.leaf 2))
    let P := Phylogeny.fork U (.leaf 5)
    let Q := Phylogeny.fork V (.leaf 5)
    ¬ ∃ m, Refines m (some P) ∧ Refines m (some Q) ∧
      ∀ t : Phylogeny, t.weight = 10 →
        Refines (some t) (some P) → Refines (some t) (some Q) → Refines (some t) m := by
  change ¬ ∃ m, Refines m (some firstTen) ∧ Refines m (some secondTen) ∧
    ∀ t : Phylogeny, t.weight = 10 → Refines (some t) (some firstTen) →
      Refines (some t) (some secondTen) → Refines (some t) m
  rintro ⟨m, hP, hQ, hm⟩
  obtain ⟨haP, haQ, hbP, hbQ, hn⟩ := obstruction
  have ha := hm oneSide (by decide) haP haQ
  have hb := hm twoSides (by decide) hbP hbQ
  cases m with
  | none => exact ha
  | some m => exact hn m ha hb ⟨hP, hQ⟩

end Biology.Phylogenetics.PerfectPhylogeny
