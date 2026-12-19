/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Basic
import all CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Basic

/-!
# Search trees on a path

Deleting a key from an interval leaves one interval on each nonempty side. The two directions
of the equivalence use these intervals to reconstruct a binary tree, and ordered binary
subtrees to compute the parent and depth at each key.
-/

public section

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees
open BinarySearchTree
namespace PathProof
open BinaryEdge
variable {n : ℕ}
private abbrev BT (n : ℕ) := BinaryTree (Fin n)
private abbrev InRange (a b : ℕ) (v : Fin n) := a ≤ v.val ∧ v.val < b
private abbrev RangeDesc (S : RootedTree n) (k : Fin n) (a b : ℕ) :=
  ∀ x, Descendant S k x ↔ InRange a b x
private abbrev DVert (S : RootedTree n) (k : Fin n) := {v // Descendant S k v ∧ v ≠ k}
private abbrev DGraph (S : RootedTree n) (k : Fin n) := DeletedSubtree (SimpleGraph.pathGraph n) S k

private theorem child_depth {S : RootedTree n} {p v}
    (h : Child S p v) : S.depth v = S.depth p + 1 :=
  h.2 ▸ S.parent_depth v h.1

private theorem desc_le {S : RootedTree n} {p v} (h : Descendant S p v) :
    S.depth p ≤ S.depth v := by
  induction h with
  | refl => rfl
  | tail _ hc ih => rw [child_depth hc]; omega

private theorem root_desc (S : RootedTree n) (v : Fin n) : Descendant S S.root v := by
  by_cases h : v = S.root
  · subst v; exact .refl
  · exact (root_desc S (S.parent v)).tail ⟨h, rfl⟩
termination_by S.depth v
decreasing_by have := S.parent_depth v h; omega

private theorem child_ne {S : RootedTree n} {p c} (hc : Child S p c) : c ≠ p := by
  intro h; subst c; have := child_depth hc; omega

private theorem child_strict {S : RootedTree n} {p c x} (hc : Child S p c)
    (hx : Descendant S c x) : x ≠ p := by
  intro h; subst x; have := child_depth hc; have := desc_le hx; omega

private theorem child_eq_of_desc {S : RootedTree n} {p c d} (hc : Child S p c) (hd : Child S p d)
    (h : Descendant S c d) : c = d := by
  rcases h.cases_head with eq | ⟨v, hv, h'⟩
  · exact eq
  · have := child_depth hc
    have := child_depth hd; have := child_depth hv; have := desc_le h'; omega

private def childVertex {S : RootedTree n} {r c : Fin n} (h : Child S r c) : DVert S r :=
  ⟨c, .single h, child_ne h⟩

private theorem segmentReach {P : Fin n → Prop} (x y : Subtype P) (hle : x.val ≤ y.val)
    (hP : ∀ z, x.val ≤ z → z ≤ y.val → P z) :
    ((SimpleGraph.pathGraph n).induce {v | P v}).Reachable x y := by
  by_cases h : x = y
  · subst y; exact .refl _
  have hxy : x.val ≠ y.val := fun he => h (Subtype.ext he)
  let z : Fin n := ⟨y.val.val - 1, by have := y.val.isLt; omega⟩
  have hxz : x.val ≤ z := by change x.val.val ≤ y.val.val - 1; omega
  have hzy : z ≤ y.val := by change y.val.val - 1 ≤ y.val.val; omega
  let w : Subtype P := ⟨z, hP z hxz hzy⟩
  apply (segmentReach x w hxz (fun t h₁ h₂ => hP t h₁ (le_trans h₂ hzy))).trans
  apply SimpleGraph.Adj.reachable
  change (SimpleGraph.pathGraph n).Adj z y.val
  apply SimpleGraph.pathGraph_adj.mpr; left; dsimp [z]; omega
termination_by y.val.val
decreasing_by omega

private theorem deletedReach {S : RootedTree n} {k : Fin n} {a b} (hr : RangeDesc S k a b)
    (x y : DVert S k) : (DGraph S k).Reachable x y ↔ (x.val < k ↔ y.val < k) := by
  constructor
  · intro h
    replace h := ((DGraph S k).reachable_iff_reflTransGen _ _).mp h
    induction h with
    | refl => rfl
    | @tail u v _ e ih =>
      apply ih.trans; change (SimpleGraph.pathGraph n).Adj u.val v.val at e
      have h := SimpleGraph.pathGraph_adj.mp e
      have := u.property.2; have := v.property.2; omega
  · have asc (u v : DVert S k) (hle : u.val ≤ v.val) (hs : u.val < k ↔ v.val < k) :
        (DGraph S k).Reachable u v := by
      apply segmentReach u v hle
      intro z huz hzv
      have hu := (hr _).1 u.property.1; have hv := (hr _).1 v.property.1
      have := u.property.2; have := v.property.2
      exact ⟨(hr z).2 (by unfold InRange at *; omega), by omega⟩
    intro hs; rcases le_total x.val y.val with h | h
    · exact asc x y h hs
    · exact (asc y x h hs.symm).symm

private abbrev SideLaw (S : RootedTree n) (k : Fin n) := ∀ c, Child S k c → ∀ x,
  Descendant S c x ↔ Descendant S k x ∧ x ≠ k ∧ (c < k ↔ x < k)
private abbrev Components (S : RootedTree n) (k : Fin n) :=
  ∃ e : {v // Child S k v} ≃ (DGraph S k).ConnectedComponent,
    ∀ c v, v ∈ (e c).supp ↔ Descendant S c.val v.val

private theorem law_iff_components {S : RootedTree n} {k : Fin n} {a b} (hr : RangeDesc S k a b) :
    SideLaw S k ↔ Components S k := by
  classical
  let f (c : {v // Child S k v}) := (DGraph S k).connectedComponentMk (childVertex c.property)
  have hm (c : {v // Child S k v}) (x : DVert S k) :
      x ∈ (f c).supp ↔ (c.val < k ↔ x.val < k) := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm, SimpleGraph.ConnectedComponent.eq]
    exact deletedReach hr _ _
  constructor
  · intro law
    have hf (c : {v // Child S k v}) (x : DVert S k) :
        x ∈ (f c).supp ↔ Descendant S c.val x.val := by
      rw [hm, law _ c.property]; simp [x.property.1, x.property.2]
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
    · intro c d eq; apply Subtype.ext; apply child_eq_of_desc c.property d.property
      apply (hf c (childVertex d.property)).1; rw [eq]; exact (hf d _).2 .refl
    · intro C; induction C using SimpleGraph.ConnectedComponent.ind with | _ x =>
        rcases x.property.1.cases_head with h | ⟨c, hc, hd⟩
        · exact (x.property.2 h.symm).elim
        · exact ⟨⟨c, hc⟩, ((f ⟨c, hc⟩).mem_supp_iff x |>.1 ((hf ⟨c, hc⟩ x).2 hd)).symm⟩
  · rintro ⟨e, he⟩ c hc x
    let C : {v // Child S k v} := ⟨c, hc⟩
    have eq : f C = e C := ((e C).mem_supp_iff _).1 ((he C (childVertex hc)).2 .refl)
    constructor
    · intro h
      have h₁ : Descendant S k x := .head hc h
      have h₂ := child_strict hc h
      refine ⟨h₁, h₂, (hm C ⟨x, h₁, h₂⟩).1 ?_⟩
      rw [eq]; exact (he _ _).2 h
    · rintro ⟨h₁, h₂, hs⟩; apply (he C ⟨x, h₁, h₂⟩).1; rw [← eq]; exact (hm C _).2 hs

private def Matches (S : RootedTree n) : BT n → Prop
  | .nil => True
  | .node k l r => (∀ x, Child S k x ↔ BinaryRoot l x ∨ BinaryRoot r x) ∧ Matches S l ∧ Matches S r

private theorem root_node {k v : Fin n} {l r : BT n} : BinaryRoot (.node k l r) v ↔ v = k := by
  constructor
  · rintro ⟨_, _, h⟩; cases h; rfl
  · rintro rfl; exact ⟨_, _, rfl⟩

private theorem root_nil {v : Fin n} : ¬BinaryRoot .nil v := by rintro ⟨_, _, h⟩; cases h

private theorem matches_child {S : RootedTree n} {t : BT n} (m : Matches S t) (p v : Fin n) :
    BinaryChild t p v ↔ p ∈ t ∧ Child S p v := by
  induction t with
  | nil => simp [BinaryChild]
  | node k l r hl hr =>
    obtain ⟨top, ml, mr⟩ := m
    rw [BinaryChild, hl ml, hr mr, mem_node, ← top]; grind

private theorem matches_desc {S : RootedTree n} {t : BT n} (m : Matches S t) {k : Fin n}
    (h : BinaryRoot t k) (x : Fin n) : Descendant S k x ↔ x ∈ t := by
  induction t generalizing k x with
  | nil => exact (root_nil h).elim
  | node p l r hl hr =>
    have eq := root_node.mp h; subst k; obtain ⟨e, ml, mr⟩ := m
    rw [mem_node, show Descendant S p x ↔ _ from Relation.ReflTransGen.cases_head_iff]
    constructor
    · rintro (rfl | ⟨c, hc, hx⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases (e c).mp hc with h | h
        · exact Or.inl ((hl ml h x).mp hx)
        · exact Or.inr (Or.inr ((hr mr h x).mp hx))
    · rintro (hx | rfl | hx)
      · cases l with
        | nil => exact (mem_nil.mp hx).elim
        | node k l r =>
          have h : BinaryRoot (.node k l r) k := ⟨_, _, rfl⟩
          exact .inr ⟨k, (e k).mpr (.inl h), (hl ml h x).mpr hx⟩
      · exact .inl rfl
      · cases r with
        | nil => exact (mem_nil.mp hx).elim
        | node k l r =>
          have h : BinaryRoot (.node k l r) k := ⟨_, _, rfl⟩
          exact .inr ⟨k, (e k).mpr (.inr h), (hr mr h x).mpr hx⟩

private abbrev Keys (t : BT n) (a b : ℕ) := ∀ x, x ∈ t ↔ InRange a b x

private theorem split_keys {a b : ℕ} {k : Fin n} {l r : BT n} (o : Ordered (.node k l r))
    (h : Keys (.node k l r) a b) : InRange a b k ∧ Keys l a k.val ∧ Keys r (k.val + 1) b := by
  have L := all_iff_forall_mem.mp o.2.2.1; have R := all_iff_forall_mem.mp o.2.2.2
  have hk := (h k).mp (by simp)
  refine ⟨hk, ?_, ?_⟩
  · intro x; specialize h x; rw [mem_node] at h
    specialize L x; specialize R x; unfold InRange at *; constructor
    · intro hx; have := h.mp (.inl hx); exact ⟨this.1, L hx⟩
    · intro hx; have := h.mpr (by omega); rcases this with w|w|w
      · exact w
      · subst x; omega
      · have := R w; omega
  · intro x; specialize h x; rw [mem_node] at h
    specialize L x; specialize R x; unfold InRange at *; constructor
    · intro hx; have := h.mp (.inr (.inr hx)); have := R hx; omega
    · intro hx; have := h.mpr (by omega); rcases this with w|w|w
      · have := L w; omega
      · subst x; omega
      · exact w

private theorem component_of_matches {S : RootedTree n} {t : BT n} (m : Matches S t) (o : Ordered t)
    {a b} (keys : Keys t a b) {p} (hp : p ∈ t) : Components S p := by
  induction t generalizing a b with
  | nil => exact (mem_nil.mp hp).elim
  | node k l r ihl ihr =>
    obtain ⟨hk, kl, kr⟩ := split_keys o keys
    rcases mem_node.mp hp with hp | rfl | hp
    · exact ihl m.2.1 o.1 kl hp
    · have rd : RangeDesc S p a b := fun x => (matches_desc m ⟨_, _, rfl⟩ x).trans (keys x)
      apply (law_iff_components rd).1; intro c hc x
      rcases (m.1 c).mp hc with h | h
      · rw [matches_desc m.2.1 h, kl, rd]
        have := (kl c).mp (root_mem h); unfold InRange at *; omega
      · rw [matches_desc m.2.2 h, kr, rd]
        have := (kr c).mp (root_mem h); unfold InRange at *; omega
    · exact ihr m.2.2 o.2.1 kr hp

private abbrev Classifies (S : RootedTree n) (t : BT n) := Matches S t ∧ BinaryRoot t S.root

private abbrev PathTree (n : ℕ) := Tree (SimpleGraph.pathGraph n)

-- Recursively reconstruct the tree on the specified interval. An empty interval has no root.
private theorem reconstruct (S : PathTree n) (a b : ℕ) (hb : b ≤ n)
    (anchor : a < b → ∃ k, RangeDesc S.val k a b) :
    ∃ t : BT n, Matches S.val t ∧ Ordered t ∧ Keys t a b ∧
      (∀ k, BinaryRoot t k → RangeDesc S.val k a b) := by
  classical
  by_cases hab : a < b
  · obtain ⟨k, hk⟩ := anchor hab
    have hkk := (hk k).mp .refl
    change a ≤ k.val ∧ k.val < b at hkk
    have law := (law_iff_components hk).2 (S.property.2 k)
    have leftRange {c} (hc : Child S.val k c) (hlt : c < k) : RangeDesc S.val c a k.val := by
      intro x; rw [law c hc x, hk]; unfold InRange at *; omega
    have rightRange {c} (hc : Child S.val k c) (hlt : k < c) : RangeDesc S.val c (k.val + 1) b := by
      intro x; rw [law c hc x, hk]; unfold InRange at *; omega
    have atKey (v : Fin n) (hv : InRange a b v) (hne : v ≠ k) :
        ∃ c, Child S.val k c ∧ (c < k ↔ v < k) := by
      rcases ((hk v).2 hv).cases_head with eq | ⟨c, hc, hv'⟩
      · exact (hne eq.symm).elim
      · exact ⟨c, hc, ((law c hc v).1 hv').2.2⟩
    obtain ⟨l, ml, ol, kl, hl⟩ := reconstruct S a k.val (by omega) (by
      intro h; let v : Fin n := ⟨a, by omega⟩
      obtain ⟨c, hc, hs⟩ := atKey v (by dsimp [v, InRange]; omega) (by
        intro he; have := congrArg Fin.val he; dsimp [v] at this; omega)
      exact ⟨c, leftRange hc (hs.mpr h)⟩)
    obtain ⟨r, mr, ord, kr, hr⟩ := reconstruct S (k.val + 1) b hb (by
      intro h; let v : Fin n := ⟨k.val + 1, by omega⟩
      obtain ⟨c, hc, hs⟩ := atKey v (by dsimp [v, InRange]; omega) (by
        intro he; have := congrArg Fin.val he; dsimp [v] at this; omega)
      have hn := child_ne hc; exact ⟨c, rightRange hc
          (by change (c.val < k.val ↔ k.val + 1 < k.val) at hs; omega)⟩)
    have uniq {i j : Fin n} (h₁ : Descendant S.val i j) (h₂ : Descendant S.val j i) : i = j := by
      rcases h₁.cases_head with h | ⟨c, hc, h⟩
      · exact h
      · have := child_depth hc; have := desc_le h; have := desc_le h₂; omega
    have agree {i j : Fin n} {u v : ℕ} (hi : RangeDesc S.val i u v)
        (hj : RangeDesc S.val j u v) : i = j :=
      uniq ((hi _).mpr ((hj _).mp .refl)) ((hj _).mpr ((hi _).mp .refl))
    have matchRoot (t : BT n) (u v : ℕ) (kt : Keys t u v)
        (ht : ∀ d, BinaryRoot t d → RangeDesc S.val d u v)
        (c : Fin n) (rg : RangeDesc S.val c u v) : BinaryRoot t c := by
      have mem := (kt c).mpr ((rg c).mp .refl)
      cases t with
      | nil => exact (mem_nil.mp mem).elim
      | node j l r => exact root_node.mpr (agree rg (ht j ⟨_, _, rfl⟩))
    refine ⟨.node k l r, ⟨?_, ml, mr⟩, ⟨ol, ord,?_,?_⟩, ?_, ?_⟩
    · intro c; constructor
      · intro hc; rcases lt_or_gt_of_ne (child_ne hc) with h|h
        · exact .inl (matchRoot l _ _ kl hl c (leftRange hc h))
        · exact .inr (matchRoot r _ _ kr hr c (rightRange hc h))
      · rintro (h|h)
        · have hc := (kl c).mp (root_mem h)
          obtain ⟨d, hd, hs⟩ := atKey c
              (by unfold InRange at *; omega) (by unfold InRange at *; omega)
          rwa [agree (hl c h) (leftRange hd (hs.mpr hc.2))]
        · have hc := (kr c).mp (root_mem h)
          obtain ⟨d, hd, hs⟩ := atKey c
              (by unfold InRange at *; omega) (by unfold InRange at *; omega)
          have := child_ne hd
          rwa [agree (hr c h) (rightRange hd (by unfold InRange at *; omega))]
    · exact all_iff_forall_mem.mpr fun x hx => ((kl x).mp hx).2
    · exact all_iff_forall_mem.mpr fun x hx => ((kr x).mp hx).1
    · intro x; rw [mem_node, kl, kr]; unfold InRange at *; omega
    · intro v h; obtain rfl := root_node.mp h; exact hk
  · refine ⟨.nil, trivial, trivial, ?_, fun _ h => (root_nil h).elim⟩
    intro x; rw [mem_nil]; exact ⟨False.elim, fun ⟨h₁, h₂⟩ => hab (lt_of_le_of_lt h₁ h₂)⟩
termination_by b - a
decreasing_by all_goals omega

-- An entry stores its parent and its one-based depth. Defaults are only used off the key set.
private def entry (t : BT n) (up : Fin n) (h : ℕ) (x : Fin n) : Fin n × ℕ :=
  match t with
  | .nil => (up, h)
  | .node k l r =>
    if x < k then entry l k (h + 1) x else if k < x then entry r k (h + 1) x else (up, h)

private theorem entry_root {t : BT n} {x up h} (hx : BinaryRoot t x) :
    entry t up h x = (up, h) := by
  obtain ⟨l, r, rfl⟩ := hx; simp [entry]

private theorem entry_child {t : BT n} (ord : Ordered t) {p x} (he : BinaryChild t p x) (up h) :
    entry t up h x = (p, (entry t up h p).2 + 1) := by
  induction t generalizing up h with
  | nil => exact he.elim
  | node k l r ihl ihr =>
    have L := all_iff_forall_mem.mp ord.2.2.1; have R := all_iff_forall_mem.mp ord.2.2.2
    rcases he with ⟨rfl, hx|hx⟩|hx|hx
    · have lt := L x (root_mem hx); simpa [entry, lt] using entry_root (up := p) (h := h + 1) hx
    · have lt := R x (root_mem hx)
      simpa [entry, lt, not_lt.mpr lt.le] using entry_root (up := p) (h := h + 1) hx
    · obtain ⟨hp, hv⟩ := edge_mem hx; simpa [entry, L p hp, L x hv] using ihl ord.1 hx k (h + 1)
    · obtain ⟨hp, hv⟩ := edge_mem hx; have hp' := R p hp; have hv' := R x hv
      simpa [entry, hp', hv', not_lt.mpr hp'.le, not_lt.mpr hv'.le] using ihr ord.2.1 hx k (h + 1)

private theorem root_or_parent {t : BT n} {x}
    (mem : x ∈ t) : BinaryRoot t x ∨ ∃ p, BinaryChild t p x := by
  induction t with
  | nil => exact (mem_nil.mp mem).elim
  | node k l r ihl ihr =>
    rcases mem_node.mp mem with hl | rfl | hr
    · rcases ihl hl with h|⟨p, h⟩
      · exact .inr ⟨k, .inl ⟨rfl, .inl h⟩⟩
      · exact .inr ⟨p, .inr (.inl h)⟩
    · exact .inl ⟨_, _, rfl⟩
    · rcases ihr hr with h|⟨p, h⟩
      · exact .inr ⟨k, .inl ⟨rfl, .inr h⟩⟩
      · exact .inr ⟨p, .inr (.inr h)⟩

private theorem matches_of_edge {S : RootedTree n} {t : BT n} (o : Ordered t)
    (edge : ∀ p ∈ t, ∀ x, Child S p x ↔ BinaryChild t p x) : Matches S t := by
  induction t with
  | nil => trivial
  | node k l r ihl ihr =>
    have L := all_iff_forall_mem.mp o.2.2.1; have R := all_iff_forall_mem.mp o.2.2.2
    refine ⟨?_, ihl o.1 ?_, ihr o.2.1 ?_⟩
    · intro x; rw [edge k (by simp), BinaryChild]; constructor
      · rintro (⟨_, h⟩|h|h)
        · exact h
        · exact (lt_irrefl k (L k (edge_mem h).1)).elim
        · exact (lt_irrefl k (R k (edge_mem h).1)).elim
      · exact fun h => .inl ⟨rfl, h⟩
    · intro p hp x; rw [edge p (mem_node.mpr (.inl hp)), BinaryChild]; constructor
      · rintro (⟨e, _⟩|h|h)
        · exact (ne_of_lt (L p hp) e).elim
        · exact h
        · exact (lt_asymm (L p hp) (R p (edge_mem h).1)).elim
      · exact fun h => .inr (.inl h)
    · intro p hp x; rw [edge p (mem_node.mpr (.inr (.inr hp))), BinaryChild]; constructor
      · rintro (⟨e, _⟩|h|h)
        · exact (ne_of_gt (R p hp) e).elim
        · exact (lt_asymm (R p hp) (L p (edge_mem h).1)).elim
        · exact h
      · exact fun h => .inr (.inr h)

private theorem full_keys (B : AccessModel.Tree n) : Keys B.tree 0 n :=
  fun x => ⟨fun _ => ⟨Nat.zero_le _, x.isLt⟩, fun _ => B.full x⟩

private theorem forward (B : AccessModel.Tree n) : ∃ S : PathTree n, Classifies S.val B.tree := by
  have nonempty : ∃ r, BinaryRoot B.tree r := by
    have h := B.full ⟨0, B.positive⟩
    cases heq : B.tree with
    | nil => rw [heq] at h; exact (mem_nil.mp h).elim
    | node k l r => exact ⟨k, _, _, rfl⟩
  obtain ⟨r, hr⟩ := nonempty
  let f := entry B.tree r 1
  have er : f r = (r, 1) := entry_root hr
  have ec {p x} (hc : BinaryChild B.tree p x) : f x = (p,
      (f p).2 + 1) := entry_child B.ordered hc _ _
  let S : RootedTree n :=
    { root := r, parent := fun x => (f x).1, depth := fun x => (f x).2,
      root_parent := congrArg Prod.fst er, root_depth := congrArg Prod.snd er,
      parent_depth := by
        intro x hn; rcases root_or_parent (B.full x) with hx|⟨p, hp⟩
        · exact (hn (root_unique hx hr)).elim
        · rw [ec hp] }
  have edge (p x : Fin n) : Child S p x ↔ BinaryChild B.tree p x := by
    constructor
    · intro hc; rcases root_or_parent (B.full x) with hx|⟨q, hq⟩
      · exact (hc.1 (root_unique hx hr)).elim
      · have eq := hc.2; change (f x).1 = p at eq; rw [ec hq] at eq; subst p; exact hq
    · intro hx; have eq := ec hx; refine ⟨?_, congrArg Prod.fst eq⟩
      intro he; change x = r at he; subst x; rw [er] at eq
      have ep : p = r := (Prod.mk.inj eq).1.symm
      subst p; rw [er] at eq; exact (by decide : (1 : ℕ) ≠ 1 + 1) (Prod.mk.inj eq).2
  have mt := matches_of_edge B.ordered (fun p _ x => edge p x)
  exact ⟨⟨S, SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt B.positive),
    fun p => component_of_matches mt B.ordered (full_keys B) (B.full p)⟩, mt, hr⟩

private theorem desc_antisymm {S : RootedTree n} {i j} (h : Descendant S i j)
    (h' : Descendant S j i) : i = j := by
  rcases h.cases_head with e|⟨c, hc, hc'⟩
  · exact e
  · have := desc_le h'; have := desc_le hc'; have := child_depth hc; omega

private theorem backward (S : PathTree n) : ∃ B : AccessModel.Tree n, Classifies S.val B.tree := by
  have rootRange : RangeDesc S.val S.val.root 0 n := fun x =>
    ⟨fun _ => ⟨Nat.zero_le _, x.isLt⟩, fun _ => root_desc _ _⟩
  obtain ⟨t, m, o, keys, ranges⟩ := reconstruct S 0 n le_rfl (fun _ => ⟨_, rootRange⟩)
  have full (x) := (keys x).mpr ⟨Nat.zero_le _, x.isLt⟩
  refine ⟨⟨t, by have := S.val.root.isLt; omega, o, full⟩, m,?_⟩
  have hr := full S.val.root
  cases t with
  | nil => exact (mem_nil.mp hr).elim
  | node k l r =>
    apply root_node.mpr; apply desc_antisymm (root_desc _ _)
    exact (ranges _ ⟨_, _, rfl⟩ _).mpr ⟨Nat.zero_le _, S.val.root.isLt⟩

-- Agreement of the root and child relation determines every field, including depth.
private theorem rooted_ext {S T : RootedTree n} (root : S.root = T.root)
    (edge : ∀ p v, Child S p v ↔ Child T p v) : S = T := by
  have par (v) : S.parent v = T.parent v := by
    by_cases h : v = S.root
    · subst v; rw [S.root_parent, root, T.root_parent]
    · exact ((edge _ v).mp ⟨h, rfl⟩).2.symm
  have dep (v) : S.depth v = T.depth v := by
    induction v using (measure S.depth).wf.induction with
    | _ v ih =>
      by_cases h : v = S.root
      · subst v; rw [S.root_depth, root, T.root_depth]
      · have d := S.parent_depth v h; rw [d, T.parent_depth v (by rwa [← root]), ← par v]
        exact congrArg (· + 1) (ih (S.parent v) (show S.depth (S.parent v) < S.depth v by omega))
  cases S; cases T; congr <;> first | exact funext par | exact funext dep

private theorem right_unique {S T : PathTree n} {B : AccessModel.Tree n}
    (h : Classifies S.val B.tree)
    (g : Classifies T.val B.tree) : S = T := by
  apply Subtype.ext; apply rooted_ext (root_unique h.2 g.2); intro p v
  have hs := matches_child h.1 p v; have ht := matches_child g.1 p v
  simpa only [B.full p, true_and] using hs.symm.trans ht

private theorem eq_of_keys {S : RootedTree n} {s t : BT n} (m : Matches S s) (m' : Matches S t)
    (o : Ordered s) (o' : Ordered t) {a b} (ks : Keys s a b) (kt : Keys t a b) : s = t := by
  induction s generalizing t a b with
  | nil =>
    cases t with
    | nil => rfl
    | node k l r => exact (mem_nil.mp ((ks k).mpr ((kt k).mp (by simp)))).elim
  | node k l r ihl ihr =>
    cases t with
    | nil => exact (mem_nil.mp ((kt k).mpr ((ks k).mp (by simp)))).elim
    | node j l' r' =>
      have H (v) := (ks v).trans (kt v).symm
      have eq : k = j := desc_antisymm ((matches_desc m ⟨_, _, rfl⟩ j).mpr ((H j).mpr (by simp)))
        ((matches_desc m' ⟨_, _, rfl⟩ k).mpr ((H k).mp (by simp)))
      subst j; obtain ⟨_, kl, kr⟩ := split_keys o ks; obtain ⟨_, kl', kr'⟩ := split_keys o' kt
      rw [ihl m.2.1 m'.2.1 o.1 o'.1 kl kl', ihr m.2.2 m'.2.2 o.2.1 o'.2.1 kr kr']

private theorem left_unique {S : PathTree n} {A B : AccessModel.Tree n}
    (h : Classifies S.val A.tree)
    (g : Classifies S.val B.tree) : A = B := by
  have eq := eq_of_keys h.1 g.1 A.ordered B.ordered (full_keys A) (full_keys B)
  cases A; cases B; congr

end PathProof
open PathProof

/-- **Search trees on a path correspond to binary search trees on all its keys.** The equivalence
uses the path's natural order on `Fin n`. Every key occurs, but a node need not have two
nonempty children. Root labels and child edges agree; both types are empty when `n = 0`.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the path case of the general search-tree model. -/
noncomputable def pathEquiv (n : ℕ) : AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n) where
  toFun B := (forward B).choose
  invFun S := (backward S).choose
  left_inv B := left_unique (backward (forward B).choose).choose_spec (forward B).choose_spec
  right_inv S := right_unique (forward (backward S).choose).choose_spec (backward S).choose_spec

/-- **The path equivalence preserves the root label.** The root of the path search tree
is the key at the root of the original binary tree.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the labeled binary specialization. -/
theorem pathEquiv_root {n : ℕ} (S : AccessModel.Tree n) :
    BinaryRoot S.tree ((pathEquiv n) S).val.root :=
  (forward S).choose_spec.2

/-- **The path equivalence preserves child edges.** The second key is a search-tree child
of the first exactly when it is its left or right child in the binary representation.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the labeled binary specialization. -/
theorem pathEquiv_child {n : ℕ} (S : AccessModel.Tree n) (p v : Fin n) :
    Child ((pathEquiv n) S).val p v ↔ BinaryChild S.tree p v := by
  change Child (forward S).choose.val p v ↔ _
  simpa only [S.full p, true_and] using (matches_child (forward S).choose_spec.1 p v).symm


end Cslib.Algorithms.Lean.SearchTreesOnTrees
