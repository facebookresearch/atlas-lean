/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Group
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reconstruction from the multiset of open neighborhoods

The vertex labels inside each neighborhood are retained, but its owner is forgotten.
Repeated rows retain their multiplicity. For loopless graphs, twists must satisfy a
separate nonadjacency condition. Independent relabelings of the two adjacency indices
connect this reconstruction problem to cancellation of finite direct products.
-/
namespace SimpleGraph.NeighborhoodReconstruction
open Finset Equiv
variable {V W U : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- **Open-neighborhood multiset.** The multiset has one entry per vertex, including an
empty entry for each isolate. Each entry is the actual set of neighboring vertices, not
its cardinality or the isomorphism type of its induced graph.

Source: R. H. Hammack and C. Mullican, [*Neighborhood reconstruction and cancellation of graphs*, §2, pp. 2–3](https://arxiv.org/pdf/1612.02717v1#page=2). -/
@[expose] public def deck [Fintype V] : Multiset (Set V) := univ.val.map G.neighborSet

/-- **Two-fold isomorphism condition.** Two vertex bijections can act independently on
the two ends of adjacency. Taking the same bijection on both sides recovers ordinary
graph isomorphism. Swapping the two bijections also preserves the condition.

Source: Hammack and Mullican, [§4, p. 8](https://arxiv.org/pdf/1612.02717v1#page=8), for two-fold automorphisms; here the graphs may have different vertex types. -/
@[expose] public def TwoFold (p q : V ≃ W) : Prop := ∀ x y, G.Adj x y ↔ H.Adj (p x) (q y)

/-- **Anti-automorphism of a graph.** A permutation and its inverse act as a two-fold
automorphism. This describes symmetry of the twisted relation; an additional condition
is necessary to make it loopless.

Source: Hammack and Mullican, [§2, p. 3 and footnote 1, p. 4](https://arxiv.org/pdf/1612.02717v1#page=3), distinguishing their convention from the admissible maps of Aigner and Triesch. -/
@[expose] public def Anti (p : Perm V) : Prop := TwoFold G G p p.symm

/-- **Admissible anti-automorphism.** In addition to symmetry, no vertex may be adjacent
to its image. This is exactly the no-loop requirement for a twist of a simple graph.

Source: Hammack and Mullican, [§2, Proposition 1, footnote 1, p. 4](https://arxiv.org/pdf/1612.02717v1#page=4), crediting Aigner and Triesch for the loopless setting. -/
public abbrev Admissible := {p : Perm V // Anti G p ∧ ∀ x, ¬G.Adj x (p x)}

/-- **Loopless neighborhood twist.** Keep the first endpoint of each original arc and
apply the permutation to the second. Admissibility ensures this really is a simple graph.

Source: Hammack and Mullican, [§2, definition of $G^\alpha$ and (1), p. 3](https://arxiv.org/pdf/1612.02717v1#page=3). -/
@[expose] public def twist (a : Admissible G) : SimpleGraph V where
  Adj x y := G.Adj x (a.val.symm y)
  symm := ⟨fun x y h => by simpa using (a.prop.1 (a.val.symm y) x).mp h.symm⟩
  loopless := ⟨fun x h => a.prop.2 (a.val.symm x) (by simpa using h.symm)⟩

private lemma tf_flip {p q : V ≃ W} (h : TwoFold G H p q) : TwoFold G H q p := fun x y =>
  (G.adj_comm x y).trans ((h y x).trans (H.adj_comm _ _))
private lemma rows_twist (a : Admissible G) (x : V) :
    (twist G a).neighborSet (a.val x) = G.neighborSet x := by
  ext y; exact (a.prop.1 x y).symm
private def trivialTwist : Admissible G :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun x => G.loopless.irrefl x⟩

private lemma count_rows [Fintype V] {B : Type*} [DecidableEq B] (f : V → B) (b : B) :
    (univ.val.map f).count b = Fintype.card {v // f v = b} := by
  rw [Multiset.count_map, Fintype.card_subtype]; change (univ.filter (fun v => b = f v)).card = _
  simp only [eq_comm]
private lemma match_rows [Fintype V] {B : Type*} (f g : V → B) :
    univ.val.map f = univ.val.map g ↔ ∃ a : Perm V, ∀ x, g (a x) = f x := by
  classical
  constructor
  · intro h; have eq (b : B) : Fintype.card {v // f v = b} = Fintype.card {v // g v = b} := by
      exact (count_rows f b).symm.trans ((congrArg (Multiset.count b) h).trans (count_rows g b))
    let e (b : B) := Fintype.equivOfCardEq (eq b)
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  · rintro ⟨a, h⟩; apply Multiset.ext.mpr; intro b
    have e : {v // f v = b} ≃ {v // g v = b} := Equiv.subtypeEquiv a (fun x => by rw [h])
    rw [count_rows, count_rows, Fintype.card_congr e]

private abbrev Owners (J : SimpleGraph V) :=
  {p : Perm V // ∀ x, J.neighborSet (p x) = G.neighborSet x}
private lemma of_rows (J : SimpleGraph V) (a : Owners G J) :
    ∃ b : Admissible G, b.val = a.val ∧ twist G b = J := by
  have eq (u v : V) : G.Adj u v ↔ J.Adj (a.val u) v := Set.ext_iff.mp (a.prop u).symm v
  have back (u v : V) : J.Adj u v ↔ G.Adj u (a.val.symm v) := by
    rw [J.adj_comm u v, G.adj_comm u (a.val.symm v)]; simpa using (eq (a.val.symm v) u).symm
  let b : Admissible G := ⟨a.val, fun u v => (eq u v).trans (back ..),
    fun u e => J.loopless.irrefl _ ((eq u (a.val u)).mp e)⟩
  exact ⟨b, rfl, by ext u v; exact (back u v).symm⟩

/-- **All labeled reconstructions from the neighborhood multiset.** On the same finite
vertex set, two simple graphs have literally equal multisets of open neighborhoods if
and only if the second graph is an admissible twist of the first. The witness permutes
owners of equal neighborhood entries, not the elements inside those entries.

Source: Aigner and Triesch, *Realizability and uniqueness in graphs* (1994), as credited by Hammack and Mullican, [§2, Proposition 1 and footnote 1, p. 4](https://arxiv.org/pdf/1612.02717v1#page=4), for the loopless admissible-map criterion. -/
public theorem deck_eq_iff [Fintype V] (K : SimpleGraph V) :
    deck G = deck K ↔ ∃ a : Admissible G, K = twist G a := by
  rw [deck, deck, match_rows]; constructor
  · rintro ⟨p, row⟩; obtain ⟨a, _, eq⟩ := of_rows G K ⟨p, row⟩; exact ⟨a, eq.symm⟩
  · rintro ⟨a, rfl⟩; exact ⟨a.val, rows_twist G a⟩

/-- **Two-fold automorphism group.** Pairs preserving adjacency under independent endpoint
permutations form a subgroup of the product of the two permutation groups. The diagonal
pairs are the ordinary automorphisms, while $(a,a^{-1})$ detects an anti-automorphism.

Source: Hammack and Mullican, [§4, p. 8](https://arxiv.org/pdf/1612.02717v1#page=8). -/
@[expose] public def twoFoldGroup : Subgroup (Perm V × Perm V) where
  carrier := {z | TwoFold G G z.1 z.2}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {a b} ha hb := fun x y => (hb x y).trans (ha _ _)
  inv_mem' {a} ha := fun x y => by simpa using (ha (a.1.symm x) (a.2.symm y)).symm

/-- **Orbit test for isomorphism of twists.** Two admissible twists by $a,b$ give
isomorphic graphs exactly when a two-fold automorphism $(p,q)$ satisfies $pa=bq$.
This distinguishes labeled equality of neighborhood multisets from ordinary isomorphism
of the reconstructions.

Source: Hammack and Mullican, [§4, Proposition 3, p. 9](https://arxiv.org/pdf/1612.02717v1#page=9). -/
public theorem twist_iso_iff (a b : Admissible G) : Nonempty (twist G a ≃g twist G b) ↔
    ∃ z : twoFoldGroup G, z.val.1 * a.val = b.val * z.val.2 := by
  constructor
  · rintro ⟨f⟩; let p := f.toEquiv; let q := b.val⁻¹ * p * a.val
    have pair : TwoFold G G p q := by
      intro x y; have e := f.map_adj_iff (v := x) (w := a.val y)
      change G.Adj (p x) (b.val.symm (p (a.val y))) ↔ G.Adj x (a.val.symm (a.val y)) at e
      change G.Adj x y ↔ G.Adj (p x) (b.val.symm (p (a.val y)))
      simpa only [Equiv.symm_apply_apply] using e.symm
    exact ⟨⟨(p, q), pair⟩, by change p * a.val = b.val * (b.val⁻¹ * p * a.val); group⟩
  · rintro ⟨⟨⟨p, q⟩, hz⟩, eq⟩; have pair : TwoFold G G p q := hz
    change p * a.val = b.val * q at eq
    have trans (y : V) : q (a.val.symm y) = b.val.symm (p y) := by
      apply b.val.injective; simpa using (Equiv.congr_fun eq (a.val.symm y)).symm
    refine ⟨{toEquiv := p, map_rel_iff' := ?_}⟩; intro x y
    change G.Adj (p x) (b.val.symm (p y)) ↔ G.Adj x (a.val.symm y)
    rw [← trans]; exact (pair ..).symm

private lemma anti_powers (p : Perm V) (a : Anti G p) (k : ℕ) :
    TwoFold G G (p ^ k) ((p ^ k).symm) := by
  have h := (twoFoldGroup G).pow_mem (x := (p, p⁻¹)) a k
  change TwoFold G G ((p, p⁻¹) ^ k).1 ((p, p⁻¹) ^ k).2 at h
  change TwoFold G G (p ^ k) (p ^ k)⁻¹
  change TwoFold G G (p ^ k) (p⁻¹ ^ k) at h; rwa [inv_pow] at h

/-- **Odd-order anti-automorphisms do not give new isomorphism types.** For an admissible
permutation of odd order, the original graph is isomorphic
to its twist. This is an isomorphism, not labeled equality.

Source: Hammack and Mullican, [§4, Proposition 4, p. 9](https://arxiv.org/pdf/1612.02717v1#page=9). -/
public theorem odd_order_iso (a : Admissible G) (odd : Odd (orderOf a.val)) :
    Nonempty (G ≃g twist G a) := by
  obtain ⟨k, eq⟩ := odd
  let q := a.val ^ (k + 1); have root : q * q = a.val := by
    change a.val ^ (k + 1) * a.val ^ (k + 1) = a.val
    rw [← pow_add, show k + 1 + (k + 1) = orderOf a.val + 1 by omega,
      pow_succ, pow_orderOf_eq_one, one_mul]
  have e : twist G (trivialTwist G) = G := by ext; rfl
  suffices Nonempty (twist G (trivialTwist G) ≃g twist G a) by simpa only [e] using this
  apply (twist_iso_iff ..).mpr
  refine ⟨⟨(q, q⁻¹), anti_powers G a.val a.prop.1 (k + 1)⟩, ?_⟩
  change q * 1 = a.val * q⁻¹; rw [← root]; group

/-- **Absence of involutions implies neighborhood reconstructibility.** If the only
permutation preserving adjacency and squaring to the identity is the identity, every
finite simple graph with the same labeled open-neighborhood multiset is isomorphic to
$G$. No hypothesis about twin vertices is needed.

Source: Hammack and Mullican, [§4, Corollary 4, p. 9](https://arxiv.org/pdf/1612.02717v1#page=9), specialized to loopless graphs. -/
public theorem reconstructible_of_no_involution [Fintype V]
    (no : ∀ p : Perm V, TwoFold G G p p → p * p = 1 → p = 1)
    (K : SimpleGraph V) (same : deck G = deck K) : Nonempty (G ≃g K) := by
  classical
  obtain ⟨a, rfl⟩ := (deck_eq_iff G K).mp same
  apply odd_order_iso; by_contra bad; have even := Nat.not_odd_iff_even.mp bad
  obtain ⟨k, eq⟩ := even; have pos := orderOf_pos a.val
  let p := a.val ^ k
  have sq : p * p = 1 := by
    change a.val ^ k * a.val ^ k = 1; rw [← pow_add, ← eq, pow_orderOf_eq_one]
  have inv : p⁻¹ = p := inv_eq_of_mul_eq_one_left sq
  have pair := anti_powers G a.val a.prop.1 k; change TwoFold G G p p⁻¹ at pair; rw [inv] at pair
  have eq1 := no p pair sq; have dvd := orderOf_dvd_of_pow_eq_one eq1
  have small : k < orderOf a.val := by omega
  exact (Nat.not_dvd_of_pos_of_lt (by omega) small) dvd

/-- **Strong reconstruction and indistinguishable neighborhood owners.** The twist by
$a$ is literally equal to $G$ iff each $x$ and $a(x)$ have identical open neighborhoods.
Thus the only ambiguity in assigning the rows of a *fixed* realization is permutation
inside the classes of vertices with equal open neighborhoods.

Source: Hammack and Mullican, [§2, Corollary 2 and discussion, p. 5](https://arxiv.org/pdf/1612.02717v1#page=5). -/
public theorem twist_eq_self_iff (a : Admissible G) :
    twist G a = G ↔ ∀ x, G.neighborSet (a.val x) = G.neighborSet x := by
  constructor
  · intro eq x; simpa only [eq] using rows_twist G a x
  · intro twin; ext x y; change G.Adj x (a.val.symm y) ↔ G.Adj x y
    have h := Set.ext_iff.mp (twin (a.val.symm y)) x
    change G.Adj (a.val (a.val.symm y)) x ↔ G.Adj (a.val.symm y) x at h
    rw [Equiv.apply_symm_apply] at h; exact (G.adj_comm ..).trans (h.symm.trans (G.adj_comm ..))

private def sameLayer {V : Type*} : V ⊕ V → Bool := Sum.elim (fun _ => false) (fun _ => true)
private def lifted {p q : V ≃ W} (h : TwoFold G H p q) :
    G.bipartiteDoubleCover ≃g H.bipartiteDoubleCover where
  toEquiv := Equiv.sumCongr p q
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · rfl
    · exact (h x y).symm
    · exact (tf_flip G H h x y).symm
    · rfl

private noncomputable def sides {X Y : Type*} (f : X ⊕ X ≃ Y ⊕ Y)
    (layer : ∀ x, sameLayer (f x) = sameLayer x) : (X ≃ Y) × (X ≃ Y) := by
  let left (x : X) : Y := Sum.elim id id (f (.inl x))
  let right (x : X) : Y := Sum.elim id id (f (.inr x))
  have l (x : X) : f (.inl x) = .inl (left x) := by
    have side := layer (.inl x); cases e : f (.inl x) <;> simp_all [left, sameLayer]
  have r (x : X) : f (.inr x) = .inr (right x) := by
    have side := layer (.inr x); cases e : f (.inr x) <;> simp_all [right, sameLayer]
  let pl : X ≃ Y := Equiv.ofBijective left ⟨fun _ _ e =>
     Sum.inl.inj (f.injective ((l _).trans ((congrArg Sum.inl e).trans (l _).symm))), by
    intro y; obtain ⟨x | x, h⟩ := f.surjective (.inl y)
    · exact ⟨x, Sum.inl.inj ((l _).symm.trans h)⟩
    · rw [r x] at h; contradiction⟩
  let pr : X ≃ Y := Equiv.ofBijective right ⟨fun _ _ e =>
     Sum.inr.inj (f.injective ((r _).trans ((congrArg Sum.inr e).trans (r _).symm))), by
    intro y; obtain ⟨x | x, h⟩ := f.surjective (.inr y)
    · rw [l x] at h; contradiction
    · exact ⟨x, Sum.inr.inj ((r _).symm.trans h)⟩⟩
  exact (pl, pr)

private lemma extract {f : G.bipartiteDoubleCover ≃g H.bipartiteDoubleCover}
    (layer : ∀ x, sameLayer (f x) = sameLayer x) :
    ∃ p q : V ≃ W, TwoFold G H p q := by
  classical
  let e := sides f.toEquiv layer; refine ⟨e.1, e.2, ?_⟩
  intro x y; have h := f.map_adj_iff (v := .inl x) (w := .inr y)
  have lx := layer (.inl x); have ry := layer (.inr y)
  change G.Adj x y ↔ H.Adj (Sum.elim id id (f (.inl x))) (Sum.elim id id (f (.inr y)))
  cases l : f (.inl x) <;> cases r : f (.inr y) <;> simp_all [sameLayer, bipartiteDoubleCover]

/-- **Layer-preserving isomorphisms of bipartite double covers.** Two graphs are
two-fold isomorphic exactly when their bipartite double covers have an
isomorphism taking the left copy to the left copy and the right copy to the right one.
No finiteness or connectivity is required for this version.

Source: Hammack and Mullican, [§3, proof of Proposition 2, pp. 6–7](https://arxiv.org/pdf/1612.02717v1#page=6), for independent bijections on the two layers. -/
public theorem colored_cover_iff : (∃ p q : V ≃ W, TwoFold G H p q) ↔
    ∃ f : G.bipartiteDoubleCover ≃g H.bipartiteDoubleCover, ∀ x, (f x).isLeft = x.isLeft := by
  constructor
  · rintro ⟨p, q, h⟩; refine ⟨lifted G H h, ?_⟩; rintro (x | x) <;> rfl
  · rintro ⟨f, layer⟩; apply extract G H (f := f); intro x; specialize layer x
    cases e : f x <;> cases x <;> simp_all [sameLayer]

/-- **Two-fold isomorphism as a relabeled twist.** The target graph is isomorphic to a
loopless twist of $G$ if and only if it is two-fold isomorphic to $G$. The two bijections
may be between unrelated vertex types.

Source: Hammack and Mullican, [§3, proof of Proposition 2, pp. 6–7](https://arxiv.org/pdf/1612.02717v1#page=6). -/
public theorem twoFold_iff_twist : (∃ p q : V ≃ W, TwoFold G H p q) ↔
    ∃ a : Admissible G, Nonempty (twist G a ≃g H) := by
  constructor
  · rintro ⟨p, q, h⟩; let α := q.trans p.symm
    have eq (x y) : G.Adj x (α.symm y) ↔ H.Adj (p x) (p y) := by simpa [α] using h x (q.symm (p y))
    have anti : Anti G α := by
      intro x y; rw [eq]; simpa [α] using tf_flip G H h x y
    have ok : ∀ x, ¬G.Adj x (α x) := by
      intro x edge; have := (tf_flip G H h x (α x)).mp edge; simp [α] at this
    exact ⟨⟨α, anti, ok⟩, ⟨{toEquiv := p, map_rel_iff' := fun {x y} => (eq x y).symm}⟩⟩
  · rintro ⟨a, ⟨f⟩⟩; refine ⟨f.toEquiv, a.val.trans f.toEquiv, fun x y => ?_⟩
    have eq := f.map_adj_iff (v := x) (w := a.val y)
    change H.Adj (f x) (f (a.val y)) ↔ G.Adj x (a.val.symm (a.val y)) at eq; simpa using eq.symm

-- Write the categorical product as the intersection of the two pulled-back edge relations.
-- No new product constructor or second article is needed.
local notation:70 G:70 " ×ᵍ " K:71 => (SimpleGraph.comap Prod.fst G ⊓ SimpleGraph.comap Prod.snd K)

-- A finite diagram has one variable per tested vertex in each layer. Its atomic tests
-- are equality inside a layer and adjacency across layers. Every atom factors over ×.
private abbrev Atom (X : Type*) := Fin 3 × (X × X)
private abbrev Maps (X Y : Type*) := (X → Y) × (X → Y)
private def holds {X : Type*} (G : SimpleGraph V) (m : Maps X V) (a : Atom X) :=
  if a.1 = 0 then m.1 a.2.1 = m.1 a.2.2
  else if a.1 = 1 then m.2 a.2.1 = m.2 a.2.2
  else G.Adj (m.1 a.2.1) (m.2 a.2.2)
open scoped Classical in
private noncomputable def solutions {X : Type*} [Fintype X] [Fintype V] (S N : Finset (Atom X)) :
    Finset (Maps X V) :=
  univ.filter (fun m => (∀ a ∈ S, holds G m a) ∧ ∀ a ∈ N, ¬holds G m a)
private lemma solution_mem {X : Type*} [Fintype X] [Fintype V] (m : Maps X V)
    (S N : Finset (Atom X)) :
    m ∈ solutions G S N ↔ (∀ a ∈ S, holds G m a) ∧ ∀ a ∈ N, ¬holds G m a := by
  classical simp [solutions]
private lemma atom_iso {X : Type*} (f : G ≃g H) (m : Maps X V) (a : Atom X) :
    holds H (f ∘ m.1, f ∘ m.2) a ↔ holds G m a := by
  unfold holds; split_ifs <;> simp [f.injective.eq_iff, f.map_adj_iff]
private lemma iso_counts {X : Type*} [Fintype X] [Fintype V] [Fintype W]
    (f : G ≃g H) (S N : Finset (Atom X)) : (solutions G S N).card = (solutions H S N).card := by
  classical
  let e : Maps X V ≃ Maps X W :=
    Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl X) f.toEquiv)
      (Equiv.arrowCongr (Equiv.refl X) f.toEquiv)
  apply Finset.card_equiv e; intro m; rw [solution_mem, solution_mem]
  change _ ↔ (∀ a ∈ S, holds H (f ∘ m.1, f ∘ m.2) a) ∧ ∀ a ∈ N, ¬holds H (f ∘ m.1, f ∘ m.2) a
  simp only [atom_iso]

private def splitMaps {X : Type*} : Maps X (V × U) ≃ Maps X V × Maps X U where
  toFun m := ((Prod.fst ∘ m.1, Prod.fst ∘ m.2), (Prod.snd ∘ m.1, Prod.snd ∘ m.2))
  invFun m := (fun x => (m.1.1 x, m.2.1 x), fun x => (m.1.2 x, m.2.2 x))
  left_inv _ := rfl
  right_inv _ := rfl
private lemma split_holds {X : Type*} (K : SimpleGraph U) (m : Maps X (V × U)) (a : Atom X) :
    holds ((G ×ᵍ K)) m a ↔ holds G (splitMaps m).1 a ∧ holds K (splitMaps m).2 a := by
  unfold holds; split_ifs <;> simp [splitMaps, inf_adj, comap_adj, Prod.ext_iff]
private lemma product_count {X : Type*} [Fintype X] [Fintype V] [Fintype U]
    (K : SimpleGraph U) (S : Finset (Atom X)) :
    (solutions ((G ×ᵍ K)) S ∅).card = (solutions G S ∅).card * (solutions K S ∅).card := by
  classical
  rw [← card_product]; apply Finset.card_equiv splitMaps; intro m
  simp only [mem_product, solution_mem, notMem_empty, false_implies, split_holds, forall_and]
  tauto
private lemma solutions_pos {X : Type*} [Fintype X] [Fintype U]
    (K : SimpleGraph U) {a b} (edge : K.Adj a b) (S : Finset (Atom X)) :
    0 < (solutions K S ∅).card := by
  apply card_pos.mpr; refine ⟨(fun _ => a, fun _ => b), (solution_mem ..).mpr ⟨?_, by simp⟩⟩
  intro z _; unfold holds; split_ifs <;> simp_all

-- Impose negative tests one at a time by subtracting the count with that test positive.
private lemma split_counts {X : Type*} [Fintype X] [Fintype V] (S N : Finset (Atom X))
    (a : Atom X) [DecidableEq (Atom X)] :
    (solutions G (insert a S) N).card + (solutions G S (insert a N)).card =
      (solutions G S N).card := by
  classical
  let old := solutions G S N
  have yes : solutions G (insert a S) N = old.filter (fun m => holds G m a) := by
    ext; simp [old, solution_mem]; tauto
  have no : solutions G S (insert a N) = old.filter (fun m => ¬holds G m a) := by
    ext; simp [old, solution_mem]; tauto
  rw [yes, no, card_filter_add_card_filter_not]
private lemma transfer_counts {X : Type*} [Fintype X] [Fintype V] [Fintype W]
    (pos : ∀ S : Finset (Atom X), (solutions G S ∅).card = (solutions H S ∅).card)
    (S N : Finset (Atom X)) :
    (solutions G S N).card = (solutions H S N).card := by
  classical
  induction N using Finset.induction_on generalizing S with
  | empty => exact pos S
  | insert a N _ ih =>
    have g := split_counts G S N a; have h := split_counts H S N a
    rw [ih (insert a S), ih S] at g; omega

/-- **Recovering two-fold isomorphism from an uncolored product.** If products with a
finite factor containing an edge are isomorphic, even by a map that mixes the factors,
the finite base graphs are two-fold isomorphic. The factor need not be bipartite in this
direction. No connectivity or fixed bipartition is assumed.

Source: Hammack and Mullican, [§3, proof of Proposition 2, pp. 6–7](https://arxiv.org/pdf/1612.02717v1#page=6), using Lovász's product theorem to pass to the two layers. -/
public theorem twoFold_of_product [Finite V] [Finite W] [Finite U] (K : SimpleGraph U) {a b : U}
    (edge : K.Adj a b) (f : (G ×ᵍ K) ≃g (H ×ᵍ K)) :
    ∃ p q : V ≃ W, TwoFold G H p q := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite U
  have positive (S : Finset (Atom V)) : (solutions G S ∅).card = (solutions H S ∅).card := by
    have c := iso_counts _ _ f S ∅; rw [product_count, product_count] at c
    exact Nat.eq_of_mul_eq_mul_right (solutions_pos K edge S) c
  let m : Maps V V := (id, id); let S := univ.filter (holds G m)
  let N := univ.filter (fun x => ¬holds G m x)
  have matchc := transfer_counts G H positive S N
  have non : (solutions G S N).Nonempty :=
    ⟨m, (solution_mem ..).mpr ⟨fun _ h => (mem_filter.mp h).2,
      fun _ h => (mem_filter.mp h).2⟩⟩
  obtain ⟨z, hz⟩ := card_pos.mp (non.card_pos.trans_eq matchc)
  have both (t : Atom V) : holds H z t ↔ holds G m t := by
    obtain ⟨ok, no⟩ := (solution_mem ..).mp hz; by_cases h : holds G m t
    · exact iff_of_true (ok t (mem_filter.mpr ⟨mem_univ _, h⟩)) h
    · exact iff_of_false (no t (mem_filter.mpr ⟨mem_univ _, h⟩)) h
  have sz := Fintype.card_congr f.toEquiv; simp only [Fintype.card_prod] at sz
  have size := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨a⟩) sz
  have left : Function.Injective z.1 := fun x y => (by simpa [holds, m] using (both (0, x, y)).mp)
  have right : Function.Injective z.2 := fun x y => (by simpa [holds, m] using (both (1, x, y)).mp)
  let p := Equiv.ofBijective z.1 ((Fintype.bijective_iff_injective_and_card z.1).mpr ⟨left, size⟩)
  let q := Equiv.ofBijective z.2 ((Fintype.bijective_iff_injective_and_card z.2).mpr ⟨right, size⟩)
  exact ⟨p, q, fun x y => by simpa [holds, m, p, q] using (both (2, x, y)).symm⟩

/-- **Transport through a bipartite factor.** A two-fold isomorphism induces an ordinary
isomorphism of direct products with any two-colorable factor.

Source: Hammack and Mullican, [§3, Proposition 2, pp. 6–7](https://arxiv.org/pdf/1612.02717v1#page=7). -/
public theorem product_of_twoFold (K : SimpleGraph U) (bip : K.IsBipartite)
    {p q : V ≃ W} (h : TwoFold G H p q) :
    Nonempty ((G ×ᵍ K) ≃g (H ×ᵍ K)) := by
  classical
  obtain ⟨c⟩ := bip; let e (u : U) := if c u = 0 then p else q
  let f : V × U ≃ W × U := Equiv.prodCongrLeft e
  refine ⟨{toEquiv := f, map_rel_iff' := ?_}⟩; rintro ⟨x, u⟩ ⟨y, v⟩
  change (H.Adj (e u x) (e v y) ∧ K.Adj u v) ↔ G.Adj x y ∧ K.Adj u v
  by_cases edge : K.Adj u v
  · have ne : c u ≠ c v := c.valid edge
    by_cases hu : c u = 0
    · have hv : c v ≠ 0 := fun hv => ne (hu.trans hv.symm); simp [e, hu, hv, edge, h x y]
    · have hv : c v = 0 := by
        by_contra nv
        exact ne (Fin.ext (by
          have h₁ := (c u).isLt; have h₂ := (c v).isLt
          have n₁ : (c u).val ≠ 0 := fun z => hu (Fin.ext z)
          have n₂ : (c v).val ≠ 0 := fun z => nv (Fin.ext z); omega))
      simp [e, hu, hv, edge, (tf_flip G H h x y)]
  · simp [edge]

/-- **Neighborhood reconstruction and bipartite cancellation.** For a finite bipartite
factor with an edge, the uncolored direct products are isomorphic precisely when the
second graph is isomorphic to an admissible neighborhood twist of the first. This tests ordinary
graph isomorphism, not a chosen product map that respects the
layers or vertex labels.

Sources:
- R. Hammack, [*On direct product cancellation of graphs*, Proposition 5, p. 2539](https://richardhammack.github.io/reprints/DISC7719.pdf#page=3), for the twist criterion for a fixed bipartite factor with an edge.
- Hammack and Mullican, [§3, Proposition 2 and Theorem 1, pp. 6–8](https://arxiv.org/pdf/1612.02717v1#page=6), for its relationship with neighborhood reconstruction. Here twists must remain loopless. -/
public theorem product_iso_iff [Finite V] [Finite W] [Finite U] (K : SimpleGraph U)
    (bip : K.IsBipartite)
    {a b : U} (edge : K.Adj a b) : Nonempty ((G ×ᵍ K) ≃g (H ×ᵍ K)) ↔
    ∃ c : Admissible G, Nonempty (twist G c ≃g H) := by
  rw [← twoFold_iff_twist]; constructor
  · rintro ⟨f⟩; exact twoFold_of_product G H K edge f
  · rintro ⟨p, q, h⟩; exact product_of_twoFold G H K bip h

private def productCover : (G ×ᵍ (⊤ : SimpleGraph Bool)) ≃g G.bipartiteDoubleCover where
  toEquiv := (Equiv.prodComm V Bool).trans (Equiv.boolProdEquivSum V)
  map_rel_iff' := by
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ <;> simp [inf_adj, comap_adj, bipartiteDoubleCover]

/-- **Uncolored double-cover test.** For finite simple graphs, an arbitrary isomorphism
of their bipartite double covers exists iff the base graphs are two-fold isomorphic.
The given isomorphism itself need not preserve layers, and the covers may be disconnected.

Source: J. Lauri, R. Mizzi and R. Scapellato, [*Two-fold automorphisms of graphs*, Theorem 1.1, p. 167](https://ajc.maths.uq.edu.au/pdf/49/ajc_v49_p165.pdf#page=3), crediting Pacco and Scapellato for the double-cover characterization. -/
public theorem double_cover_iff [Finite V] [Finite W] :
    Nonempty (G.bipartiteDoubleCover ≃g H.bipartiteDoubleCover) ↔
    ∃ p q : V ≃ W, TwoFold G H p q := by
  constructor
  · rintro ⟨f⟩
    exact twoFold_of_product G H (⊤ : SimpleGraph Bool) (a := false) (b := true) (by decide)
      ((productCover G).trans (f.trans (productCover H).symm))
  · rintro ⟨p, q, h⟩; exact ⟨lifted G H h⟩

/-- **Neighborhood reconstructibility is cancellation against a bipartite factor.** For
any fixed finite two-colorable factor containing an edge, the following tests for $G$
are equivalent: every graph on its vertex set with identical open-neighborhood multiset
is isomorphic to $G$; or an isomorphism after direct multiplication by the factor implies
isomorphism before multiplication. The edge assumption rules out an uninformative edgeless factor.

Source: Hammack and Mullican, [§3, Theorem 1, p. 8 and Proposition 2, p. 6](https://arxiv.org/pdf/1612.02717v1#page=8), specialized to simple graphs. -/
public theorem reconstructible_iff_cancel [Fintype V] [Finite U] (K : SimpleGraph U)
    (bip : K.IsBipartite) {a b : U} (edge : K.Adj a b) :
    (∀ J : SimpleGraph V, deck G = deck J → Nonempty (G ≃g J)) ↔
      ∀ J : SimpleGraph V, Nonempty ((G ×ᵍ K) ≃g (J ×ᵍ K)) →
        Nonempty (G ≃g J) := by
  constructor
  · intro rec J prod; obtain ⟨c, ⟨f⟩⟩ := (product_iso_iff G J K bip edge).mp prod
    exact (rec (twist G c) ((deck_eq_iff ..).mpr ⟨c, rfl⟩)).map (fun e => e.trans f)
  · intro cancel J eq; obtain ⟨c, rfl⟩ := (deck_eq_iff ..).mp eq
    exact cancel _ ((product_iso_iff G _ K bip edge).mpr ⟨c, ⟨Iso.refl⟩⟩)

-- Count bijections assigning owners to a fixed multiset row by row. In each row class
-- the owners can be matched independently, including in the class of empty rows.
private lemma owner_heq {J K : SimpleGraph V} (f : Owners G J) (g : Owners G K)
    (h : J = K) (eq : f.val = g.val) : HEq f g := by subst K; exact heq_of_eq (Subtype.ext eq)
private noncomputable def restrictions (J : SimpleGraph V) : Owners G J ≃
    ∀ s : Set V, {v // G.neighborSet v = s} ≃ {v // J.neighborSet v = s} where
  toFun p s := Equiv.subtypeEquiv p.val (fun x => by rw [p.prop x])
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv p := by apply Subtype.ext; ext; rfl
  right_inv e := by funext s; apply Equiv.ext; rintro ⟨v, rfl⟩; rfl

/-- **Labeled realizations of a neighborhood multiset.** Count graphs on the fixed
vertex set with precisely the given deck, without dividing by vertex relabeling.

Source: Hammack and Mullican, [§2, pp. 2–5](https://arxiv.org/pdf/1612.02717v1#page=2), for reconstruction versus strong reconstruction on a fixed labeled set. -/
public abbrev Realizations [Fintype V] := {J : SimpleGraph V // deck G = deck J}

/-- **Multiplicity of a labeled realization.** The number of admissible permutations
is the number of distinct labeled realizations times the product of the factorials of
all neighborhood multiplicities. Thus dividing by the number of row permutations within
twin classes counts labeled graphs, not isomorphism types. Empty classes contribute one.

Source: Hammack and Mullican, [§2, Proposition 1 and Corollary 2, pp. 4–5](https://arxiv.org/pdf/1612.02717v1#page=4), for admissible maps and the equal-neighborhood ambiguity; the uniform fiber count is derived here. -/
public theorem realization_count [Fintype V] : Nat.card (Admissible G) = Nat.card (Realizations G) *
    (letI := Classical.decEq (Set V); letI := Fintype.ofFinite (Set V)
     ∏ s : Set V, ((deck G).count s).factorial) := by
  classical
  let _ := Fintype.ofFinite (Set V)
  let _ := Fintype.ofFinite (Realizations G)
  let e : Admissible G ≃ (J : Realizations G) × Owners G J.val := {
    toFun a := ⟨⟨twist G a, (deck_eq_iff ..).mpr ⟨a, rfl⟩⟩, ⟨a.val, rows_twist G a⟩⟩
    invFun c := (of_rows G c.1.val c.2).choose
    left_inv a := Subtype.ext (of_rows G (twist G a) ⟨a.val, rows_twist G a⟩).choose_spec.1
    right_inv := by
      rintro ⟨⟨J, hj⟩, p⟩
      let b := (of_rows G J p).choose
      have eq : b.val = p.val := (of_rows G J p).choose_spec.1
      have graph : twist G b = J := (of_rows G J p).choose_spec.2
      apply Sigma.ext
      · exact Subtype.ext graph
      · exact owner_heq G _ _ graph eq }
  rw [Nat.card_congr e, Nat.card_sigma]
  have one (J : Realizations G) :
      Nat.card (Owners G J.val) = ∏ s : Set V, ((deck G).count s).factorial := by
    rw [Nat.card_congr (restrictions G J.val), Nat.card_pi]; apply prod_congr rfl; intro s _
    obtain ⟨p, row⟩ := (match_rows G.neighborSet J.val.neighborSet).mp J.prop
    let a : {v // G.neighborSet v = s} ≃ {v // J.val.neighborSet v = s} :=
      Equiv.subtypeEquiv p (fun x => by rw [row x])
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv a]
    change _ = ((univ.val.map G.neighborSet).count s).factorial
    rw [count_rows]
  simp_rw [one]
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]; congr 2

/-- **Finite test for admissible neighborhood permutations.** Enumerate all vertex
permutations and retain exactly those whose twist is symmetric and loopless. This is
exhaustive search for small graphs, not a polynomial-time recognition algorithm.

Source: Hammack and Mullican, [§2, Proposition 1 and footnote 1, p. 4](https://arxiv.org/pdf/1612.02717v1#page=4), for the characterization being tested. -/
@[expose] public def candidates [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset (Perm V) :=
  (permsOfFinset univ).filter (fun a => (∀ x y, G.Adj x y ↔ G.Adj (a x) (a.symm y)) ∧
    ∀ x, ¬G.Adj x (a x))

private lemma mem_candidates [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (p : Perm V) :
    p ∈ candidates G ↔ Anti G p ∧ ∀ x, ¬G.Adj x (p x) := by
  simp [candidates, mem_perms_of_finset_iff, Anti, TwoFold]
private noncomputable def candEquiv [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Admissible G ≃ ↥(candidates G) :=
  Equiv.subtypeEquivRight fun p => (mem_candidates G p).symm

/-- **Counting distinct graphs when there are no equal neighborhoods.** If every vertex
has a different open neighborhood, different admissible permutations give different
labeled graphs. Thus the exhaustive permutation test computes the number of labeled
realizations exactly, even when several are isomorphic.

Source: Hammack and Mullican, [§2, Proposition 1 and §4, p. 8, footnote 2](https://arxiv.org/pdf/1612.02717v1#page=8), for uniqueness of a matched row when there are no twins. -/
public theorem twin_free_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (unique : Function.Injective G.neighborSet) :
    Nat.card (Realizations G) = (candidates G).card := by
  classical
  let enc (a : Admissible G) : Realizations G := ⟨twist G a, (deck_eq_iff ..).mpr ⟨a, rfl⟩⟩
  have sur : Function.Surjective enc := by
    rintro ⟨J, h⟩; obtain ⟨a, rfl⟩ := (deck_eq_iff ..).mp h; exact ⟨a, rfl⟩
  have inj : Function.Injective enc := by
    intro a b eq; apply Subtype.ext; apply Equiv.ext; intro x
    have same : twist G a = twist G b := congrArg Subtype.val eq
    have h := rows_twist G a x; rw [same] at h
    have t := rows_twist G b (b.val.symm (a.val x)); rw [Equiv.apply_symm_apply] at t
    have e := unique (h.symm.trans t); simpa using congrArg b.val e.symm
  rw [← Nat.card_congr (Equiv.ofBijective enc ⟨inj, sur⟩), Nat.card_congr (candEquiv G),
    Nat.card_eq_fintype_card, Fintype.card_coe]

end SimpleGraph.NeighborhoodReconstruction
