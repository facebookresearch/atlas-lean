/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Ring.Parity

/-!
# Binary tree partitions

Let the weights lie in a preordered additive commutative monoid where addition by a fixed
weight preserves strict inequalities. On a finite index type with `n` strictly positive
weights, there is a rooted full binary tree satisfying the children-sum condition exactly
when there are `t` conflict-free additive triangles with `n = 2 * t + 1`.
Indices, not weight values, are the vertices. A peak may itself be a tail in another triangle.

Source: I. Hajirasouliha, A. Mahmoody and B. J. Raphael (2014), §2 and §3, Theorem 4,
<https://doi.org/10.1093/bioinformatics/btu284>.
-/

@[expose] public section

namespace BinaryTreePartition

variable {V A : Type*}

/-- An additive triangle is a peak and an unordered pair of different tail indices, both
other than the peak, whose weights sum to the peak weight. Equal weights are allowed. -/
def IsTriangle [AddCommMonoid A] (w : V → A) (z : V × Finset V) : Prop :=
  z.1 ∉ z.2 ∧ z.2.card = 2 ∧ w z.1 = ∑ v ∈ z.2, w v

/-- A finite family of additive index triangles has no conflicts when distinct triangles
have different peaks and disjoint sets of tails. -/
def ConflictFree [AddCommMonoid A] (w : V → A) (Z : Finset (V × Finset V)) : Prop :=
  (∀ z ∈ Z, IsTriangle w z) ∧ Set.InjOn Prod.fst (Z : Set (V × Finset V)) ∧
    (Z : Set (V × Finset V)).PairwiseDisjoint Prod.snd

/-- A binary tree partition is a rooted digraph on the weight indices, with all indices
reachable from the root, no directed cycles, and exactly one parent for each nonroot. Each
vertex has no children or exactly two distinct children whose weights sum to its weight. -/
def HasPartition [Add A] (w : V → A) : Prop :=
  ∃ (G : Digraph V) (r : V), G.IsRootedTree r ∧ ∀ p,
    (∀ v, ¬ G.Adj p v) ∨ ∃ a b, a ≠ b ∧ (∀ v, G.Adj p v ↔ v = a ∨ v = b) ∧ w p = w a + w b

variable [AddCommMonoid A] {w : V → A} {Z : Finset (V × Finset V)}

/-- For any conflict-free family of additive index triangles, its tail union has exactly
twice the family's cardinality: each triangle contributes two new indices. -/
theorem ConflictFree.card_tails [DecidableEq V] (h : ConflictFree w Z) :
    (Z.biUnion Prod.snd).card = 2 * Z.card := by
  rw [Finset.card_biUnion h.2.2, Finset.sum_congr rfl (fun z hz ↦ (h.1 z hz).2.1)]
  simp [Nat.mul_comm]

/-- On `2 * t + 1` indices, any conflict-free family of additive triangles has at most
`t` members. This counting bound does not require positive weights. -/
theorem ConflictFree.card_le [Fintype V] (h : ConflictFree w Z) {t : ℕ}
    (hn : Fintype.card V = 2 * t + 1) : Z.card ≤ t := by
  classical
  have := Finset.card_le_univ (Z.biUnion Prod.snd)
  rw [h.card_tails, hn] at this
  omega

private theorem triangle_of_children [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {r p : V} (ht : G.IsRootedTree r)
    (h : (∀ v, ¬ G.Adj p v) ∨ ∃ a b, a ≠ b ∧ (∀ v, G.Adj p v ↔ v = a ∨ v = b) ∧
      w p = w a + w b) (hne : (Finset.univ.filter (G.Adj p)).Nonempty) :
    IsTriangle w (p, Finset.univ.filter (G.Adj p)) := by
  classical
  obtain h | ⟨a, b, hab, hadj, hw⟩ := h
  · obtain ⟨v, hv⟩ := hne
    exact (h v (Finset.mem_filter.mp hv).2).elim
  have heq : Finset.univ.filter (G.Adj p) = {a, b} := by ext v; simp [hadj]
  refine ⟨fun hp ↦ ht.1.irrefl p (Finset.mem_filter.mp hp).2, ?_, ?_⟩
  · simp [heq, hab]
  · simpa [heq, Finset.sum_pair hab] using hw

/-- If a finite indexed family of weights in an additive commutative monoid admits a rooted
full binary tree satisfying the children-sum condition, there exists a conflict-free family
`Z` of additive triangles with `Fintype.card V = 2 * Z.card + 1`. No sign condition is needed. -/
theorem HasPartition.exists_conflictFree [Fintype V] (ht : HasPartition w) :
    ∃ Z : Finset (V × Finset V), ConflictFree w Z ∧ Fintype.card V = 2 * Z.card + 1 := by
  classical
  obtain ⟨G, r, hr, hb⟩ := ht
  let C (p : V) := Finset.univ.filter (G.Adj p)
  have memC {p v : V} : v ∈ C p ↔ G.Adj p v := by simp [C]
  let Z := (Finset.univ.filter (fun p ↦ (C p).Nonempty)).image (fun p ↦ (p, C p))
  have memZ {z : V × Finset V} : z ∈ Z ↔ (C z.1).Nonempty ∧ z.2 = C z.1 := by
    obtain ⟨p, s⟩ := z
    simp [Z, eq_comm (a := s)]
  have cf : ConflictFree w Z := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨p, s⟩ hz
      obtain ⟨hn, hs⟩ := memZ.mp hz
      change s = C p at hs
      subst s
      exact triangle_of_children G hr (hb p) hn
    · intro x hx y hy h
      exact Prod.ext h (((memZ.mp hx).2.trans (congrArg C h)).trans (memZ.mp hy).2.symm)
    · intro x hx y hy hne
      apply Finset.disjoint_left.mpr
      intro v hvx hvy
      have e₁ := memC.mp ((memZ.mp hx).2 ▸ hvx)
      have e₂ := memC.mp ((memZ.mp hy).2 ▸ hvy)
      obtain ⟨u, _, hu⟩ := hr.2.2.1 v (fun he ↦ hr.2.1 x.1 (he ▸ e₁))
      have he := (hu _ e₁).trans (hu _ e₂).symm
      exact hne (Prod.ext he (((memZ.mp hx).2.trans (congrArg C he)).trans (memZ.mp hy).2.symm))
  have hc : (Z.biUnion Prod.snd)ᶜ = {r} := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hn
      obtain ⟨p, hp, _⟩ := hr.2.2.1 v hn
      have hv := memC.mpr hp
      exact h (Finset.mem_biUnion.mpr ⟨(p, C p), memZ.mpr ⟨⟨v, hv⟩, rfl⟩, hv⟩)
    · rintro rfl h
      obtain ⟨z, hz, hv⟩ := Finset.mem_biUnion.mp h
      exact hr.2.1 z.1 (memC.mp ((memZ.mp hz).2 ▸ hv))
  refine ⟨Z, cf, ?_⟩
  rw [← Finset.card_add_card_compl (Z.biUnion Prod.snd), hc, cf.card_tails, Finset.card_singleton]

/-- The digraph of a finite family of index triangles has an edge from each peak to each of
its tails. This construction does not assume additivity, absence of conflicts, or positivity. -/
def toDigraph (Z : Finset (V × Finset V)) : Digraph V where
  Adj p v := ∃ z ∈ Z, z.1 = p ∧ v ∈ z.2

private theorem children_of_mem (h : ConflictFree w Z) {z : V × Finset V} (hz : z ∈ Z) (v : V) :
    (toDigraph Z).Adj z.1 v ↔ v ∈ z.2 := by
  constructor
  · rintro ⟨y, hy, he, hv⟩
    exact h.2.1 hy hz he ▸ hv
  · exact fun hv ↦ ⟨z, hz, rfl, hv⟩

private theorem full_of_conflictFree (h : ConflictFree w Z) (p : V) :
    (∀ v, ¬ (toDigraph Z).Adj p v) ∨ ∃ a b, a ≠ b ∧
      (∀ v, (toDigraph Z).Adj p v ↔ v = a ∨ v = b) ∧ w p = w a + w b := by
  classical
  by_cases hp : ∃ z ∈ Z, z.1 = p
  · obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨_, hc, hw⟩ := h.1 z hz
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hc
    exact Or.inr ⟨a, b, hab, fun v ↦ by simp [children_of_mem h hz, hs],
      by simpa [hs, Finset.sum_pair hab] using hw⟩
  · exact Or.inl fun v ⟨z, hz, he, _⟩ ↦ hp ⟨z, hz, he⟩

/-- A rooted full binary tree satisfying the additive split condition on finitely many
weight indices has odd vertex count, regardless of the signs of its weights. -/
theorem HasPartition.odd_card [Fintype V] (ht : HasPartition w) : Odd (Fintype.card V) := by
  obtain ⟨Z, _, hn⟩ := ht.exists_conflictFree
  exact ⟨Z.card, hn⟩

variable [Preorder A] [AddLeftStrictMono A]

private theorem acyclic_of_positive (h : ConflictFree w Z) (hw : ∀ v, 0 < w v) :
    (toDigraph Z).IsAcyclic := by
  have step {p v} (he : (toDigraph Z).Adj p v) : w v < w p := by
    obtain hl | ⟨a, b, _, hc, hs⟩ := full_of_conflictFree h p
    · exact (hl v he).elim
    rw [hs]
    obtain rfl | rfl := (hc v).mp he
    · exact lt_add_of_pos_right _ (hw b)
    · rw [add_comm]
      exact lt_add_of_pos_right _ (hw a)
  have path {p v} (hp : Relation.TransGen (toDigraph Z).Adj p v) : w v < w p := by
    induction hp with
    | single e => exact step e
    | tail _ e ih => exact (step e).trans ih
  exact fun v hv ↦ lt_irrefl (w v) (path hv)

/-- For strictly positive weights in a preordered additive commutative monoid in which
translations preserve strict inequalities, take a conflict-free family of additive triangles
on `2 * t + 1` indices, where `t` is its size. Its peak-to-tail digraph is a rooted tree. -/
theorem ConflictFree.exists_isRootedTree [Fintype V] (h : ConflictFree w Z) (hw : ∀ v, 0 < w v)
    (hn : Fintype.card V = 2 * Z.card + 1) : ∃ r, (toDigraph Z).IsRootedTree r := by
  classical
  let T := Z.biUnion Prod.snd
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show Tᶜ.card = 1 by
    rw [Finset.card_compl, hn, h.card_tails]; omega)
  have not_tail {v : V} : v ∉ T ↔ v = r := by
    rw [← Finset.mem_compl, hr, Finset.mem_singleton]
  have parent (v : V) (hv : v ≠ r) : ∃! p, (toDigraph Z).Adj p v := by
    have hvT : v ∈ T := by_contra fun hh ↦ hv (not_tail.mp hh)
    obtain ⟨z, hz, hzt⟩ := Finset.mem_biUnion.mp hvT
    refine ⟨z.1, ⟨z, hz, rfl, hzt⟩, ?_⟩
    rintro _ ⟨y, hy, rfl, hyt⟩
    by_cases he : y = z
    · exact congrArg Prod.fst he
    · exact (Finset.disjoint_left.mp (h.2.2 hy hz he) hyt hzt).elim
  have ha := acyclic_of_positive h hw
  refine ⟨r, ha, ?_, parent, ?_⟩
  · rintro _ ⟨z, hz, _, hv⟩
    exact (not_tail.mpr rfl) (Finset.mem_biUnion.mpr ⟨z, hz, hv⟩)
  · intro v
    induction v using (Digraph.isAcyclic_iff_wellFounded.mp ha).induction with
    | h v ih =>
      by_cases he : v = r
      · exact he ▸ Relation.ReflTransGen.refl
      · obtain ⟨p, hp, _⟩ := parent v he
        exact (ih p hp).tail hp

/-- For strictly positive weights on a finite index type, valued in a preordered additive
commutative monoid whose translations preserve strict inequalities, an additive rooted full
binary tree exists exactly when there is a conflict-free family of additive index triangles
with vertex count equal to twice the triangle count plus one. -/
theorem hasPartition_iff_exists_conflictFree [Fintype V] (hw : ∀ v, 0 < w v) :
    HasPartition w ↔ ∃ Z : Finset (V × Finset V),
      ConflictFree w Z ∧ Fintype.card V = 2 * Z.card + 1 := by
  refine ⟨HasPartition.exists_conflictFree, ?_⟩
  rintro ⟨Z, h, hn⟩
  obtain ⟨r, hr⟩ := h.exists_isRootedTree hw hn
  exact ⟨toDigraph Z, r, hr, full_of_conflictFree h⟩

end BinaryTreePartition
