/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietSeparation

/-!
# Tree-diets and valid colorings

Marchand, Ponty and Bulteau show that their coloring formulation describes the tree-diets of a
tree-decomposition exactly (Proposition 1). Here the rooted tree of bags `T` (`RootedBagTree`)
only needs its bags containing each vertex to be connected (`IsConnectedOccurrences`): keeping the
green occurrences of a valid coloring of `T` (`IsValidColoring`, the rules (R1)–(R4)) gives a
tree-diet of `T`, and every tree-diet of `T` arises in this way, so for every graph `G` the
`d`-tree-diets and the `d`-diet-valid colorings of `T` lose the same sets of edges of `G`.

## Main results

* `IsTreeDiet.exists_isValidColoring_greenBag_eq`: if `T` has connected occurrences, every
  tree-diet `b` of `T` is the green part of a valid coloring `col` of `T`, `greenBag col = b`;
* `exists_isDTreeDiet_iff_exists_isDietValid`: Proposition 1. If `T` has connected occurrences,
  then for every graph `G`, natural number `d` and set of edges `L`, some `d`-tree-diet of `T`
  loses exactly the edges `L` of `G` if and only if some `d`-diet-valid coloring of `T` leaves
  exactly the edges `L` of `G` unrealizable.

## Implementation notes

The converse of the first result is the public lemma `IsValidColoring.isTreeDiet_greenBag`: if
`T` has connected occurrences, the green part of every valid coloring of `T` is a tree-diet, as
its green occurrences are connected (`IsValidColoring.isConnectedOccurrences_greenTree`).

The valid coloring built from a tree-diet `b` follows the source. A vertex `v` is green at the
nodes `i` with `v ∈ b i`. If `b` keeps some occurrence of `v`, then `v` is orange on the path from
its top occurrence in `T` down to its top occurrence in `b`, the latter excluded, and red at its
other occurrences. If `b` keeps no occurrence of `v`, the source's construction colors every
occurrence of `v` red, which (R1) forbids at the top occurrence; here `v` is then orange on the
path from its top occurrence down to its occurrence at the node with the largest number, whose
children (numbered after it) do not contain `v`, and red at its other occurrences. Both cases are
one rule: `v` is orange at a node `i` with `v ∉ b i` exactly when a target node `τ v` lies in the
subtree of `i`, where `τ v` is a node with `v ∈ b (τ v)` if there is one, and otherwise the node
with the largest number whose bag contains `v`. The rules (R1)–(R4) then follow from the
connectedness of the occurrences of `v` in `T` and in `b`: every bag on the tree path between two
bags containing `v` contains `v`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm": "Coloring formulation" and
Proposition 1 with its proof.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TreeDiet

open Finset

namespace RootedBagTree

variable {V : Type*}

/-! ### Subtrees -/

section Subtrees

variable (T : RootedBagTree V)

-- Two ancestors of a node lie one in the subtree of the other.
private theorem mem_subtree_or_mem_subtree {i j k : Fin (T.n + 1)} (hi : k ∈ T.subtree i)
    (hj : k ∈ T.subtree j) : i ∈ T.subtree j ∨ j ∈ T.subtree i := by
  obtain ⟨p, rfl⟩ := T.mem_subtree_iff.1 hi
  obtain ⟨q, rfl⟩ := T.mem_subtree_iff.1 hj
  rcases le_total p q with h | h
  · exact Or.inl (T.parent_iterate_mem_subtree h k)
  · exact Or.inr (T.parent_iterate_mem_subtree h k)

-- A node of the subtree of `i` other than `i` has its parent in that subtree.
private theorem parent_mem_subtree {i j : Fin (T.n + 1)} (hj : j ∈ T.subtree i) (hne : j ≠ i) :
    T.parent j ∈ T.subtree i := by
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hj
  cases p with
  | zero => exact absurd hp hne
  | succ p => exact T.mem_subtree_iff.2 ⟨p, by rwa [Function.iterate_succ_apply] at hp⟩

-- No node lies in the subtree of one of its children.
private theorem notMem_subtree_of_mem_children {i j : Fin (T.n + 1)} (hj : j ∈ T.children i) :
    i ∉ T.subtree j := by
  simp only [children, mem_filter, mem_univ, true_and] at hj
  intro hi
  have hij : i = j :=
    T.eq_of_mem_subtree_of_mem_subtree (hj.2 ▸ T.parent_iterate_mem_subtree (Nat.zero_le 1) j) hi
  exact (T.parent_lt j hj.1).ne (hj.2.trans hij)

-- Distinct children of a node have disjoint subtrees.
private theorem notMem_subtree_of_ne {i j j' k : Fin (T.n + 1)} (hj : j ∈ T.children i)
    (hj' : j' ∈ T.children i) (hne : j' ≠ j) (hk : k ∈ T.subtree j) : k ∉ T.subtree j' := by
  intro hk'
  have hpj : T.parent j = i := (mem_filter.1 hj).2.2
  have hpj' : T.parent j' = i := (mem_filter.1 hj').2.2
  rcases T.mem_subtree_or_mem_subtree hk hk' with h | h
  · exact T.notMem_subtree_of_mem_children hj' (hpj ▸ T.parent_mem_subtree h hne.symm)
  · exact T.notMem_subtree_of_mem_children hj (hpj' ▸ T.parent_mem_subtree h hne)

-- Every node of the subtree of `i` other than `i` lies in the subtree of a child of `i`.
private theorem exists_mem_children_of_mem_subtree {i k : Fin (T.n + 1)}
    (hk : k ∈ T.subtree i) (hne : k ≠ i) : ∃ j ∈ T.children i, k ∈ T.subtree j := by
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hk
  clear hk
  induction p generalizing k with
  | zero => exact absurd hp hne
  | succ p ih =>
    rw [Function.iterate_succ_apply] at hp
    by_cases hpk : T.parent k = i
    · have hk0 : k ≠ 0 := fun h => hne (by rw [← hpk, h, T.parent_zero])
      exact ⟨k, mem_filter.2 ⟨mem_univ _, hk0, hpk⟩, T.mem_subtree_self k⟩
    · obtain ⟨j, hj, hkj⟩ := ih hpk hp
      exact ⟨j, hj, T.mem_subtree_trans hkj (T.parent_iterate_mem_subtree (Nat.zero_le 1) k)⟩

-- Climbing from `x` to an ancestor `c`, a node `j ≠ c` above `x` in the subtree of `c` is reached
-- strictly before `c`.
private theorem lt_of_parent_iterate_eq {x c j : Fin (T.n + 1)} {a p : ℕ}
    (hc : T.parent^[a] x = c) (hj : T.parent^[p] x = j) (hjc : j ∈ T.subtree c) (hne : j ≠ c) :
    p < a := by
  by_contra h
  rw [not_lt] at h
  have hcj : T.parent^[p - a] c = j := by
    rw [← hc, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hj]
  exact hne (T.eq_of_mem_subtree_of_mem_subtree hjc (T.mem_subtree_iff.2 ⟨_, hcj⟩)).symm

end Subtrees

/-! ### Bags between two occurrences -/

-- With connected occurrences, if the bags of `k` and of an ancestor `i` of `k` contain `v`, so does
-- the bag of every node `j` between them.
private theorem IsConnectedOccurrences.mem_of_mem_subtree {T : RootedBagTree V}
    (hT : T.IsConnectedOccurrences) {v : V} {i j k : Fin (T.n + 1)} (hk : v ∈ T.bag k)
    (hi : v ∈ T.bag i) (hkj : k ∈ T.subtree j) (hji : j ∈ T.subtree i) : v ∈ T.bag j := by
  obtain ⟨a, b, hab, ha, -⟩ := hT v k i hk hi
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hkj
  have hjc : j ∈ T.subtree (T.parent^[b.val] i) :=
    T.mem_subtree_trans (T.mem_subtree_iff.2 ⟨b.val, rfl⟩) hji
  by_cases hjeq : j = T.parent^[b.val] i
  · rw [hjeq, ← hab]
    exact ha a le_rfl
  · have hpa := T.lt_of_parent_iterate_eq hab hp hjc hjeq
    have hmem := ha ⟨p, by omega⟩ (Fin.le_iff_val_le_val.2 (by simp only; omega))
    rwa [hp] at hmem

-- With connected occurrences, if the bags of `x` and `y` contain `v`, where `x` lies in the
-- subtree of `j` and `y` does not, then the bag of the parent of `j` contains `v`.
private theorem IsConnectedOccurrences.mem_parent_of_mem_subtree {T : RootedBagTree V}
    (hT : T.IsConnectedOccurrences) {v : V} {x y j : Fin (T.n + 1)} (hx : v ∈ T.bag x)
    (hy : v ∈ T.bag y) (hxj : x ∈ T.subtree j) (hyj : y ∉ T.subtree j) :
    v ∈ T.bag (T.parent j) := by
  obtain ⟨a, b, hab, ha, -⟩ := hT v x y hx hy
  obtain ⟨p, hp⟩ := T.mem_subtree_iff.1 hxj
  have hyc : y ∈ T.subtree (T.parent^[b.val] y) := T.mem_subtree_iff.2 ⟨b.val, rfl⟩
  have hcj : T.parent^[b.val] y ∉ T.subtree j := fun h => hyj (T.mem_subtree_trans h hyc)
  have hjc : j ∈ T.subtree (T.parent^[b.val] y) :=
    (T.mem_subtree_or_mem_subtree hxj (T.mem_subtree_iff.2 ⟨a.val, hab⟩)).resolve_right hcj
  have hne : j ≠ T.parent^[b.val] y := fun h => hcj (h ▸ T.mem_subtree_self j)
  have hpa := T.lt_of_parent_iterate_eq hab hp hjc hne
  have hmem := ha ⟨p + 1, by omega⟩ (Fin.le_iff_val_le_val.2 (by simp only; omega))
  rwa [Function.iterate_succ_apply', hp] at hmem

/-! ### Tree-diets and valid colorings -/

section Colorings

variable [DecidableEq V] {T : RootedBagTree V}

/-- **Every tree-diet is the green part of a valid coloring.** Let `T` be a rooted tree of bags
whose bags containing each vertex are connected, and let `b` be a tree-diet of `T`. Then there is
a valid coloring `col` of `T` whose green part is `b`: `greenBag col i = b i` at every node `i`.

Marchand, Ponty and Bulteau state this for a `d`-tree-diet of a tree-decomposition of a graph
`G`, in the form of a valid coloring losing the same edges of `G`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Proposition 1 (the coloring obtained from a
tree-diet). -/
theorem IsTreeDiet.exists_isValidColoring_greenBag_eq (hT : T.IsConnectedOccurrences)
    {b : Fin (T.n + 1) → Finset V} (hb : T.IsTreeDiet b) :
    ∃ col, T.IsValidColoring col ∧ T.greenBag col = b := by
  -- A target node for each vertex: a node keeping it if there is one, and otherwise the node with
  -- the largest number whose bag contains it.
  have hτ : ∀ v : V, ∃ t : Fin (T.n + 1), ((∃ k, v ∈ T.bag k) → v ∈ T.bag t) ∧
      ((∃ k, v ∈ b k) → v ∈ b t) ∧ ((∀ k, v ∉ b k) → ∀ j, v ∈ T.bag j → j ≤ t) := by
    intro v
    by_cases hg : ∃ k, v ∈ b k
    · obtain ⟨k, hk⟩ := hg
      exact ⟨k, fun _ => hb.1 k hk, fun _ => hk, fun h => absurd hk (h k)⟩
    · by_cases ho : ∃ k, v ∈ T.bag k
      · have hS : (univ.filter fun k => v ∈ T.bag k).Nonempty := by
          obtain ⟨k, hk⟩ := ho
          exact ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩
        exact ⟨_, fun _ => (mem_filter.1 (max'_mem _ hS)).2, fun h => absurd h hg,
          fun _ j hj => le_max' _ j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩
      · exact ⟨0, fun h => absurd h ho, fun h => absurd h hg, fun _ j hj => absurd ⟨j, hj⟩ ho⟩
  choose τ hτbag hτb hτmax using hτ
  let col : Fin (T.n + 1) → V → Color := fun i v =>
    if v ∈ b i then .green else if τ v ∈ T.subtree i then .orange else .red
  have hg : ∀ i v, col i v = .green ↔ v ∈ b i := by
    intro i v
    simp only [col]
    split_ifs <;> simp_all
  have ho : ∀ i v, col i v = .orange ↔ v ∉ b i ∧ τ v ∈ T.subtree i := by
    intro i v
    simp only [col]
    split_ifs <;> simp_all
  have hr : ∀ i v, col i v = .red ↔ v ∉ b i ∧ τ v ∉ T.subtree i := by
    intro i v
    simp only [col]
    split_ifs <;> simp_all
  have hpar : ∀ j, j ∈ T.subtree (T.parent j) := fun j =>
    T.parent_iterate_mem_subtree (Nat.zero_le 1) j
  refine ⟨col, fun j => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- (R1): the top occurrence of `v` lies above `τ v`.
    intro v hv htop
    by_cases hvb : v ∈ b j
    · exact Or.inl ((hg j v).2 hvb)
    · exact Or.inr ((ho j v).2 ⟨hvb, hT.mem_subtree_of_mem (hτbag v ⟨j, hv⟩) hv htop⟩)
  · -- (R2): if the parent of `j` keeps `v`, so does `τ v`, and `j` keeps `v` when `τ v` lies in
    -- its subtree; so `v` is green or red at `j`.
    intro _ v _ _ hgp
    rw [hg] at hgp
    by_cases hvb : v ∈ b j
    · exact Or.inl ((hg j v).2 hvb)
    · refine Or.inr ((hr j v).2 ⟨hvb, fun hτj => hvb ?_⟩)
      exact hb.2.mem_of_mem_subtree (hτb v ⟨_, hgp⟩) hgp hτj (hpar j)
  · -- (R3): if `v` is red at the parent of `j`, then `τ v` lies outside the parent's subtree,
    -- hence outside that of `j`; and if `j` kept `v` while its parent does not, `τ v` would lie in
    -- the subtree of `j`.
    intro _ v _ _ hrp
    obtain ⟨hvbp, hτp⟩ := (hr _ v).1 hrp
    refine (hr j v).2 ⟨fun hvb => hτp ?_, fun hτj => hτp ?_⟩
    · exact T.mem_subtree_trans (hpar j)
        (hb.2.mem_subtree_of_mem (hτb v ⟨j, hvb⟩) hvb (Or.inr hvbp))
    · exact T.mem_subtree_trans (hpar j) hτj
  · -- (R4): below an orange occurrence of `v`, the child towards `τ v` is the only child where `v`
    -- is not red.
    intro v hv hov hex
    obtain ⟨hvb, hτi⟩ := (ho j v).1 hov
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨hj₀c, hvj₀⟩ := mem_filter.1 hj₀
    by_cases hτeq : τ v = j
    · -- Then `b` keeps no occurrence of `v`, and `j = τ v` has no child containing `v`.
      exfalso
      have hng : ∀ k, v ∉ b k := fun k hk => hvb (hτeq ▸ hτb v ⟨k, hk⟩)
      have hle := hτmax v hng j₀ hvj₀
      obtain ⟨-, hj₀0, hpj₀⟩ := mem_filter.1 hj₀c
      have hlt := T.parent_lt j₀ hj₀0
      rw [hpj₀, ← hτeq] at hlt
      exact absurd hle (not_le.2 hlt)
    · obtain ⟨c, hc, hτc⟩ := T.exists_mem_children_of_mem_subtree hτi hτeq
      have hcj : c ∈ T.subtree j := (mem_filter.1 hc).2.2 ▸ hpar c
      have hvc : v ∈ T.bag c := hT.mem_of_mem_subtree (hτbag v ⟨j, hv⟩) hv hτc hcj
      refine ⟨c, mem_filter.2 ⟨hc, hvc⟩, fun hrc => ((hr c v).1 hrc).2 hτc,
        fun c' hc' hne => ?_⟩
      have hc'c := (mem_filter.1 hc').1
      have hτc' : τ v ∉ T.subtree c' := T.notMem_subtree_of_ne hc hc'c hne hτc
      refine (hr c' v).2 ⟨fun hvb' => hvb ?_, hτc'⟩
      have hmem : v ∈ b (T.parent c') :=
        hb.2.mem_parent_of_mem_subtree hvb' (hτb v ⟨c', hvb'⟩) (T.mem_subtree_self c') hτc'
      rwa [(mem_filter.1 hc'c).2.2] at hmem
  · funext i
    ext v
    simp only [greenBag, mem_filter, hg]
    exact ⟨fun h => h.2, fun h => ⟨hb.1 i h, h⟩⟩

-- The converse: if `T` has connected occurrences, the green part of a valid coloring of `T` is a
-- tree-diet of `T`.
theorem IsValidColoring.isTreeDiet_greenBag (hT : T.IsConnectedOccurrences)
    {col : Fin (T.n + 1) → V → Color} (hcol : T.IsValidColoring col) :
    T.IsTreeDiet (T.greenBag col) :=
  ⟨fun _ => filter_subset _ _, hcol.isConnectedOccurrences_greenTree hT⟩

end Colorings

/-! ### Proposition 1 -/

/-- **Tree-diets and diet-valid colorings lose the same edges.** Let `T` be a rooted tree of
bags whose bags containing each vertex are connected, let `G` be a graph on the vertex type, let
`d` be a natural number and let `L` be a set of edges. Some `d`-tree-diet of `T` loses exactly
the edges `L` of `G` if and only if some `d`-diet-valid coloring of `T` leaves exactly the edges
`L` of `G` unrealizable, that is, lost by its green tree.

Marchand, Ponty and Bulteau state this for a tree-decomposition `T` of `G` of width `tw` and
`d = tw - tw'` with `tw' < tw`, as the equivalence of Tree-Diet with finding a `d`-diet-valid
coloring of `T` with as many realizable edges of `G` as possible.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Proposition 1 and its proof. -/
theorem exists_isDTreeDiet_iff_exists_isDietValid [DecidableEq V] [Fintype V]
    (T : RootedBagTree V) (hT : T.IsConnectedOccurrences) (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (L : Finset (Sym2 V)) :
    (∃ b, T.IsDTreeDiet d b ∧ (T.withBags b).lostEdges G = L) ↔
      ∃ col, T.IsDietValid d col ∧ (T.greenTree col).lostEdges G = L := by
  refine ⟨fun ⟨b, ⟨hb, hw⟩, hL⟩ => ?_, fun ⟨col, ⟨hcol, hw⟩, hL⟩ =>
    ⟨T.greenBag col, ⟨hcol.isTreeDiet_greenBag hT, hw⟩, hL⟩⟩
  obtain ⟨col, hcol, hgb⟩ := hb.exists_isValidColoring_greenBag_eq hT
  have hgt : T.greenTree col = T.withBags b := by rw [greenTree, hgb]
  exact ⟨col, ⟨hcol, hgt ▸ hw⟩, hgt ▸ hL⟩

end RootedBagTree

end Domains.Biology.ComputationalBiology.TreeDiet
