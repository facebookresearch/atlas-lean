/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Poset.LinearExtensionHassePath
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic

/-!
# The lattice of root ancestral configurations

Let `S` be a rooted binary leaf-labeled species tree topology and let a gene tree `G` with the
same labeled topology evolve inside `S`, one gene copy per species. In a realization of `G` in
`S`, the root ancestral configuration is the set of gene lineages present just below the root of
`S`, each lineage named by its immediate descendant node of `G`. Lappo and Rosenberg order the
set `C(S)` of root configurations by coalescence and show that it is a bounded lattice whose
maximal chains are the labeled histories of `S` (Proposition 1, Proposition 2 and Theorem 3 of
the preprint).

## Encoding

* A labeled topology is given by one of its planar drawings, a `PlaneTree α`, as in
  `MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`. A node is addressed by its path
  from the root, a list of directions (`false` for the left child, `true` for the right child):
  `nodes`, `internalNodes`, `leafNodes`. The gene tree has the same labeled topology as the species
  tree, so its nodes carry the same addresses, and a gene lineage is named by the address of its
  immediate descendant node. The leaf labels play no further role.
* A realization of `G` in `S` (`Realization`) is a coalescent history in the sense of Degnan and
  Salter: each internal node `u` of `G` is placed on a branch of `S`, named by the species node at
  its lower end (`[]` names the root branch, above the root), so that the branch lies at or above
  the species node with the same leaves as `u` (the species node `u` itself), and the descendants
  of `u` are placed at or below the branch of `u`.
* The root configuration of a realization (`rootConfig`) is the set of lineages `x` (other than
  the gene root) formed below the root of `S`, because `x` is a leaf or is placed on a branch
  other than the root branch, whose parent is placed on the root branch. `rootConfigs t` is the set
  `C(S)` and `RootConfig t` the corresponding type.
* `a ≤ b` in `RootConfig t` when `b` is obtained from `a` by coalescing some (possibly no)
  lineages: a finite sequence of `CoalescenceStep`s, each replacing the two lineages above the
  children of an internal node `p` of `G` by the lineage above `p`.
* A labeled history (`labeledHistories`) lists the internal nodes of the topology, each exactly
  once, every node after all of its descendants.

## Main results

* `RootConfig.orderIso`: a root configuration is determined by the set of non-root internal nodes
  of `G` that have coalesced below the root of `S`; these sets are exactly the lower sets of the
  non-root internal nodes ordered by descent, and coalescence corresponds to inclusion.
* `RootConfig.instLattice`, `RootConfig.instBoundedOrder`: `C(S)` is a bounded lattice.
* `RootConfig.flagEquivHassePaths`, `RootConfig.hassePathsEquivLabeledHistories`: the maximal
  chains of `C(S)`, the directed paths from its least to its greatest element in its Hasse
  diagram, and the labeled histories of `S` are in bijection.
* `rootConfig_lattice_maxChains_labeledHistories`: the statement of the page, for `S` with at
  least two leaves.

The statements are for trees with at least two leaves, as the page's least and greatest
configurations need: a single leaf has no two lineages below its root. (For a single leaf the
definition gives the empty configuration only, while Disanto and Rosenberg count no configuration
at a leaf.)

## References

* E. Lappo and N. A. Rosenberg, "A lattice structure for ancestral configurations arising from
  the relationship between gene trees and species trees", Discrete Appl. Math. 343 (2024) 65–81;
  numbering as in arXiv:2111.10456v3, Section 2, Proposition 1, Proposition 2 and Theorem 3.
* F. Disanto and N. A. Rosenberg, "Enumeration of ancestral configurations for matching gene trees
  and species trees", J. Comput. Biol. 24 (2017) 831–850.
* J. H. Degnan and L. A. Salter, "Gene tree distributions under the coalescent process",
  Evolution 59 (2005) 24–37.
* M. Steel, *Phylogeny: Discrete and Random Processes in Evolution*, SIAM, 2016, p. 45 (labeled
  histories).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.AncestralConfiguration

open MathlibExt.Biology.Phylogenetics.TreeCount
open List

variable {α : Type*}

/-! ### Addresses of the nodes of a tree -/

/-- **The subtree at an address.** Let $t$ be a planar rooted binary tree. A node of $t$ is
addressed by its path from the root, a list of directions (`false` for the left child, `true` for
the right child). This is the subtree of $t$ rooted at the node with address $p$, or nothing when
$t$ has no node with address $p$. -/
def subtreeAt : PlaneTree α → List Bool → Option (PlaneTree α)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node l _, false :: p => subtreeAt l p
  | .node _ r, true :: p => subtreeAt r p

/-- **The nodes of a tree.** Let $t$ be a planar rooted binary tree. This is the finite set of
addresses of its nodes (paths from the root, `false` for left and `true` for right). -/
def nodes : PlaneTree α → Finset (List Bool)
  | .leaf _ => {[]}
  | .node l r => insert [] ((nodes l).image (false :: ·) ∪ (nodes r).image (true :: ·))

/-- **The internal nodes of a tree.** Let $t$ be a planar rooted binary tree. This is the finite
set of addresses of its internal nodes, those with two children. -/
def internalNodes : PlaneTree α → Finset (List Bool)
  | .leaf _ => ∅
  | .node l r =>
    insert [] ((internalNodes l).image (false :: ·) ∪ (internalNodes r).image (true :: ·))

/-- **The leaves of a tree.** Let $t$ be a planar rooted binary tree. This is the finite set of
addresses of its leaves. -/
def leafNodes : PlaneTree α → Finset (List Bool)
  | .leaf _ => {[]}
  | .node l r => (leafNodes l).image (false :: ·) ∪ (leafNodes r).image (true :: ·)

theorem mem_nodes_iff : ∀ {t : PlaneTree α} {p : List Bool}, p ∈ nodes t ↔ (subtreeAt t p).isSome
  | .leaf _, [] => by simp [nodes, subtreeAt]
  | .leaf _, _ :: _ => by simp [nodes, subtreeAt]
  | .node l r, [] => by simp [nodes, subtreeAt]
  | .node l r, false :: p => by simp [nodes, subtreeAt, mem_nodes_iff]
  | .node l r, true :: p => by simp [nodes, subtreeAt, mem_nodes_iff]

theorem mem_internalNodes_iff : ∀ {t : PlaneTree α} {p : List Bool},
    p ∈ internalNodes t ↔ ∃ l r, subtreeAt t p = some (.node l r)
  | .leaf _, [] => by simp [internalNodes, subtreeAt]
  | .leaf _, _ :: _ => by simp [internalNodes, subtreeAt]
  | .node l r, [] => by simp [internalNodes, subtreeAt]
  | .node l r, false :: p => by simp [internalNodes, subtreeAt, mem_internalNodes_iff]
  | .node l r, true :: p => by simp [internalNodes, subtreeAt, mem_internalNodes_iff]

theorem mem_leafNodes_iff : ∀ {t : PlaneTree α} {p : List Bool},
    p ∈ leafNodes t ↔ ∃ a, subtreeAt t p = some (.leaf a)
  | .leaf _, [] => by simp [leafNodes, subtreeAt]
  | .leaf _, _ :: _ => by simp [leafNodes, subtreeAt]
  | .node l r, [] => by simp [leafNodes, subtreeAt]
  | .node l r, false :: p => by simp [leafNodes, subtreeAt, mem_leafNodes_iff]
  | .node l r, true :: p => by simp [leafNodes, subtreeAt, mem_leafNodes_iff]

theorem subtreeAt_append : ∀ (t : PlaneTree α) (p q : List Bool),
    subtreeAt t (p ++ q) = (subtreeAt t p).bind fun s => subtreeAt s q
  | .leaf _, [], _ => rfl
  | .node _ _, [], _ => rfl
  | .leaf _, _ :: _, _ => rfl
  | .node l _, false :: p, q => subtreeAt_append l p q
  | .node _ r, true :: p, q => subtreeAt_append r p q


section Addresses

variable {t : PlaneTree α} {p q : List Bool}

theorem mem_nodes_iff_or : p ∈ nodes t ↔ p ∈ internalNodes t ∨ p ∈ leafNodes t := by
  rw [mem_nodes_iff, mem_internalNodes_iff, mem_leafNodes_iff]
  cases subtreeAt t p with
  | none => simp
  | some s => cases s <;> simp

theorem mem_nodes_of_mem_internalNodes (h : p ∈ internalNodes t) : p ∈ nodes t :=
  mem_nodes_iff_or.2 (Or.inl h)

theorem mem_nodes_of_mem_leafNodes (h : p ∈ leafNodes t) : p ∈ nodes t :=
  mem_nodes_iff_or.2 (Or.inr h)

theorem notMem_leafNodes_of_mem_internalNodes (h : p ∈ internalNodes t) : p ∉ leafNodes t := by
  obtain ⟨l, r, h⟩ := mem_internalNodes_iff.1 h
  rw [mem_leafNodes_iff]
  rintro ⟨a, ha⟩
  rw [h] at ha
  cases ha

theorem append_singleton_mem_nodes (h : p ∈ internalNodes t) (b : Bool) : p ++ [b] ∈ nodes t := by
  obtain ⟨l, r, h⟩ := mem_internalNodes_iff.1 h
  rw [mem_nodes_iff, subtreeAt_append, h]
  cases b <;> cases l <;> cases r <;> rfl

theorem mem_internalNodes_of_append_cons_mem_nodes {b : Bool} (h : p ++ b :: q ∈ nodes t) :
    p ∈ internalNodes t := by
  rw [mem_nodes_iff, subtreeAt_append] at h
  rw [mem_internalNodes_iff]
  cases hs : subtreeAt t p with
  | none => simp [hs] at h
  | some s =>
    cases s with
    | leaf a => simp [hs, subtreeAt] at h
    | node l r => exact ⟨l, r, rfl⟩

theorem dropLast_mem_internalNodes (h : p ∈ nodes t) (hp : p ≠ []) :
    p.dropLast ∈ internalNodes t := by
  rw [← dropLast_append_getLast hp] at h
  exact mem_internalNodes_of_append_cons_mem_nodes h

theorem mem_nodes_of_prefix (h : q ∈ nodes t) (hpq : p <+: q) : p ∈ nodes t := by
  obtain ⟨r, rfl⟩ := hpq
  rw [mem_nodes_iff, subtreeAt_append] at h
  rw [mem_nodes_iff]
  cases hs : subtreeAt t p <;> simp_all

theorem mem_internalNodes_of_prefix_of_ne (h : q ∈ nodes t) (hpq : p <+: q) (hne : p ≠ q) :
    p ∈ internalNodes t := by
  obtain ⟨r, rfl⟩ := hpq
  cases r with
  | nil => simp at hne
  | cons b r => exact mem_internalNodes_of_append_cons_mem_nodes h

theorem eq_of_mem_leafNodes_of_prefix (hp : p ∈ leafNodes t) (hq : q ∈ nodes t)
    (hpq : p <+: q) : p = q := by
  by_contra hne
  exact notMem_leafNodes_of_mem_internalNodes (mem_internalNodes_of_prefix_of_ne hq hpq hne) hp

theorem nil_mem_internalNodes_node (l r : PlaneTree α) : [] ∈ internalNodes (.node l r) := by
  simp [internalNodes]

theorem nil_notMem_leafNodes_node (l r : PlaneTree α) : [] ∉ leafNodes (.node l r) := by
  simp [leafNodes]

theorem singleton_mem_nodes_node (l r : PlaneTree α) (b : Bool) : [b] ∈ nodes (.node l r) :=
  append_singleton_mem_nodes (p := []) (nil_mem_internalNodes_node l r) b

end Addresses

/-! ### Internal nodes ordered by descent -/

/-- **The internal nodes of a tree, ordered by descent.** Let $t$ be a planar rooted binary tree.
This is the type of its internal nodes (given by their addresses), with $u \le v$ when $u$ is a
descendant of $v$ or $u = v$, that is, when the address of $v$ is a prefix of the address of
$u$. -/
def InternalNode (t : PlaneTree α) : Type := {u : List Bool // u ∈ internalNodes t}

namespace InternalNode

variable {t : PlaneTree α}

instance : PartialOrder (InternalNode t) where
  le u v := v.1 <+: u.1
  le_refl u := prefix_refl u.1
  le_trans _ _ _ huv hvw := hvw.trans huv
  le_antisymm u v huv hvu :=
    Subtype.ext (hvu.eq_of_length (le_antisymm hvu.length_le huv.length_le))

instance : Fintype (InternalNode t) := inferInstanceAs (Fintype {u // u ∈ internalNodes t})

instance : DecidableEq (InternalNode t) := inferInstanceAs (DecidableEq {u // u ∈ internalNodes t})

instance : DecidableLE (InternalNode t) := fun u v => inferInstanceAs (Decidable (v.1 <+: u.1))

instance : DecidableLT (InternalNode t) := decidableLTOfDecidableLE

theorem le_iff {u v : InternalNode t} : u ≤ v ↔ v.1 <+: u.1 :=
  Iff.rfl

theorem ext {u v : InternalNode t} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

end InternalNode

/-- **The non-root internal nodes of a tree, ordered by descent.** Let $t$ be a planar rooted
binary tree. This is the type of its internal nodes other than the root, with $u \le v$ when $u$
is a descendant of $v$ or $u = v$. -/
abbrev NonRootNode (t : PlaneTree α) : Type := {u : InternalNode t // u.1 ≠ []}

theorem NonRootNode.le_iff {t : PlaneTree α} {u v : NonRootNode t} : u ≤ v ↔ v.1.1 <+: u.1.1 :=
  Iff.rfl

theorem NonRootNode.ext {t : PlaneTree α} {u v : NonRootNode t} (h : u.1.1 = v.1.1) : u = v :=
  Subtype.ext (Subtype.ext h)

/-! ### Realizations and root ancestral configurations -/

/-- **Realizations of a gene tree in a species tree with the same labeled topology.** Let $t$ be
a planar rooted binary tree, the common labeled topology of a species tree $S$ and of a gene tree
$G$ with one gene copy per species, so that the nodes of $G$ and of $S$ carry the same addresses.
A realization of $G$ in $S$ (a coalescent history) places each internal node $u$ of $G$ on a
branch of $S$, named by the species node at its lower end (the root branch, above the root of
$S$, is named by the empty address), such that

* the branch of $u$ is the branch directly above the species node $u$, whose leaves are the
  leaves of $u$, or a branch further up toward the root (its name is a prefix of the address of
  $u$);
* if $v$ is a descendant of $u$ in $G$, then the branch of $v$ is the branch of $u$ or a branch
  below it (the name of the branch of $u$ is a prefix of that of $v$). -/
structure Realization (t : PlaneTree α) where
  /-- The branch of the species tree on which each internal node of the gene tree is placed,
  named by the address of the species node at its lower end; `[]` names the root branch. -/
  branch : internalNodes t → List Bool
  /-- A gene node is placed at or above the species node with the same leaves. -/
  branch_prefix : ∀ u, branch u <+: u.1
  /-- A descendant of a gene node is placed at or below the branch of that node. -/
  branch_mono : ∀ u v : internalNodes t, u.1 <+: v.1 → branch u <+: branch v

namespace Realization

variable {t : PlaneTree α}

/-- **Lineages formed below the root of the species tree.** Let $R$ be a realization of a gene
tree in a species tree with the same labeled topology. The lineage of the gene tree above its node
$x$ is formed strictly below the root of the species tree when $x$ is a leaf, or $x$ is an internal
node placed on a branch other than the root branch. -/
def FormedBelowRoot (R : Realization t) (x : List Bool) : Prop :=
  x ∈ leafNodes t ∨ ∃ h : x ∈ internalNodes t, R.branch ⟨x, h⟩ ≠ []

theorem branch_nil (R : Realization t) (h : [] ∈ internalNodes t) : R.branch ⟨[], h⟩ = [] :=
  prefix_nil.1 (R.branch_prefix ⟨[], h⟩)

end Realization

open Classical in
/-- **The root ancestral configuration of a realization.** Let $R$ be a realization of a gene
tree $G$ in a species tree $S$ with the same labeled topology $t$. Its root ancestral
configuration is the set of gene lineages present just below the root of $S$, each named by the
address of its immediate descendant node of $G$: the nodes $x$ of $G$ other than its root whose
lineage is formed below the root of $S$ (`Realization.FormedBelowRoot`) while the parent of $x$
is not, that is, is placed on the root branch. -/
noncomputable def rootConfig {t : PlaneTree α} (R : Realization t) : Finset (List Bool) :=
  (nodes t).filter fun x => x ≠ [] ∧ R.FormedBelowRoot x ∧ ¬ R.FormedBelowRoot x.dropLast

/-- **Root ancestral configurations of a matching pair.** Let $t$ be a planar rooted binary tree,
the common labeled topology of a species tree $S$ and a gene tree $G$. This is the set $C(S)$ of
root ancestral configurations of $(G, S)$: the root configurations of all realizations of $G$ in
$S$. -/
noncomputable def rootConfigs (t : PlaneTree α) : Set (Finset (List Bool)) :=
  Set.range (rootConfig (t := t))

/-- **One coalescence of lineages.** Let $t$ be the common labeled topology of a gene tree $G$
and a species tree, and let $a$, $b$ be sets of gene lineages, each named by the address of its
immediate descendant node of $G$. Then $b$ is obtained from $a$ by one coalescence when, for some
internal node $p$ of $G$, the set $a$ contains the two lineages above the children of $p$ and $b$
replaces them by the lineage above $p$. -/
def CoalescenceStep (t : PlaneTree α) (a b : Finset (List Bool)) : Prop :=
  ∃ p ∈ internalNodes t, p ++ [false] ∈ a ∧ p ++ [true] ∈ a ∧
    b = insert p ((a.erase (p ++ [false])).erase (p ++ [true]))

instance {t : PlaneTree α} {a b : Finset (List Bool)} : Decidable (CoalescenceStep t a b) := by
  unfold CoalescenceStep
  infer_instance

/-! ### Root configurations and lower sets of non-root internal nodes -/

section LowerSets

variable {t : PlaneTree α}

/-- **Addresses of a set of non-root internal nodes.** Let $t$ be a planar rooted binary tree and
$D$ a set of non-root internal nodes of $t$ closed under taking descendants. This is the set of
addresses of the nodes of $D$. -/
def addrSet (D : LowerSet (NonRootNode t)) : Set (List Bool) :=
  {x | ∃ u ∈ D, u.1.1 = x}

theorem mem_addrSet {D : LowerSet (NonRootNode t)} {u : NonRootNode t} :
    u.1.1 ∈ addrSet D ↔ u ∈ D :=
  ⟨fun ⟨_, hw, hwu⟩ => NonRootNode.ext hwu ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩

theorem ne_nil_of_mem_addrSet {D : LowerSet (NonRootNode t)} {x : List Bool}
    (hx : x ∈ addrSet D) : x ≠ [] := by
  obtain ⟨u, -, rfl⟩ := hx
  exact u.2

theorem mem_internalNodes_of_mem_addrSet {D : LowerSet (NonRootNode t)} {x : List Bool}
    (hx : x ∈ addrSet D) : x ∈ internalNodes t := by
  obtain ⟨u, -, rfl⟩ := hx
  exact u.1.2

-- An internal descendant of a node of a lower set is in the lower set.
theorem mem_addrSet_of_prefix {D : LowerSet (NonRootNode t)} {x y : List Bool}
    (hx : x ∈ addrSet D) (hy : y ∈ internalNodes t) (hxy : x <+: y) : y ∈ addrSet D := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hy0 : y ≠ [] := fun h => u.2 (prefix_nil.1 (h ▸ hxy))
  exact ⟨⟨⟨y, hy⟩, hy0⟩, D.lower (NonRootNode.le_iff.2 hxy) hu, rfl⟩

open Classical in
/-- **The cut of a lower set of non-root internal nodes.** Let $t$ be the common labeled
topology of a gene tree and a species tree, and let $D$ be a set of non-root internal nodes closed
under taking descendants. These are the gene lineages present just below the root of the species
tree when exactly the nodes of $D$ coalesce below it: the nodes $x$ other than the root that are
leaves or in $D$, and whose parent is not in $D$. -/
noncomputable def cutOf (D : LowerSet (NonRootNode t)) : Finset (List Bool) :=
  (nodes t).filter fun x => x ≠ [] ∧ (x ∈ leafNodes t ∨ x ∈ addrSet D) ∧ x.dropLast ∉ addrSet D

theorem mem_cutOf {D : LowerSet (NonRootNode t)} {x : List Bool} :
    x ∈ cutOf D ↔ x ∈ nodes t ∧ x ≠ [] ∧ (x ∈ leafNodes t ∨ x ∈ addrSet D) ∧
      x.dropLast ∉ addrSet D := by
  simp [cutOf]

/-- **The lower set of a set of lineages.** Let $t$ be the common labeled topology of a gene tree
and a species tree, and $c$ a set of gene lineages, named by the addresses of their immediate
descendant nodes. This is the set of non-root internal nodes of the gene tree that lie at or below
a lineage of $c$; it is closed under taking descendants. -/
def lowerSetOf (c : Finset (List Bool)) : LowerSet (NonRootNode t) :=
  ⟨{u | ∃ x ∈ c, x <+: u.1.1}, fun _ _ hvu ⟨x, hx, hxu⟩ => ⟨x, hx, hxu.trans hvu⟩⟩

theorem mem_lowerSetOf {c : Finset (List Bool)} {u : NonRootNode t} :
    u ∈ lowerSetOf c ↔ ∃ x ∈ c, x <+: u.1.1 :=
  Iff.rfl

theorem lowerSetOf_cutOf (D : LowerSet (NonRootNode t)) : lowerSetOf (cutOf D) = D := by
  ext u
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_lowerSetOf]
  constructor
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨-, hx0, hxD, -⟩ := mem_cutOf.1 hx
    rcases hxD with hxl | hxD
    · exact absurd (eq_of_mem_leafNodes_of_prefix hxl (mem_nodes_of_mem_internalNodes u.1.2) hxu
        ▸ hxl) (notMem_leafNodes_of_mem_internalNodes u.1.2)
    · exact mem_addrSet.1 (mem_addrSet_of_prefix hxD u.1.2 hxu)
  · intro hu
    have hex : ∃ k, u.1.1.take k ∈ addrSet D := ⟨u.1.1.length, by
      rw [take_length]; exact mem_addrSet.2 hu⟩
    classical
    set k := Nat.find hex
    have hkD : u.1.1.take k ∈ addrSet D := Nat.find_spec hex
    have hklen : k ≤ u.1.1.length := Nat.find_min' hex (by rw [take_length]; exact mem_addrSet.2 hu)
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, take_zero] at hkD
      exact ne_nil_of_mem_addrSet hkD rfl
    refine ⟨u.1.1.take k, mem_cutOf.2 ⟨mem_nodes_of_prefix
      (mem_nodes_of_mem_internalNodes u.1.2) (take_prefix _ _), ne_nil_of_mem_addrSet hkD,
      Or.inr hkD, ?_⟩, take_prefix _ _⟩
    have hdrop : (u.1.1.take k).dropLast = u.1.1.take (k - 1) := by
      rw [dropLast_eq_take, length_take, take_take, min_eq_left hklen]
      congr 1
      omega
    rw [hdrop]
    exact Nat.find_min hex (by omega)

theorem cutOf_injective : Function.Injective (cutOf (t := t)) := fun D D' h => by
  rw [← lowerSetOf_cutOf D, ← lowerSetOf_cutOf D', h]

open Classical in
/-- **The realization of a lower set of non-root internal nodes.** Let $t$ be the common labeled
topology of a gene tree and a species tree, and $D$ a set of non-root internal nodes closed under
taking descendants. In this realization each node of $D$ is placed on the branch directly above
the species node with the same leaves, and every other internal node on the root branch. -/
noncomputable def realizationOf (D : LowerSet (NonRootNode t)) : Realization t where
  branch u := if u.1 ∈ addrSet D then u.1 else []
  branch_prefix u := by split_ifs <;> simp
  branch_mono u v huv := by
    by_cases hu : u.1 ∈ addrSet D
    · have hv : v.1 ∈ addrSet D := mem_addrSet_of_prefix hu v.2 huv
      simp only [hu, hv, ite_true]
      exact huv
    · simp only [hu, ite_false]
      exact nil_prefix

theorem formedBelowRoot_realizationOf {D : LowerSet (NonRootNode t)} {x : List Bool} :
    (realizationOf D).FormedBelowRoot x ↔ x ∈ leafNodes t ∨ x ∈ addrSet D := by
  unfold Realization.FormedBelowRoot
  constructor
  · rintro (hl | ⟨hx, hb⟩)
    · exact Or.inl hl
    · by_cases hD : x ∈ addrSet D
      · exact Or.inr hD
      · simp [realizationOf, hD] at hb
  · rintro (hl | hD)
    · exact Or.inl hl
    · exact Or.inr ⟨mem_internalNodes_of_mem_addrSet hD, by
        simp [realizationOf, hD, ne_nil_of_mem_addrSet hD]⟩

theorem rootConfig_realizationOf (D : LowerSet (NonRootNode t)) :
    rootConfig (realizationOf D) = cutOf D := by
  ext x
  simp only [rootConfig, Finset.mem_filter, mem_cutOf, formedBelowRoot_realizationOf, not_or]
  constructor
  · rintro ⟨hn, h0, hf, -, hd⟩
    exact ⟨hn, h0, hf, hd⟩
  · rintro ⟨hn, h0, hf, hd⟩
    exact ⟨hn, h0, hf, notMem_leafNodes_of_mem_internalNodes (dropLast_mem_internalNodes hn h0),
      hd⟩

/-- **The internal nodes a realization places below the root.** Let $R$ be a realization of a gene
tree in a species tree with the same labeled topology $t$. This is the set of non-root internal
nodes of the gene tree that $R$ places on branches other than the root branch; it is closed under
taking descendants. -/
def lowerSetOfRealization (R : Realization t) : LowerSet (NonRootNode t) :=
  ⟨{u | R.branch ⟨u.1.1, u.1.2⟩ ≠ []}, fun u v hvu hu hv => hu (by
    have := R.branch_mono ⟨u.1.1, u.1.2⟩ ⟨v.1.1, v.1.2⟩ (NonRootNode.le_iff.1 hvu)
    rw [show R.branch ⟨v.1.1, v.1.2⟩ = [] from hv] at this
    exact prefix_nil.1 this)⟩

theorem formedBelowRoot_iff (R : Realization t) {x : List Bool} :
    R.FormedBelowRoot x ↔ x ∈ leafNodes t ∨ x ∈ addrSet (lowerSetOfRealization R) := by
  unfold Realization.FormedBelowRoot
  constructor
  · rintro (hl | ⟨hx, hb⟩)
    · exact Or.inl hl
    · have hx0 : x ≠ [] := by
        rintro rfl
        exact hb (R.branch_nil hx)
      exact Or.inr ⟨⟨⟨x, hx⟩, hx0⟩, hb, rfl⟩
  · rintro (hl | ⟨u, hu, rfl⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨u.1.2, hu⟩

theorem rootConfig_eq_cutOf (R : Realization t) :
    rootConfig R = cutOf (lowerSetOfRealization R) := by
  ext x
  simp only [rootConfig, Finset.mem_filter, mem_cutOf, formedBelowRoot_iff, not_or]
  constructor
  · rintro ⟨hn, h0, hf, -, hd⟩
    exact ⟨hn, h0, hf, hd⟩
  · rintro ⟨hn, h0, hf, hd⟩
    exact ⟨hn, h0, hf, notMem_leafNodes_of_mem_internalNodes (dropLast_mem_internalNodes hn h0),
      hd⟩

theorem rootConfigs_eq_range_cutOf : rootConfigs t = Set.range (cutOf (t := t)) := by
  ext c
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨lowerSetOfRealization R, (rootConfig_eq_cutOf R).symm⟩
  · rintro ⟨D, rfl⟩
    exact ⟨realizationOf D, rootConfig_realizationOf D⟩

theorem mem_rootConfigs_iff {c : Finset (List Bool)} :
    c ∈ rootConfigs t ↔ ∃ D : LowerSet (NonRootNode t), cutOf D = c := by
  rw [rootConfigs_eq_range_cutOf]
  rfl

theorem lowerSetOf_le_of_coalescenceStep {a b : Finset (List Bool)}
    (h : CoalescenceStep t a b) : lowerSetOf (t := t) a ≤ lowerSetOf b := by
  obtain ⟨p, -, -, -, rfl⟩ := h
  rintro u ⟨x, hx, hxu⟩
  by_cases hx0 : x = p ++ [false]
  · exact ⟨p, Finset.mem_insert_self _ _, (prefix_append p [false]).trans (hx0 ▸ hxu)⟩
  by_cases hx1 : x = p ++ [true]
  · exact ⟨p, Finset.mem_insert_self _ _, (prefix_append p [true]).trans (hx1 ▸ hxu)⟩
  exact ⟨x, by simp [hx, hx0, hx1], hxu⟩

theorem lowerSetOf_le_of_reflTransGen {a b : Finset (List Bool)}
    (h : Relation.ReflTransGen (CoalescenceStep t) a b) : lowerSetOf (t := t) a ≤ lowerSetOf b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (lowerSetOf_le_of_coalescenceStep hbc)

theorem coalescenceStep_cutOf_of_covBy {A B : LowerSet (NonRootNode t)} (h : A ⋖ B) :
    CoalescenceStep t (cutOf A) (cutOf B) := by
  obtain ⟨w, hwA, hB⟩ := LowerSet.exists_coe_eq_insert_of_covBy h
  have hqi : w.1.1 ∈ internalNodes t := w.1.2
  have hq0 : w.1.1 ≠ [] := w.2
  have haddrB : addrSet B = insert w.1.1 (addrSet A) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← SetLike.mem_coe, hB] at hu
      rcases hu with rfl | hu
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨w, by rw [← SetLike.mem_coe, hB]; exact Set.mem_insert _ _, rfl⟩
      · exact ⟨u, by rw [← SetLike.mem_coe, hB]; exact Set.mem_insert_of_mem _ hu, rfl⟩
  have hqA : w.1.1 ∉ addrSet A := fun h => hwA (mem_addrSet.1 h)
  have hchild : ∀ b : Bool, w.1.1 ++ [b] ∈ cutOf A := by
    intro b
    have hc : w.1.1 ++ [b] ∈ nodes t := append_singleton_mem_nodes hqi b
    refine mem_cutOf.2 ⟨hc, by simp, ?_, by simpa using hqA⟩
    rcases mem_nodes_iff_or.1 hc with hci | hcl
    · right
      have hcB : w.1.1 ++ [b] ∈ addrSet B :=
        mem_addrSet_of_prefix (haddrB ▸ Set.mem_insert _ _) hci (prefix_append _ _)
      rw [haddrB] at hcB
      rcases hcB with hcB | hcB
      · simp at hcB
      · exact hcB
    · exact Or.inl hcl
  refine ⟨w.1.1, hqi, hchild false, hchild true, ?_⟩
  ext x
  rw [mem_cutOf, haddrB, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase, mem_cutOf]
  by_cases hxq : x = w.1.1
  · subst hxq
    simp only [true_or, iff_true]
    refine ⟨mem_nodes_of_mem_internalNodes hqi, hq0, Or.inr (Set.mem_insert _ _), ?_⟩
    rintro (h | h)
    · have := congrArg List.length h
      rw [length_dropLast] at this
      have : 0 < w.1.1.length := length_pos_iff.2 hq0
      omega
    · exact hqA (mem_addrSet_of_prefix h hqi (dropLast_prefix _))
  · have hchild_iff : (x ≠ [] ∧ x.dropLast = w.1.1) ↔
        (x = w.1.1 ++ [false] ∨ x = w.1.1 ++ [true]) := by
      constructor
      · rintro ⟨hx0, hxd⟩
        rw [← dropLast_append_getLast hx0, hxd]
        cases x.getLast hx0 <;> simp
      · rintro (rfl | rfl) <;> simp
    simp only [hxq, false_or, Set.mem_insert_iff]
    by_cases hxc : x ≠ [] ∧ x.dropLast = w.1.1
    · have h01 := hchild_iff.1 hxc
      constructor
      · rintro ⟨-, -, -, hd⟩
        exact absurd (Or.inl hxc.2) hd
      · rintro ⟨h1, h0, -⟩
        rcases h01 with h | h
        · exact absurd h h0
        · exact absurd h h1
    · have h01 : x ≠ w.1.1 ++ [true] ∧ x ≠ w.1.1 ++ [false] := by
        constructor <;> intro h <;> exact hxc (hchild_iff.2 (by simp [h]))
      simp only [h01, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨hn, hx0, hxl, hd⟩
        exact ⟨hn, hx0, hxl, fun h => hd (Or.inr h)⟩
      · rintro ⟨hn, hx0, hxl, hd⟩
        exact ⟨hn, hx0, hxl, fun h => h.elim (fun h => hxc ⟨hx0, h⟩) hd⟩

end LowerSets

/-! ### The lattice of root configurations -/

/-- **Root ancestral configurations as a type.** Let $t$ be the common labeled topology of a
species tree $S$ and a gene tree $G$. This is the set $C(S)$ of root ancestral configurations
(`rootConfigs`) as a type, ordered by coalescence: $a \le b$ when $b$ is obtained from $a$ by
coalescing some (possibly no) lineages, that is, by a finite sequence of `CoalescenceStep`s
(`RootConfig.le_iff_reflTransGen`). -/
def RootConfig (t : PlaneTree α) : Type := {c : Finset (List Bool) // c ∈ rootConfigs t}

instance {t : PlaneTree α} : Finite (LowerSet (NonRootNode t)) :=
  Finite.of_injective (fun D : LowerSet (NonRootNode t) => (D : Set (NonRootNode t)))
    SetLike.coe_injective

namespace RootConfig

variable {t : PlaneTree α}

theorem ext {a b : RootConfig t} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

theorem exists_cutOf_eq (a : RootConfig t) : ∃ D : LowerSet (NonRootNode t), cutOf D = a.1 :=
  mem_rootConfigs_iff.1 a.2

theorem cutOf_lowerSetOf (a : RootConfig t) : cutOf (lowerSetOf (t := t) a.1) = a.1 := by
  obtain ⟨D, hD⟩ := a.exists_cutOf_eq
  rw [← hD, lowerSetOf_cutOf]

theorem reflTransGen_iff (a b : RootConfig t) :
    Relation.ReflTransGen (CoalescenceStep t) a.1 b.1 ↔
      lowerSetOf (t := t) a.1 ≤ lowerSetOf b.1 := by
  refine ⟨lowerSetOf_le_of_reflTransGen, fun h => ?_⟩
  classical
  let : Fintype (LowerSet (NonRootNode t)) := Fintype.ofFinite _
  let := Fintype.toLocallyFiniteOrder (α := LowerSet (NonRootNode t))
  rw [← a.cutOf_lowerSetOf, ← b.cutOf_lowerSetOf]
  exact (le_iff_reflTransGen_covBy.1 h).lift cutOf fun _ _ h => coalescenceStep_cutOf_of_covBy h

/-- Root configurations are ordered by coalescence: `a ≤ b` when `b` is obtained from `a` by a
finite sequence of coalescences. -/
instance instPartialOrder : PartialOrder (RootConfig t) where
  le a b := Relation.ReflTransGen (CoalescenceStep t) a.1 b.1
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm a b hab hba := by
    refine ext ?_
    rw [← a.cutOf_lowerSetOf, ← b.cutOf_lowerSetOf,
      le_antisymm ((reflTransGen_iff a b).1 hab) ((reflTransGen_iff b a).1 hba)]

theorem le_iff_reflTransGen {a b : RootConfig t} :
    a ≤ b ↔ Relation.ReflTransGen (CoalescenceStep t) a.1 b.1 :=
  Iff.rfl

/-- **Root configurations are lower sets of non-root internal nodes.** Let $t$ be the common
labeled topology of a species tree $S$ and a gene tree $G$. Sending a root configuration to the
set of non-root internal nodes of $G$ at or below its lineages is an order isomorphism from
$C(S)$, ordered by coalescence, onto the lattice of lower sets of the non-root internal nodes of
$G$ ordered by descent; its inverse sends a lower set $D$ to its cut (`cutOf`), the lineages just
below the root of $S$ when exactly the nodes of $D$ coalesce below it. -/
noncomputable def orderIso (t : PlaneTree α) : RootConfig t ≃o LowerSet (NonRootNode t) where
  toFun a := lowerSetOf a.1
  invFun D := ⟨cutOf D, mem_rootConfigs_iff.2 ⟨D, rfl⟩⟩
  left_inv a := ext a.cutOf_lowerSetOf
  right_inv D := lowerSetOf_cutOf D
  map_rel_iff' := (reflTransGen_iff _ _).symm

theorem coe_orderIso_symm (D : LowerSet (NonRootNode t)) : ((orderIso t).symm D).1 = cutOf D :=
  rfl

instance : Finite (RootConfig t) :=
  Finite.of_equiv _ (orderIso t).symm.toEquiv

/-- **Root configurations form a lattice**, with the lattice operations transported from the
lower sets of non-root internal nodes (`RootConfig.orderIso`). -/
noncomputable instance instLattice : Lattice (RootConfig t) :=
  (orderIso t).symm.toGaloisInsertion.liftLattice

/-- **Root configurations form a bounded lattice**, with least and greatest elements transported
from the lower sets of non-root internal nodes (`RootConfig.orderIso`). -/
noncomputable instance instBoundedOrder : BoundedOrder (RootConfig t) :=
  (orderIso t).symm.toGaloisInsertion.liftBoundedOrder

theorem coe_bot_node (l r : PlaneTree α) :
    (⊥ : RootConfig (.node l r)).1 = leafNodes (.node l r) := by
  rw [← (orderIso _).symm.map_bot, coe_orderIso_symm]
  ext x
  rw [mem_cutOf]
  have h0 : addrSet (⊥ : LowerSet (NonRootNode (.node l r))) = ∅ := by
    ext x
    simp [addrSet]
  simp only [h0, Set.mem_empty_iff_false, or_false, not_false_eq_true, and_true]
  constructor
  · exact fun h => h.2.2
  · intro h
    exact ⟨mem_nodes_of_mem_leafNodes h, fun h0 => nil_notMem_leafNodes_node l r (h0 ▸ h), h⟩

theorem coe_top_node (l r : PlaneTree α) :
    (⊤ : RootConfig (.node l r)).1 = {[false], [true]} := by
  rw [← (orderIso _).symm.map_top, coe_orderIso_symm]
  ext x
  rw [mem_cutOf]
  have h1 : addrSet (⊤ : LowerSet (NonRootNode (.node l r))) =
      {x | x ∈ internalNodes (.node l r) ∧ x ≠ []} := by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨u.1.2, u.2⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨⟨⟨x, hx⟩, hx0⟩, LowerSet.mem_top, rfl⟩
  simp only [h1, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hx0, -, hd⟩
    have hd0 : x.dropLast = [] := by
      by_contra h
      exact hd ⟨dropLast_mem_internalNodes hn hx0, h⟩
    rw [← dropLast_append_getLast hx0, hd0]
    cases x.getLast hx0 <;> simp
  · rintro (rfl | rfl) <;>
      exact ⟨singleton_mem_nodes_node l r _, by simp,
        (mem_nodes_iff_or.1 (singleton_mem_nodes_node l r _)).symm.imp_right fun h => ⟨h, by simp⟩,
        by simp⟩

end RootConfig

/-! ### Labeled histories and maximal chains -/

/-- **Labeled histories.** Let $t$ be a planar rooted binary tree. A labeled history of $t$ is a
linear ordering of its internal nodes compatible with ancestry: a list of the internal nodes of
$t$ in which every internal node occurs exactly once and no node occurs before one of its proper
descendants (if $u$ comes before $v$, then $v$ is not a proper descendant of $u$). The list
records the order of the coalescences forward from the leaves, so the root comes last. -/
def labeledHistories (t : PlaneTree α) : Set (List (InternalNode t)) :=
  {h | h.Nodup ∧ (∀ u, u ∈ h) ∧ h.Pairwise fun u v => ¬ v < u}

instance {t : PlaneTree α} : DecidablePred (· ∈ labeledHistories t) := fun h =>
  inferInstanceAs (Decidable (h.Nodup ∧ (∀ u, u ∈ h) ∧ h.Pairwise fun u v => ¬ v < u))

theorem labeledHistories_eq_linearExtensionLists (t : PlaneTree α) :
    labeledHistories t = linearExtensionLists (InternalNode t) :=
  rfl

/-- The root of a tree with at least two leaves, as an internal node. -/
def InternalNode.root (l r : PlaneTree α) : InternalNode (.node l r) :=
  ⟨[], nil_mem_internalNodes_node l r⟩

theorem InternalNode.isTop_root (l r : PlaneTree α) : IsTop (InternalNode.root l r) :=
  fun _ => nil_prefix

theorem InternalNode.ne_nil_iff_ne_root {l r : PlaneTree α} (u : InternalNode (.node l r)) :
    u.1 ≠ [] ↔ u ≠ InternalNode.root l r :=
  ⟨fun h hu => h (hu ▸ rfl), fun h hu => h (InternalNode.ext hu)⟩

namespace RootConfig

/-- **Maximal chains of root configurations are Hasse paths.** Let $t$ be the common labeled
topology of a species tree $S$ and a gene tree. The maximal chains of the lattice $C(S)$ of root
configurations are in bijection with the directed paths from its least to its greatest element in
its Hasse diagram, a maximal chain being the set of vertices of its path. -/
noncomputable def flagEquivHassePaths (t : PlaneTree α) :
    Flag (RootConfig t) ≃ hassePaths (RootConfig t) :=
  Flag.equivHassePaths

/-- **Hasse paths of root configurations are labeled histories.** Let $S$ be a species tree with
at least two leaves and labeled topology `node l r`, with a gene tree of the same topology. The
directed paths from the least to the greatest element in the Hasse diagram of the lattice $C(S)$
of root configurations are in bijection with the labeled histories of $S$: each step of a path
coalesces two sibling lineages into their parent, a non-root internal node, and the path lists
these nodes, each after its descendants; the root comes last. -/
noncomputable def hassePathsEquivLabeledHistories (l r : PlaneTree α) :
    hassePaths (RootConfig (.node l r)) ≃ labeledHistories (.node l r) :=
  (flagEquivHassePaths _).symm.trans <|
    (Flag.map (orderIso _)).trans <|
      Flag.equivHassePaths.trans <|
        LowerSet.linearExtensionListsEquivHassePaths.symm.trans <|
          linearExtensionListsEquivOfIsTop (InternalNode.isTop_root l r) _
            InternalNode.ne_nil_iff_ne_root

end RootConfig

/-- **Root ancestral configurations form a lattice whose maximal chains are labeled histories**
(Lappo and Rosenberg, Proposition 1, Proposition 2 and Theorem 3). Let $S$ be a rooted binary
leaf-labeled species tree topology with at least two leaves, given as `node l r`, and let a gene
tree $G$ with the same labeled topology evolve in $S$, one gene copy per species. Order the set
$C(S)$ of root ancestral configurations by coalescence: $a \preceq b$ when $b$ is obtained from
$a$ by coalescing some (possibly no) lineages, each coalescence replacing the two lineages above
the children of an internal node of $G$ by the lineage above that node. Then

* $(C(S), \preceq)$ is a lattice: any two root configurations have a least upper bound and a
  greatest lower bound;
* it is bounded, its least element is the configuration of all leaf lineages, and its greatest
  element is the configuration of the two lineages immediately descended from the root;
* the maximal chains of $C(S)$ are in bijection with the directed paths from the least to the
  greatest element in the Hasse diagram of $C(S)$, and these paths are in bijection with the
  labeled histories of $S$, the linear orderings of its internal nodes compatible with
  ancestry. -/
theorem rootConfig_lattice_maxChains_labeledHistories (l r : PlaneTree α) :
    (∀ a b : RootConfig (.node l r),
      a ≤ b ↔ Relation.ReflTransGen (CoalescenceStep (.node l r)) a.1 b.1) ∧
    (∀ a b : RootConfig (.node l r), IsLUB {a, b} (a ⊔ b) ∧ IsGLB {a, b} (a ⊓ b)) ∧
    (⊥ : RootConfig (.node l r)).1 = leafNodes (.node l r) ∧
    (⊤ : RootConfig (.node l r)).1 = {[false], [true]} ∧
    Nonempty (Flag (RootConfig (.node l r)) ≃ hassePaths (RootConfig (.node l r))) ∧
    Nonempty (hassePaths (RootConfig (.node l r)) ≃ labeledHistories (.node l r)) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => ⟨isLUB_pair, isGLB_pair⟩, RootConfig.coe_bot_node l r,
    RootConfig.coe_top_node l r, ⟨RootConfig.flagEquivHassePaths _⟩,
    ⟨RootConfig.hassePathsEquivLabeledHistories l r⟩⟩

end Domains.Biology.PopulationGenetics.AncestralConfiguration
