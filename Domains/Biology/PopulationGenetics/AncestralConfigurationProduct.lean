/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AncestralConfigurationLattice
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Data.Set.Card
public import Domains.Biology.Epidemiology.TransmissionTreeCount
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Bool.Count

/-!
# Cartesian product decomposition of the lattice of root ancestral configurations

Lappo and Rosenberg show that the Hasse diagram `D(S)` of the lattice `C(S)` of root ancestral
configurations of a matching gene tree and species tree `S` with root subtrees `S|_{r_ℓ}` and
`S|_{r_r}` is the Cartesian product of the diagrams of the root subtrees, each with one node
appended above its maximal node (Theorem 6), and derive from it the recurrence for the number of
root configurations, a description of all these diagrams (Proposition 7) and the number of
maximal chains when one root subtree is a caterpillar (Proposition 8). They also describe the
lattice `C(G, S)` of a gene tree `G` and a species tree `S` with different topologies inside the
lattice `C(G, G)` (Proposition 10, Theorem 11 and Corollary 12). This file states and proves all
of these results.

## Encoding

* Trees, nodes, realizations and root configurations are as in
  `Domains.Biology.PopulationGenetics.AncestralConfigurationLattice`, which also defines the
  objects of the statements below: a labeled topology is a `PlaneTree α`, a node is addressed by
  its path from the root, `RootConfig t` is the lattice `C(S)` of root configurations of the
  matching pair with topology `t`, ordered by coalescence, and its Hasse diagram `D(S)` is its
  covering relation `⋖`.
* Lappo and Rosenberg, after Disanto and Rosenberg, give a single leaf no root configuration,
  whereas `RootConfig` gives it one, the empty configuration. `SubtreeRootConfig t` follows the
  source: it is `RootConfig t` for a tree with at least two leaves, and empty for a single leaf.
* For a partial order `P`, the Hasse diagram of `WithTop P` is the diagram of `P` with one new
  node `⊤`, and an edge to it from each maximal element of `P` (`WithTop.coe_covBy_coe`,
  `WithTop.coe_covBy_top`): for the lattice `C(S)`, whose only maximal element is its greatest
  element `m`, this is `\widehat{D(S)}`, with the edge `m → m'`, and for `P` empty it is a single
  node. By `Prod.covBy_iff`, the Hasse diagram of a product of partial orders is the Cartesian
  product of their diagrams; so the Hasse diagram of `WithTop P × WithTop Q` is
  `D(P) \widehat\square D(Q) = \widehat{D(P)} \square \widehat{D(Q)}`.
* `HatBoxGenerated` is the class of finite partial orders whose diagrams come from the empty
  digraph and the one-node digraph by repeated use of `\widehat\square` (Proposition 7).
* Maximal chains are Mathlib's `Flag`s, and a caterpillar is a tree each of whose internal nodes
  has a leaf as a child (`Domains.Biology.Epidemiology.TransmissionTrees.IsCaterpillar`, on the
  shape of the tree).
* For a gene tree `G` and a species tree `S` whose leaves carry the same labels, a realization of
  `G` in `S` (`Realization`) is a coalescent history in the sense of Degnan and Salter, read
  through addresses as `MatchingCoalescentHistory` is; `rootConfigsIn G S` is the set `C(G, S)`
  of root configurations of these realizations; `Antipodal S` relates the labels of leaves in
  different subtrees of the root of `S` (Definition 9); and `antipodalConfig G S` is the root
  configuration of `(G, G)` in which exactly the coalescences of non-antipodal pairs of lineages
  have happened (the configuration `𝐜` of Theorem 11). Lappo and Rosenberg describe `𝐜` as the
  configuration in which the non-antipodal pairs of leaves have coalesced; Definition 9 also calls
  two lineages antipodal when some leaves below them are, and their proof of Theorem 11 places
  below the root exactly the lineages formed by coalescences of non-antipodal lineages, as here.
  Read with pairs of leaves, such a configuration need not exist: for `G = ((a, b), (c, d))` and
  `S = ((a, c), (b, d))`, the leaves `a` and `c` are not antipodal but have no common lineage
  below the root of `G` other than its root.

## Main results

* `rootConfig_hasse_cartesianProduct`: the statement of Theorem 6, the recurrence
  `c(S) = (c(S|_{r_ℓ}) + 1) (c(S|_{r_r}) + 1)`, Propositions 7, 8 and 10, Theorem 11 and
  Corollary 12, for the encodings above.
* `RootConfig.prodOrderIso`, `RootConfig.covBy_iff_prodOrderIso`, `RootConfig.card_node`: for `S`
  with root subtrees `l` and `r`, the lattice `C(S)` is isomorphic to
  `WithTop (SubtreeRootConfig l) × WithTop (SubtreeRootConfig r)`, so its Hasse diagram is
  `\widehat{D(l)} \square \widehat{D(r)}`, and `c(S) = (c(l) + 1) (c(r) + 1)`.
* `mem_rootConfigsIn_iff_le`: for a gene tree with distinct labels and at least two leaves, the
  root configurations of `G` in `S` are those of `(G, G)` at or below `antipodalConfig G S`.

## References

* E. Lappo and N. A. Rosenberg, "A lattice structure for ancestral configurations arising from
  the relationship between gene trees and species trees", Discrete Appl. Math. 343 (2024) 65–81;
  numbering as in arXiv:2111.10456v3: Definition 4, Theorem 6 and Proposition 7 (Section 7),
  Proposition 8 (Section 8), Definition 9, Proposition 10, Theorem 11 and Corollary 12 (Section
  9).
* F. Disanto and N. A. Rosenberg, "Enumeration of ancestral configurations for matching gene trees
  and species trees", J. Comput. Biol. 24 (2017) 831–850; Section 2.3.1 (no configuration at a
  leaf), as in arXiv:1610.07549v1.
* J. H. Degnan and L. A. Salter, "Gene tree distributions under the coalescent process",
  Evolution 59 (2005) 24–37.
-/

/-! ### The decomposition for matching trees -/

public section

namespace Domains.Biology.PopulationGenetics.AncestralConfiguration

open MathlibExt.Biology.Phylogenetics.TreeCount MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree
open List

variable {α : Type*}

-- The non-root internal nodes of `node l r` are the internal nodes of `l` and those of `r`.
theorem cons_mem_internalNodes_node_false {l r : PlaneTree α} {p : List Bool} :
    false :: p ∈ internalNodes (.node l r) ↔ p ∈ internalNodes l := by
  simp [internalNodes]

theorem cons_mem_internalNodes_node_true {l r : PlaneTree α} {p : List Bool} :
    true :: p ∈ internalNodes (.node l r) ↔ p ∈ internalNodes r := by
  simp [internalNodes]

-- The internal nodes of the root subtrees, as non-root internal nodes of the tree.
private def nonRootNodeOfSum (l r : PlaneTree α) :
    InternalNode l ⊕ InternalNode r → NonRootNode (.node l r) :=
  Sum.elim (fun u => ⟨⟨false :: u.1, cons_mem_internalNodes_node_false.2 u.2⟩, cons_ne_nil _ _⟩)
    fun u => ⟨⟨true :: u.1, cons_mem_internalNodes_node_true.2 u.2⟩, cons_ne_nil _ _⟩

private theorem nonRootNodeOfSum_le_iff {l r : PlaneTree α} :
    ∀ x y : InternalNode l ⊕ InternalNode r, nonRootNodeOfSum l r x ≤ nonRootNodeOfSum l r y ↔ x ≤ y
  | .inl u, .inl v => by simp [nonRootNodeOfSum, InternalNode.le_iff, Sum.inl_le_inl_iff]
  | .inl u, .inr v => by simp [nonRootNodeOfSum, InternalNode.le_iff, Sum.not_inl_le_inr]
  | .inr u, .inl v => by simp [nonRootNodeOfSum, InternalNode.le_iff, Sum.not_inr_le_inl]
  | .inr u, .inr v => by simp [nonRootNodeOfSum, InternalNode.le_iff, Sum.inr_le_inr_iff]

private def nonRootNodeEmbedding (l r : PlaneTree α) :
    InternalNode l ⊕ InternalNode r ↪o NonRootNode (.node l r) :=
  OrderEmbedding.ofMapLEIff (nonRootNodeOfSum l r) nonRootNodeOfSum_le_iff

private theorem nonRootNodeEmbedding_surjective (l r : PlaneTree α) :
    Function.Surjective (nonRootNodeEmbedding l r) := by
  rintro ⟨⟨_ | ⟨b, p⟩, hw⟩, hw0⟩
  · exact absurd rfl hw0
  · cases b
    · exact ⟨.inl ⟨p, cons_mem_internalNodes_node_false.1 hw⟩, rfl⟩
    · exact ⟨.inr ⟨p, cons_mem_internalNodes_node_true.1 hw⟩, rfl⟩

private noncomputable def nonRootNodeOrderIso (l r : PlaneTree α) :
    InternalNode l ⊕ InternalNode r ≃o NonRootNode (.node l r) :=
  OrderIso.ofSurjective _ (nonRootNodeEmbedding_surjective l r)

-- A lower set of a disjoint sum of partial orders is a pair of lower sets.
private def lowerSetSumOrderIso (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    LowerSet (P ⊕ Q) ≃o LowerSet P × LowerSet Q where
  toFun s := (⟨Sum.inl ⁻¹' (s : Set (P ⊕ Q)), fun _ _ hba ha =>
      s.lower (Sum.inl_le_inl_iff.2 hba) ha⟩,
    ⟨Sum.inr ⁻¹' (s : Set (P ⊕ Q)), fun _ _ hba ha => s.lower (Sum.inr_le_inr_iff.2 hba) ha⟩)
  invFun st := ⟨{x | Sum.elim (· ∈ st.1) (· ∈ st.2) x}, by
    rintro (a | a) (b | b) hba ha
    · exact st.1.lower (Sum.inl_le_inl_iff.1 hba) ha
    · exact absurd hba Sum.not_inr_le_inl
    · exact absurd hba Sum.not_inl_le_inr
    · exact st.2.lower (Sum.inr_le_inr_iff.1 hba) ha⟩
  left_inv s := by
    ext (a | a) <;> rfl
  right_inv st := by
    ext a <;> rfl
  map_rel_iff' {s t} := by
    constructor
    · rintro ⟨h₁, h₂⟩ (a | a) ha
      · exact h₁ ha
      · exact h₂ ha
    · intro h
      exact ⟨fun a ha => h ha, fun a ha => h ha⟩

-- The non-root internal nodes in a lower set of internal nodes.
private def restrictNonRoot {t : PlaneTree α} (D : LowerSet (InternalNode t)) :
    LowerSet (NonRootNode t) :=
  ⟨{u | u.1 ∈ D}, fun _ _ hvu hu => D.lower hvu hu⟩

private theorem mem_restrictNonRoot {t : PlaneTree α} {D : LowerSet (InternalNode t)}
    {u : NonRootNode t} : u ∈ restrictNonRoot D ↔ u.1 ∈ D :=
  Iff.rfl

-- A lower set of non-root internal nodes, as a lower set of internal nodes.
private def extendNonRoot {t : PlaneTree α} (E : LowerSet (NonRootNode t)) :
    LowerSet (InternalNode t) :=
  ⟨{u | ∃ h : u.1 ≠ [], (⟨u, h⟩ : NonRootNode t) ∈ E}, fun _ _ hvu ⟨hu, huE⟩ =>
    ⟨fun hv => hu (prefix_nil.1 (hv ▸ InternalNode.le_iff.1 hvu)), E.lower hvu huE⟩⟩

private theorem mem_extendNonRoot {t : PlaneTree α} {E : LowerSet (NonRootNode t)}
    {u : InternalNode t} : u ∈ extendNonRoot E ↔ ∃ h : u.1 ≠ [], (⟨u, h⟩ : NonRootNode t) ∈ E :=
  Iff.rfl

private theorem restrictNonRoot_extendNonRoot {t : PlaneTree α} (E : LowerSet (NonRootNode t)) :
    restrictNonRoot (extendNonRoot E) = E :=
  SetLike.ext fun u => by
    rw [mem_restrictNonRoot, mem_extendNonRoot]
    exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨u.2, hu⟩⟩

private theorem extendNonRoot_restrictNonRoot {l r : PlaneTree α}
    {D : LowerSet (InternalNode (.node l r))} (hD : InternalNode.root l r ∉ D) :
    extendNonRoot (restrictNonRoot D) = D :=
  SetLike.ext fun u => by
    rw [mem_extendNonRoot]
    refine ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨fun h => hD ?_, hu⟩⟩
    rwa [show u = InternalNode.root l r from InternalNode.ext h] at hu

private theorem root_notMem_extendNonRoot {l r : PlaneTree α}
    (E : LowerSet (NonRootNode (.node l r))) : InternalNode.root l r ∉ extendNonRoot E :=
  fun h => (mem_extendNonRoot.1 h).1 rfl

private theorem eq_top_of_root_mem {l r : PlaneTree α} {D : LowerSet (InternalNode (.node l r))}
    (hD : InternalNode.root l r ∈ D) : D = ⊤ :=
  eq_top_iff.2 fun u _ => D.lower (InternalNode.isTop_root l r u) hD

-- For a tree with an internal root, a lower set of internal nodes is either all of them or a lower
-- set of non-root internal nodes.
private noncomputable def lowerSetNodeOrderIso (l r : PlaneTree α) :
    LowerSet (InternalNode (.node l r)) ≃o WithTop (LowerSet (NonRootNode (.node l r))) := by
  classical
  exact
  { toFun := fun D => if InternalNode.root l r ∈ D then ⊤ else ↑(restrictNonRoot D)
    invFun := fun E => (E.map extendNonRoot).untopD ⊤
    left_inv := fun D => by
      by_cases hD : InternalNode.root l r ∈ D
      · simp only [hD, ↓reduceIte, WithTop.map_top, WithTop.untopD_top]
        exact (eq_top_of_root_mem hD).symm
      · simp only [hD, ↓reduceIte, WithTop.map_coe, WithTop.untopD_coe,
          extendNonRoot_restrictNonRoot hD]
    right_inv := fun E => by
      induction E using WithTop.recTopCoe with
      | top => simp
      | coe E =>
        simp only [WithTop.map_coe, WithTop.untopD_coe, root_notMem_extendNonRoot E, ↓reduceIte,
          restrictNonRoot_extendNonRoot]
    map_rel_iff' := fun {D D'} => by
      simp only [Equiv.coe_fn_mk]
      by_cases hD : InternalNode.root l r ∈ D <;> by_cases hD' : InternalNode.root l r ∈ D'
      · simp only [hD, hD', ↓reduceIte, le_refl, true_iff]
        rw [eq_top_of_root_mem hD']
        exact le_top
      · simp only [hD, hD', ↓reduceIte, top_le_iff, WithTop.coe_ne_top, false_iff]
        exact fun h => hD' (h hD)
      · simp only [hD, hD', ↓reduceIte, le_top, true_iff]
        rw [eq_top_of_root_mem hD']
        exact le_top
      · simp only [hD, hD', ↓reduceIte, WithTop.coe_le_coe]
        constructor
        · intro h u hu
          by_cases hu0 : u.1 = []
          · exact absurd ((InternalNode.ext (v := InternalNode.root l r) hu0) ▸ hu) hD
          · exact h (show (⟨u, hu0⟩ : NonRootNode _) ∈ restrictNonRoot D from hu)
        · intro h u hu
          exact h hu }

-- The lower sets of internal nodes of a root subtree: the root configurations of the subtree,
-- with none for a single leaf, and one more element, at the top, where the whole subtree has
-- coalesced.
private noncomputable def lowerSetInternalNodeOrderIso :
    (t : PlaneTree α) → LowerSet (InternalNode t) ≃o WithTop (SubtreeRootConfig t)
  | .leaf a =>
    have : IsEmpty (InternalNode (.leaf a : PlaneTree α)) :=
      ⟨fun u => by simpa [internalNodes] using u.2⟩
    have : Unique (LowerSet (InternalNode (.leaf a : PlaneTree α))) :=
      ⟨⟨⊥⟩, fun D => SetLike.ext fun u => isEmptyElim u⟩
    have : Unique (WithTop (SubtreeRootConfig (.leaf a))) :=
      ⟨⟨⊤⟩, fun x => WithTop.recTopCoe rfl (fun y => isEmptyElim y) x⟩
    OrderIso.ofUnique _ _
  | .node l r =>
    (lowerSetNodeOrderIso l r).trans <| OrderIso.withTopCongr <|
      (RootConfig.orderIso _).symm.trans (SubtreeRootConfig.orderIsoNode l r).symm

-- The lattice of root configurations of the tree with root subtrees `l` and `r` is isomorphic to
-- the product of the lattices of the root subtrees (`SubtreeRootConfig`, empty for a single leaf),
-- each with a new greatest element: the configuration in which that subtree has coalesced to its
-- root lineage.
noncomputable def RootConfig.prodOrderIso (l r : PlaneTree α) :
    RootConfig (.node l r) ≃o WithTop (SubtreeRootConfig l) × WithTop (SubtreeRootConfig r) :=
  (RootConfig.orderIso _).trans <| (LowerSet.map (nonRootNodeOrderIso l r).symm).trans <|
    (lowerSetSumOrderIso _ _).trans <|
      (lowerSetInternalNodeOrderIso l).prodCongr (lowerSetInternalNodeOrderIso r)

-- **Theorem 6.** The Hasse diagram of `C(S)` is the Cartesian product of the diagrams of the
-- root subtrees, each with a node appended above its maximal node.
theorem RootConfig.covBy_iff_prodOrderIso {l r : PlaneTree α} (a b : RootConfig (.node l r)) :
    a ⋖ b ↔ (prodOrderIso l r a).1 = (prodOrderIso l r b).1 ∧
        (prodOrderIso l r a).2 ⋖ (prodOrderIso l r b).2 ∨
      (prodOrderIso l r a).2 = (prodOrderIso l r b).2 ∧
        (prodOrderIso l r a).1 ⋖ (prodOrderIso l r b).1 := by
  rw [← apply_covBy_apply_iff (prodOrderIso l r), Prod.covBy_iff]
  tauto

-- The count of Lappo and Rosenberg's Eq. (3), after Disanto and Rosenberg, Proposition 1.
theorem RootConfig.card_node (l r : PlaneTree α) :
    Nat.card (RootConfig (.node l r)) =
      (Nat.card (SubtreeRootConfig l) + 1) * (Nat.card (SubtreeRootConfig r) + 1) := by
  rw [Nat.card_congr (prodOrderIso l r).toEquiv, Nat.card_prod]
  exact congrArg₂ (· * ·) Finite.card_option Finite.card_option

-- **Proposition 7.** Every diagram `D(S)` comes from the empty digraph by repeated hat-box
-- products: a single leaf gives the empty digraph, and a tree with root subtrees `l` and `r` the
-- hat-box product of their diagrams.
theorem hatBoxGenerated_subtreeRootConfig :
    ∀ t : PlaneTree α, HatBoxGenerated (SubtreeRootConfig t)
  | .leaf _ => .empty _
  | .node l r =>
    .hatBox _ _ _ (hatBoxGenerated_subtreeRootConfig l) (hatBoxGenerated_subtreeRootConfig r)
      ((SubtreeRootConfig.orderIsoNode l r).trans (RootConfig.prodOrderIso l r))

/-! ### Maximal chains with a caterpillar subtree -/

section Caterpillar

/-! #### Linear extensions of a disjoint sum of partial orders -/

variable {X Y : Type*}

-- Interleaving two lists along a pattern: `false` takes the next entry of the left list, `true`
-- the next entry of the right list.
private def merge : List Bool → List X → List Y → List (X ⊕ Y)
  | [], _, _ => []
  | false :: _, [], _ => []
  | false :: bs, x :: xs, ys => .inl x :: merge bs xs ys
  | true :: _, _, [] => []
  | true :: bs, xs, y :: ys => .inr y :: merge bs xs ys

private theorem merge_split : ∀ L : List (X ⊕ Y),
    merge (L.map Sum.isRight) (L.filterMap Sum.getLeft?) (L.filterMap Sum.getRight?) = L
  | [] => rfl
  | .inl x :: L => by
    change .inl x ::
      merge (L.map Sum.isRight) (L.filterMap Sum.getLeft?) (L.filterMap Sum.getRight?) = .inl x :: L
    rw [merge_split L]
  | .inr y :: L => by
    change .inr y ::
      merge (L.map Sum.isRight) (L.filterMap Sum.getLeft?) (L.filterMap Sum.getRight?) = .inr y :: L
    rw [merge_split L]

private theorem split_merge : ∀ (bs : List Bool) (xs : List X) (ys : List Y),
    bs.count false = xs.length → bs.count true = ys.length →
    (merge bs xs ys).map Sum.isRight = bs ∧ (merge bs xs ys).filterMap Sum.getLeft? = xs ∧
      (merge bs xs ys).filterMap Sum.getRight? = ys
  | [], xs, ys, h1, h2 => by
    rw [eq_nil_of_length_eq_zero (l := xs) (by simpa using h1.symm),
      eq_nil_of_length_eq_zero (l := ys) (by simpa using h2.symm)]
    exact ⟨rfl, rfl, rfl⟩
  | false :: bs, [], ys, h1, _ => by simp at h1
  | false :: bs, x :: xs, ys, h1, h2 => by
    obtain ⟨e1, e2, e3⟩ := split_merge bs xs ys (by simpa using h1) (by simpa using h2)
    refine ⟨?_, ?_, ?_⟩
    · change false :: (merge bs xs ys).map Sum.isRight = false :: bs
      rw [e1]
    · change x :: (merge bs xs ys).filterMap Sum.getLeft? = x :: xs
      rw [e2]
    · exact e3
  | true :: bs, xs, [], _, h2 => by simp at h2
  | true :: bs, xs, y :: ys, h1, h2 => by
    obtain ⟨e1, e2, e3⟩ := split_merge bs xs ys (by simpa using h1) (by simpa using h2)
    refine ⟨?_, ?_, ?_⟩
    · change true :: (merge bs xs ys).map Sum.isRight = true :: bs
      rw [e1]
    · exact e2
    · change y :: (merge bs xs ys).filterMap Sum.getRight? = y :: ys
      rw [e3]

private theorem count_false_map_isRight : ∀ L : List (X ⊕ Y),
    (L.map Sum.isRight).count false = (L.filterMap Sum.getLeft?).length
  | [] => rfl
  | .inl x :: L => by
    change (false :: L.map Sum.isRight).count false = (x :: L.filterMap Sum.getLeft?).length
    simp [count_false_map_isRight L]
  | .inr y :: L => by
    change (true :: L.map Sum.isRight).count false = (L.filterMap Sum.getLeft?).length
    simp [count_false_map_isRight L]

private theorem count_true_map_isRight : ∀ L : List (X ⊕ Y),
    (L.map Sum.isRight).count true = (L.filterMap Sum.getRight?).length
  | [] => rfl
  | .inl x :: L => by
    change (false :: L.map Sum.isRight).count true = (L.filterMap Sum.getRight?).length
    simp [count_true_map_isRight L]
  | .inr y :: L => by
    change (true :: L.map Sum.isRight).count true = (y :: L.filterMap Sum.getRight?).length
    simp [count_true_map_isRight L]

-- A list is a linear extension of a disjoint sum exactly when its two parts are linear extensions
-- of the summands.
private theorem mem_linearExtensionLists_sum_iff [PartialOrder X] [PartialOrder Y]
    {L : List (X ⊕ Y)} : L ∈ linearExtensionLists (X ⊕ Y) ↔
      L.filterMap Sum.getLeft? ∈ linearExtensionLists X ∧
        L.filterMap Sum.getRight? ∈ linearExtensionLists Y := by
  simp only [mem_linearExtensionLists]
  have hnodup : L.Nodup ↔ (L.filterMap Sum.getLeft?).Nodup ∧ (L.filterMap Sum.getRight?).Nodup := by
    simp only [Nodup, pairwise_filterMap, ← pairwise_and_iff]
    refine Pairwise.iff fun a b => ?_
    rcases a with a | a <;> rcases b with b | b <;> simp
  have hall : (∀ z, z ∈ L) ↔
      (∀ x, x ∈ L.filterMap Sum.getLeft?) ∧ ∀ y, y ∈ L.filterMap Sum.getRight? := by
    simp only [mem_filterMap, Sum.getLeft?_eq_some_iff, Sum.getRight?_eq_some_iff,
      exists_eq_right]
    constructor
    · intro h
      exact ⟨fun x => h _, fun y => h _⟩
    · rintro ⟨h1, h2⟩ (x | y)
      · exact h1 x
      · exact h2 y
  have hord : L.Pairwise (fun a b => ¬ b < a) ↔
      (L.filterMap Sum.getLeft?).Pairwise (fun a b => ¬ b < a) ∧
        (L.filterMap Sum.getRight?).Pairwise (fun a b => ¬ b < a) := by
    simp only [pairwise_filterMap, ← pairwise_and_iff]
    refine Pairwise.iff fun a b => ?_
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Sum.inl_lt_inl_iff, Sum.inr_lt_inr_iff, Sum.not_inl_lt_inr, Sum.not_inr_lt_inl]
  rw [hnodup, hall, hord]
  tauto

-- The patterns of interleavings with `m` entries of the left list and `k` of the right one.
private abbrev Patterns (m k : ℕ) : Type :=
  {bs : List Bool // bs.count false = m ∧ bs.count true = k}

private instance (m k : ℕ) : Finite (Patterns m k) :=
  Finite.of_injective (β := List.Vector Bool (m + k)) (fun bs => ⟨bs.1, by
      rw [← count_false_add_count_true, bs.2.1, bs.2.2]⟩)
    fun a b h => Subtype.ext (congrArg (fun v : List.Vector Bool (m + k) => v.1) h)

private def consFalse {m k : ℕ} (bs : Patterns m k) : Patterns (m + 1) k :=
  ⟨false :: bs.1, by simp [bs.2.1, bs.2.2]⟩

private def consTrue {m k : ℕ} (bs : Patterns m k) : Patterns m (k + 1) :=
  ⟨true :: bs.1, by simp [bs.2.1, bs.2.2]⟩

private theorem card_patterns_succ_succ (m k : ℕ) :
    Nat.card (Patterns (m + 1) (k + 1)) =
      Nat.card (Patterns m (k + 1)) + Nat.card (Patterns (m + 1) k) := by
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim consFalse consTrue) ⟨?_, ?_⟩)).symm
  · rintro (a | a) (b | b) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, consFalse, consTrue, Subtype.mk.injEq, cons.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact congrArg Sum.inr (Subtype.ext h)
  · rintro ⟨_ | ⟨b, bs⟩, h1, h2⟩
    · simp at h1
    · cases b
      · exact ⟨.inl ⟨bs, by simpa using h1, by simpa using h2⟩, rfl⟩
      · exact ⟨.inr ⟨bs, by simpa using h1, by simpa using h2⟩, rfl⟩

private theorem card_patterns_succ_zero (m : ℕ) :
    Nat.card (Patterns (m + 1) 0) = Nat.card (Patterns m 0) := by
  refine (Nat.card_congr (Equiv.ofBijective consFalse ⟨fun a b h => ?_, ?_⟩)).symm
  · simp only [consFalse, Subtype.mk.injEq, cons.injEq, true_and] at h
    exact Subtype.ext h
  · rintro ⟨_ | ⟨b, bs⟩, h1, h2⟩
    · simp at h1
    · cases b
      · exact ⟨⟨bs, by simpa using h1, by simpa using h2⟩, rfl⟩
      · simp at h2

private theorem card_patterns_zero_succ (k : ℕ) :
    Nat.card (Patterns 0 (k + 1)) = Nat.card (Patterns 0 k) := by
  refine (Nat.card_congr (Equiv.ofBijective consTrue ⟨fun a b h => ?_, ?_⟩)).symm
  · simp only [consTrue, Subtype.mk.injEq, cons.injEq, true_and] at h
    exact Subtype.ext h
  · rintro ⟨_ | ⟨b, bs⟩, h1, h2⟩
    · simp at h2
    · cases b
      · simp at h1
      · exact ⟨⟨bs, by simpa using h1, by simpa using h2⟩, rfl⟩

-- There are `(m + k).choose k` patterns.
private theorem card_patterns : ∀ m k : ℕ, Nat.card (Patterns m k) = (m + k).choose k := by
  intro m
  induction m with
  | zero =>
    intro k
    induction k with
    | zero =>
      have : Unique (Patterns 0 0) :=
        ⟨⟨⟨[], rfl, rfl⟩⟩, fun ⟨bs, h1, h2⟩ => Subtype.ext (eq_nil_of_length_eq_zero (l := bs) (by
          have := count_false_add_count_true bs
          omega))⟩
      simp
    | succ k ihk => rw [card_patterns_zero_succ, ihk, zero_add, zero_add, Nat.choose_self,
        Nat.choose_self]
  | succ m ihm =>
    intro k
    induction k with
    | zero => rw [card_patterns_succ_zero, ihm, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k ihk =>
      rw [card_patterns_succ_succ, ihm, ihk, show m + 1 + (k + 1) = m + k + 1 + 1 by omega,
        Nat.choose_succ_succ, show m + (k + 1) = m + k + 1 by omega,
        show m + 1 + k = m + k + 1 by omega, add_comm]

-- Linear extensions of a disjoint sum are interleavings of linear extensions of the summands.
private noncomputable def linearExtensionListsSumEquiv (X Y : Type*) [PartialOrder X]
    [PartialOrder Y] [Fintype X] [Fintype Y] :
    linearExtensionLists (X ⊕ Y) ≃
      linearExtensionLists X × linearExtensionLists Y ×
        Patterns (Fintype.card X) (Fintype.card Y) := by
  classical
  exact
  { toFun := fun L => (⟨_, (mem_linearExtensionLists_sum_iff.1 L.2).1⟩,
      ⟨_, (mem_linearExtensionLists_sum_iff.1 L.2).2⟩,
      ⟨L.1.map Sum.isRight, by
        rw [count_false_map_isRight, length_eq_card_of_mem_linearExtensionLists
          (mem_linearExtensionLists_sum_iff.1 L.2).1], by
        rw [count_true_map_isRight, length_eq_card_of_mem_linearExtensionLists
          (mem_linearExtensionLists_sum_iff.1 L.2).2]⟩)
    invFun := fun T => ⟨merge T.2.2.1 T.1.1 T.2.1.1, by
      have h := split_merge T.2.2.1 T.1.1 T.2.1.1
        (by rw [T.2.2.2.1, length_eq_card_of_mem_linearExtensionLists T.1.2])
        (by rw [T.2.2.2.2, length_eq_card_of_mem_linearExtensionLists T.2.1.2])
      rw [mem_linearExtensionLists_sum_iff, h.2.1, h.2.2]
      exact ⟨T.1.2, T.2.1.2⟩⟩
    left_inv := fun L => Subtype.ext (merge_split L.1)
    right_inv := fun T => by
      have h := split_merge T.2.2.1 T.1.1 T.2.1.1
        (by rw [T.2.2.2.1, length_eq_card_of_mem_linearExtensionLists T.1.2])
        (by rw [T.2.2.2.2, length_eq_card_of_mem_linearExtensionLists T.2.1.2])
      ext <;> simp only [h] }

-- A finite chain has exactly one linear extension.
private theorem card_linearExtensionLists_of_chain {P : Type*} [PartialOrder P] [Finite P]
    (h : ∀ u v : P, u ≤ v ∨ v ≤ u) : Nat.card (linearExtensionLists P) = 1 := by
  classical
  have := Fintype.ofFinite P
  have hne : Nonempty (linearExtensionLists P) := by
    obtain ⟨σ, hσ⟩ := FinPoset.nonempty_linearExtensions P
    exact ⟨(linearExtensionListsEquivLinearExtensions (P := P)).symm ⟨σ, hσ⟩⟩
  have hlt : ∀ m ∈ linearExtensionLists P, m.Pairwise (· < ·) := by
    intro m hm
    obtain ⟨hnd, -, hpw⟩ := hm
    refine (hnd.and hpw).imp fun {a b} ⟨hab, hba⟩ => ?_
    rcases h a b with h' | h'
    · exact lt_of_le_of_ne h' hab
    · exact absurd (lt_of_le_of_ne h' (Ne.symm hab)) hba
  have : Subsingleton (linearExtensionLists P) :=
    ⟨fun m m' => Subtype.ext ((hlt m.1 m.2).eq_of_mem_iff (hlt m'.1 m'.2)
      fun a => ⟨fun _ => m'.2.2.1 a, fun _ => m.2.2.1 a⟩)⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, hne⟩

/-! #### The tree side -/

-- A tree has one internal node fewer than leaves.
theorem card_internalNodes : ∀ t : PlaneTree α, (internalNodes t).card = t.leaves.card - 1
  | .leaf _ => rfl
  | .node l r => by
    have hl := card_internalNodes l
    have hr := card_internalNodes r
    have hl1 := Multiset.card_pos.2 (leaves_ne_zero l)
    have hr1 := Multiset.card_pos.2 (leaves_ne_zero r)
    have hdisj : Disjoint ((internalNodes l).image (false :: ·))
        ((internalNodes r).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, -, h⟩ := Finset.mem_image.1 hy
      simp at h
    rw [internalNodes, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ cons_injective,
      Finset.card_image_of_injective _ cons_injective, hl, hr]
    simp only [leaves, Multiset.card_add]
    omega

theorem card_internalNode (t : PlaneTree α) :
    Fintype.card (InternalNode t) = t.leaves.card - 1 := by
  rw [Fintype.card_congr InternalNode.equivSubtype, Fintype.card_coe, card_internalNodes]

-- The internal nodes of a caterpillar form a chain.
private theorem prefix_total_of_isCaterpillar :
    ∀ c : PlaneTree α, Epidemiology.TransmissionTrees.IsCaterpillar c.shape →
      ∀ p ∈ internalNodes c, ∀ q ∈ internalNodes c, p <+: q ∨ q <+: p
  | .leaf _, _, p, hp, _, _ => by simp [internalNodes] at hp
  | .node _ _, _, [], _, _, _ => Or.inl nil_prefix
  | .node _ _, _, _ :: _, _, [], _ => Or.inr nil_prefix
  | .node l r, hc, b :: p, hp, b' :: q, hq => by
    simp only [shape, Epidemiology.TransmissionTrees.IsCaterpillar] at hc
    rcases hc with ⟨hl, hcr⟩ | ⟨hr, hcl⟩
    · cases l with
      | node => simp [shape] at hl
      | leaf a =>
        cases b <;> cases b' <;>
          simp only [cons_mem_internalNodes_node_false, cons_mem_internalNodes_node_true] at hp hq
        · simp [internalNodes] at hp
        · simp [internalNodes] at hp
        · simp [internalNodes] at hq
        · simpa using prefix_total_of_isCaterpillar r hcr p hp q hq
    · cases r with
      | node => simp [shape] at hr
      | leaf a =>
        cases b <;> cases b' <;>
          simp only [cons_mem_internalNodes_node_false, cons_mem_internalNodes_node_true] at hp hq
        · simpa using prefix_total_of_isCaterpillar l hcl p hp q hq
        · simp [internalNodes] at hq
        · simp [internalNodes] at hp
        · simp [internalNodes] at hp

private theorem card_flag_of_isEmpty (P : Type*) [PartialOrder P] [IsEmpty P] :
    Nat.card (Flag P) = 1 := by
  have : Unique (Flag P) :=
    { default := ⟨Set.univ, fun a => isEmptyElim a, fun _ _ h => (Set.univ_subset_iff.1 h).symm⟩
      uniq := fun s => SetLike.coe_injective (Set.eq_univ_of_forall fun a => isEmptyElim a) }
  exact Nat.card_unique

-- The maximal chains of `C(S)` (none for a single leaf apart from the empty chain) are the labeled
-- histories of `S`.
theorem card_flag_subtreeRootConfig :
    ∀ t : PlaneTree α, Nat.card (Flag (SubtreeRootConfig t)) =
      Nat.card (linearExtensionLists (InternalNode t))
  | .leaf a => by
    have : IsEmpty (InternalNode (.leaf a : PlaneTree α)) :=
      ⟨fun u => by simpa [internalNodes] using u.2⟩
    rw [card_flag_of_isEmpty, card_linearExtensionLists_of_chain fun u => isEmptyElim u]
  | .node l r => by
    rw [Nat.card_congr (Flag.map (SubtreeRootConfig.orderIsoNode l r)),
      Nat.card_congr ((RootConfig.flagEquivHassePaths _).trans
        (RootConfig.hassePathsEquivLabeledHistories l r))]

-- **Proposition 8.** With a caterpillar `C_p` on `p` leaves as one root subtree and `S'` as the
-- other, the hat-box product of their diagrams has `(n + p - 1).choose (p - 1)` times as many
-- maximal chains as `D(S')`, where `n = |S'| - 1`.
theorem card_flag_withTop_prod_of_isCaterpillar (s c : PlaneTree α)
    (hc : Epidemiology.TransmissionTrees.IsCaterpillar c.shape) :
    Nat.card (Flag (WithTop (SubtreeRootConfig s) × WithTop (SubtreeRootConfig c))) =
      (s.leaves.card - 1 + (c.leaves.card - 1)).choose (c.leaves.card - 1) *
        Nat.card (Flag (SubtreeRootConfig s)) := by
  classical
  rw [Nat.card_congr (Flag.map (((lowerSetInternalNodeOrderIso s).prodCongr
      (lowerSetInternalNodeOrderIso c)).symm.trans (lowerSetSumOrderIso _ _).symm)),
    Nat.card_congr (Flag.equivHassePaths.trans LowerSet.linearExtensionListsEquivHassePaths.symm),
    Nat.card_congr (linearExtensionListsSumEquiv _ _), Nat.card_prod, Nat.card_prod,
    card_linearExtensionLists_of_chain (P := InternalNode c) fun u v =>
      (prefix_total_of_isCaterpillar c hc v.1 v.2 u.1 u.2).imp id id,
    card_patterns, card_flag_subtreeRootConfig, card_internalNode, card_internalNode]
  ring

end Caterpillar

/-! ### A gene tree in a species tree with another topology -/

section NonMatching

private theorem mem_leaves_node {l r : PlaneTree α} {x : α} :
    x ∈ (PlaneTree.node l r).leaves ↔ x ∈ l.leaves ∨ x ∈ r.leaves :=
  Multiset.mem_add

theorem labelsBelow_node_singleton_false (l r : PlaneTree α) :
    labelsBelow (.node l r) [false] = l.leaves := by
  rw [labelsBelow_node_false, labelsBelow_nil]

theorem labelsBelow_node_singleton_true (l r : PlaneTree α) :
    labelsBelow (.node l r) [true] = r.leaves := by
  rw [labelsBelow_node_true, labelsBelow_nil]

theorem antipodal_node {l r : PlaneTree α} {x y : α} :
    Antipodal (.node l r) x y ↔ x ∈ l.leaves ∧ y ∈ r.leaves ∨ x ∈ r.leaves ∧ y ∈ l.leaves := by
  rw [Antipodal, labelsBelow_node_singleton_false, labelsBelow_node_singleton_true]

-- The two root subtrees of a tree with distinct labels share no label.
private theorem notMem_right_of_mem_left {l r : PlaneTree α}
    (h : (PlaneTree.node l r).leaves.Nodup) {x : α} (hl : x ∈ l.leaves) : x ∉ r.leaves :=
  Multiset.disjoint_left.1 (Multiset.nodup_add.1 h).2.2 hl

-- A tree with the labels of a tree with at least two leaves has at least two leaves.
private theorem exists_node_of_leaves_eq {S Gl Gr : PlaneTree α}
    (h : S.leaves = (PlaneTree.node Gl Gr).leaves) : ∃ Sl Sr, S = .node Sl Sr := by
  cases S with
  | leaf a =>
    have h1 := congrArg Multiset.card h
    have hl := Multiset.card_pos.2 (leaves_ne_zero Gl)
    have hr := Multiset.card_pos.2 (leaves_ne_zero Gr)
    simp only [leaves, Multiset.card_singleton, Multiset.card_add] at h1
    omega
  | node Sl Sr => exact ⟨Sl, Sr, rfl⟩

theorem labelsBelow_ne_zero {t : PlaneTree α} {p : List Bool} (h : p ∈ nodes t) :
    labelsBelow t p ≠ 0 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (mem_nodes_iff.1 h)
  simp [labelsBelow, hs, leaves_ne_zero]

-- If no two labels of `m`, all labels of the tree with root subtrees `Sl` and `Sr`, are antipodal,
-- they all lie below one child of its root: below the right child if one of them does.
open Classical in
private theorem forall_mem_labelsBelow_side {Sl Sr : PlaneTree α} {m : Multiset α}
    (hm : ∀ x ∈ m, x ∈ (PlaneTree.node Sl Sr).leaves)
    (hna : ∀ x ∈ m, ∀ y ∈ m, ¬ Antipodal (.node Sl Sr) x y) :
    ∀ x ∈ m, x ∈ labelsBelow (.node Sl Sr) [decide (∃ y ∈ m, y ∈ Sr.leaves)] := by
  intro x hx
  by_cases h : ∃ y ∈ m, y ∈ Sr.leaves
  · rw [decide_eq_true h, labelsBelow_node_singleton_true]
    obtain ⟨y, hy, hyr⟩ := h
    rcases mem_leaves_node.1 (hm x hx) with hxl | hxr
    · exact absurd (antipodal_node.2 (Or.inl ⟨hxl, hyr⟩)) (hna x hx y hy)
    · exact hxr
  · rw [decide_eq_false h, labelsBelow_node_singleton_false]
    rcases mem_leaves_node.1 (hm x hx) with hxl | hxr
    · exact hxl
    · exact absurd ⟨x, hx, hxr⟩ h

namespace Realization

variable {G S : PlaneTree α}

-- The non-root internal nodes of `G` that a realization places below the root of `S`.
def belowRoot (R : Realization G S) : LowerSet (NonRootNode G) :=
  ⟨{u | (R.1 ⟨u.1.1, u.1.2⟩).1 ≠ []}, fun u v hvu hu hv => hu (prefix_nil.1 (by
    have := R.2.2 ⟨u.1.1, u.1.2⟩ ⟨v.1.1, v.1.2⟩ hvu
    rwa [hv] at this))⟩

-- With the same distinct labels, the root of the gene tree is placed on the root branch.
theorem branch_root {Gl Gr Sl Sr : PlaneTree α} (hS : (PlaneTree.node Sl Sr).leaves.Nodup)
    (hGS : (PlaneTree.node Sl Sr).leaves = (PlaneTree.node Gl Gr).leaves)
    (R : Realization (.node Gl Gr) (.node Sl Sr)) :
    (R.1 ⟨[], nil_mem_internalNodes_node Gl Gr⟩).1 = [] := by
  by_contra hb
  obtain ⟨c, q, hcq⟩ := exists_cons_of_ne_nil hb
  have hall : ∀ x ∈ (PlaneTree.node Sl Sr).leaves,
      x ∈ labelsBelow (.node Sl Sr) [c] := fun x hx =>
    Multiset.mem_of_le (labelsBelow_le_of_prefix (hcq ▸ (prefix_append [c] q)))
      (R.2.1 ⟨[], nil_mem_internalNodes_node Gl Gr⟩ x (by rw [labelsBelow_nil, ← hGS]; exact hx))
  cases c
  · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (leaves_ne_zero Sr)
    have := hall y (mem_leaves_node.2 (Or.inr hy))
    rw [labelsBelow_node_singleton_false] at this
    exact notMem_right_of_mem_left hS this hy
  · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (leaves_ne_zero Sl)
    have := hall y (mem_leaves_node.2 (Or.inl hy))
    rw [labelsBelow_node_singleton_true] at this
    exact notMem_right_of_mem_left hS hy this

-- A realization places below the root of `S` only nodes of `G` with no two antipodal leaves.
theorem belowRoot_le {Gl Gr Sl Sr : PlaneTree α} (hS : (PlaneTree.node Sl Sr).leaves.Nodup)
    (R : Realization (.node Gl Gr) (.node Sl Sr)) :
    R.belowRoot ≤ nonAntipodalNodes (.node Gl Gr) (.node Sl Sr) := by
  intro u hu x hx y hy hxy
  obtain ⟨c, q, hcq⟩ := exists_cons_of_ne_nil (show (R.1 ⟨u.1.1, u.1.2⟩).1 ≠ [] from hu)
  have hside : ∀ z ∈ labelsBelow (.node Gl Gr) u.1.1, z ∈ labelsBelow (.node Sl Sr) [c] :=
    fun z hz => Multiset.mem_of_le (labelsBelow_le_of_prefix (hcq ▸ (prefix_append [c] q)))
      (R.2.1 ⟨u.1.1, u.1.2⟩ z hz)
  have hx' := hside x hx
  have hy' := hside y hy
  rw [antipodal_node] at hxy
  cases c
  · rw [labelsBelow_node_singleton_false] at hx' hy'
    rcases hxy with ⟨-, hyr⟩ | ⟨hxr, -⟩
    · exact notMem_right_of_mem_left hS hy' hyr
    · exact notMem_right_of_mem_left hS hx' hxr
  · rw [labelsBelow_node_singleton_true] at hx' hy'
    rcases hxy with ⟨hxl, -⟩ | ⟨-, hyl⟩
    · exact notMem_right_of_mem_left hS hxl hx'
    · exact notMem_right_of_mem_left hS hyl hy'

-- The root configuration of a realization, written as in `rootConfigsIn`, is the cut of any
-- lower set of the non-root internal nodes placed below the root.
theorem filter_eq_cutOf (R : Realization G S) (D : LowerSet (NonRootNode G))
    (hD : ∀ x (h : x ∈ internalNodes G), (R.1 ⟨x, h⟩).1 ≠ [] ↔ x ∈ addrSet D)
    [DecidablePred fun x : List Bool => x ≠ [] ∧
      (x ∈ leafNodes G ∨ ∃ h : x ∈ internalNodes G, (R.1 ⟨x, h⟩).1 ≠ []) ∧
      ¬ (x.dropLast ∈ leafNodes G ∨
        ∃ h : x.dropLast ∈ internalNodes G, (R.1 ⟨x.dropLast, h⟩).1 ≠ [])] :
    (nodes G).filter (fun x : List Bool => x ≠ [] ∧
      (x ∈ leafNodes G ∨ ∃ h : x ∈ internalNodes G, (R.1 ⟨x, h⟩).1 ≠ []) ∧
      ¬ (x.dropLast ∈ leafNodes G ∨
        ∃ h : x.dropLast ∈ internalNodes G, (R.1 ⟨x.dropLast, h⟩).1 ≠ [])) = cutOf D := by
  ext x
  rw [Finset.mem_filter, mem_cutOf]
  constructor
  · rintro ⟨hn, h0, hf, hnf⟩
    refine ⟨hn, h0, ?_, fun hd => hnf (Or.inr ⟨mem_internalNodes_of_mem_addrSet hd,
      (hD _ _).2 hd⟩)⟩
    rcases hf with hl | ⟨h, hb⟩
    · exact Or.inl hl
    · exact Or.inr ((hD x h).1 hb)
  · rintro ⟨hn, h0, hf, hd⟩
    refine ⟨hn, h0, ?_, ?_⟩
    · rcases hf with hl | hx
      · exact Or.inl hl
      · exact Or.inr ⟨mem_internalNodes_of_mem_addrSet hx, (hD _ _).2 hx⟩
    · rintro (hl | ⟨h, hb⟩)
      · exact notMem_leafNodes_of_mem_internalNodes (dropLast_mem_internalNodes hn h0) hl
      · exact hd ((hD _ h).1 hb)

theorem branch_ne_nil_iff {Gl Gr Sl Sr : PlaneTree α} (hS : (PlaneTree.node Sl Sr).leaves.Nodup)
    (hGS : (PlaneTree.node Sl Sr).leaves = (PlaneTree.node Gl Gr).leaves)
    (R : Realization (.node Gl Gr) (.node Sl Sr)) (x : List Bool)
    (h : x ∈ internalNodes (.node Gl Gr)) : (R.1 ⟨x, h⟩).1 ≠ [] ↔ x ∈ addrSet R.belowRoot := by
  constructor
  · intro hb
    have hx0 : x ≠ [] := by
      rintro rfl
      exact hb (R.branch_root hS hGS)
    exact ⟨⟨⟨x, h⟩, hx0⟩, hb, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu

end Realization

open Classical in
-- A lower set of non-root internal nodes of `G` with no two antipodal leaves below any of them is
-- placed below the root of `S` by the realization that puts each of its nodes on the branch above
-- the child of the root of `S` below which its leaves lie, and every other node on the root
-- branch.
private noncomputable def realizationOfLE {Gl Gr Sl Sr : PlaneTree α}
    (hGS : (PlaneTree.node Sl Sr).leaves = (PlaneTree.node Gl Gr).leaves)
    (D : LowerSet (NonRootNode (.node Gl Gr)))
    (hD : D ≤ nonAntipodalNodes (.node Gl Gr) (.node Sl Sr)) :
    Realization (.node Gl Gr) (.node Sl Sr) :=
  ⟨fun u => if ∃ h0 : u.1 ≠ [], (⟨⟨u.1, u.2⟩, h0⟩ : NonRootNode _) ∈ D then
      ⟨[decide (∃ y ∈ labelsBelow (.node Gl Gr) u.1, y ∈ Sr.leaves)],
        singleton_mem_nodes_node _ _ _⟩
    else ⟨[], by simp [nodes]⟩, by
    intro u x hx
    dsimp only
    split_ifs with h
    · obtain ⟨h0, hu⟩ := h
      exact forall_mem_labelsBelow_side
        (fun y hy => hGS ▸ Multiset.mem_of_le (labelsBelow_le_leaves _ _) hy) (hD hu) x hx
    · rw [labelsBelow_nil, hGS]
      exact Multiset.mem_of_le (labelsBelow_le_leaves _ _) hx, by
    intro u v huv
    dsimp only
    split_ifs with hu hv hv
    · obtain ⟨hu0, huD⟩ := hu
      obtain ⟨hv0, hvD⟩ := hv
      have hna := hD huD
      have hsub : ∀ y ∈ labelsBelow (.node Gl Gr) v.1, y ∈ labelsBelow (.node Gl Gr) u.1 :=
        fun y hy => Multiset.mem_of_le (labelsBelow_le_of_prefix huv) hy
      have hall := forall_mem_labelsBelow_side
        (fun y hy => hGS ▸ Multiset.mem_of_le (labelsBelow_le_leaves _ _) hy) hna
      have hiff : (∃ y ∈ labelsBelow (.node Gl Gr) u.1, y ∈ Sr.leaves) ↔
          ∃ y ∈ labelsBelow (.node Gl Gr) v.1, y ∈ Sr.leaves := by
        constructor
        · intro hex
          obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero
            (labelsBelow_ne_zero (mem_nodes_of_mem_internalNodes v.2))
          refine ⟨y, hy, ?_⟩
          have := hall y (hsub y hy)
          rwa [decide_eq_true hex, labelsBelow_node_singleton_true] at this
        · rintro ⟨y, hy, hyr⟩
          exact ⟨y, hsub y hy, hyr⟩
      simp only [hiff]
      exact prefix_refl _
    · have hv0 : (v : List Bool) ≠ [] := fun h => hu.1 (prefix_nil.1 (by rwa [h] at huv))
      exact absurd ⟨hv0, D.lower
        (show (⟨⟨v.1, v.2⟩, hv0⟩ : NonRootNode _) ≤ ⟨⟨u.1, u.2⟩, hu.1⟩ from huv) hu.2⟩ hv
    · exact nil_prefix
    · exact nil_prefix⟩

-- The root configurations of a gene tree in a species tree with the same distinct labels are the
-- cuts of the lower sets of non-root internal nodes with no two antipodal leaves below any of them.
theorem mem_rootConfigsIn_iff {Gl Gr S : PlaneTree α} (hG : (PlaneTree.node Gl Gr).leaves.Nodup)
    (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves) {c : Finset (List Bool)} :
    c ∈ rootConfigsIn (.node Gl Gr) S ↔ ∃ D : LowerSet (NonRootNode (.node Gl Gr)),
      D ≤ nonAntipodalNodes (.node Gl Gr) S ∧ cutOf D = c := by
  obtain ⟨Sl, Sr, rfl⟩ := exists_node_of_leaves_eq hGS
  have hS : (PlaneTree.node Sl Sr).leaves.Nodup := hGS ▸ hG
  simp only [rootConfigsIn, Set.mem_range]
  constructor
  · rintro ⟨R, rfl⟩
    refine ⟨R.belowRoot, R.belowRoot_le hS, ?_⟩
    rw [R.filter_eq_cutOf R.belowRoot (R.branch_ne_nil_iff hS hGS)]
  · rintro ⟨D, hD, rfl⟩
    refine ⟨realizationOfLE hGS D hD, ?_⟩
    rw [Realization.filter_eq_cutOf _ D]
    intro x h
    simp only [realizationOfLE]
    split_ifs with hx
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
      obtain ⟨hx0, hxD⟩ := hx
      exact ⟨_, hxD, rfl⟩
    · simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨u, hu, rfl⟩
      exact hx ⟨u.2, hu⟩

-- In the lattice of the matching pair, they are the configurations below `antipodalConfig`.
theorem mem_rootConfigsIn_iff_le {Gl Gr S : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup) (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves)
    (d : RootConfig (.node Gl Gr)) :
    d.1 ∈ rootConfigsIn (.node Gl Gr) S ↔ d ≤ antipodalConfig (.node Gl Gr) S := by
  rw [mem_rootConfigsIn_iff hG hGS, antipodalConfig, OrderIso.le_symm_apply]
  constructor
  · rintro ⟨D, hD, hDd⟩
    have hdD : RootConfig.orderIso _ d = D := by
      change lowerSetOf d.1 = D
      rw [← hDd, lowerSetOf_cutOf]
    rwa [hdD]
  · intro h
    exact ⟨lowerSetOf d.1, h, d.cutOf_lowerSetOf⟩

theorem rootConfigsIn_subset {Gl Gr S : PlaneTree α} (hG : (PlaneTree.node Gl Gr).leaves.Nodup)
    (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves) :
    rootConfigsIn (.node Gl Gr) S ⊆ rootConfigs (.node Gl Gr) := by
  intro c hc
  obtain ⟨D, -, rfl⟩ := (mem_rootConfigsIn_iff hG hGS).1 hc
  exact mem_rootConfigs_iff.2 ⟨D, rfl⟩

-- Directed paths of covers in a finite partial order.
private theorem exists_covBy_path_to {β : Type*} [PartialOrder β] [Finite β] {x y : β}
    (h : x ≤ y) : ∃ A : List β, (A ++ [y]).IsChain (· ⋖ ·) ∧ (A ++ [y]).head? = some x := by
  classical
  have := Fintype.ofFinite β
  let := Fintype.toLocallyFiniteOrder (α := β)
  obtain ⟨l, hl, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen (le_iff_reflTransGen_covBy.1 h)
  refine ⟨(x :: l).dropLast, ?_, ?_⟩ <;> rw [← hlast, dropLast_append_getLast]
  · exact hl
  · rfl

private theorem exists_covBy_path_from {β : Type*} [PartialOrder β] [Finite β] {y z : β}
    (h : y ≤ z) : ∃ B : List β, (y :: B).IsChain (· ⋖ ·) ∧ (y :: B).getLast? = some z := by
  classical
  have := Fintype.ofFinite β
  let := Fintype.toLocallyFiniteOrder (α := β)
  obtain ⟨l, hl, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen (le_iff_reflTransGen_covBy.1 h)
  exact ⟨l, hl, by rw [getLast?_eq_some_getLast (cons_ne_nil _ _), hlast]⟩

private theorem le_of_mem_covBy_path {β : Type*} [PartialOrder β] {p : List β}
    (hp : p.IsChain (· ⋖ ·)) {y z : β} (hy : p.getLast? = some y) (hz : z ∈ p) : z ≤ y := by
  have hpw := pairwise_lt_of_isChain_covBy hp
  rw [← dropLast_append_getLast? y hy] at hpw hz
  rcases mem_append.1 hz with hz | hz
  · exact (pairwise_append.1 hpw).2.2 z hz y (mem_singleton_self y) |>.le
  · exact (mem_singleton.1 hz).le

-- Covers between configurations below a fixed configuration are covers in the whole lattice.
private theorem covBy_subtype_iff {Gl Gr S : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup) (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves)
    (a b : {d : RootConfig (.node Gl Gr) // d.1 ∈ rootConfigsIn (.node Gl Gr) S}) :
    a ⋖ b ↔ a.1 ⋖ b.1 := by
  have hconn : (Set.range (OrderEmbedding.subtype
      fun d : RootConfig (.node Gl Gr) => d.1 ∈ rootConfigsIn (.node Gl Gr) S)).OrdConnected := by
    have : Set.range (OrderEmbedding.subtype
        fun d : RootConfig (.node Gl Gr) => d.1 ∈ rootConfigsIn (.node Gl Gr) S) =
        Set.Iic (antipodalConfig (.node Gl Gr) S) := by
      ext d
      simp only [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq,
        Set.mem_Iic, mem_rootConfigsIn_iff_le hG hGS]
    rw [this]
    exact Set.ordConnected_Iic
  exact (Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype
    fun d : RootConfig (.node Gl Gr) => d.1 ∈ rootConfigsIn (.node Gl Gr) S) hconn).symm

-- **Theorem 11, vertices.** The root configurations of `G` in `S` are those on a path from the
-- least configuration to `antipodalConfig G S` in the Hasse diagram of the matching pair.
theorem mem_rootConfigsIn_iff_exists_path {Gl Gr S : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup) (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves)
    (d : RootConfig (.node Gl Gr)) :
    d.1 ∈ rootConfigsIn (.node Gl Gr) S ↔ ∃ p : List (RootConfig (.node Gl Gr)),
      p.IsChain (· ⋖ ·) ∧ p.head? = some ⊥ ∧ p.getLast? = some (antipodalConfig (.node Gl Gr) S) ∧
        d ∈ p := by
  rw [mem_rootConfigsIn_iff_le hG hGS]
  constructor
  · intro h
    obtain ⟨A, hA, hAh⟩ := exists_covBy_path_to (bot_le : ⊥ ≤ d)
    obtain ⟨B, hB, hBl⟩ := exists_covBy_path_from h
    refine ⟨A ++ [d] ++ B, hA.append_overlap hB (cons_ne_nil _ _), ?_, ?_, by simp⟩
    · cases A <;> simpa using hAh
    · rw [append_assoc, singleton_append, getLast?_append_of_ne_nil _ (cons_ne_nil _ _)]
      exact hBl
  · rintro ⟨p, hp, -, hlast, hd⟩
    exact le_of_mem_covBy_path hp hlast hd

-- **Theorem 11, edges.** Its covers are the edges of the Hasse diagram of the matching pair on such
-- a path.
theorem covBy_iff_exists_path {Gl Gr S : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup) (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves)
    (a b : {d : RootConfig (.node Gl Gr) // d.1 ∈ rootConfigsIn (.node Gl Gr) S}) :
    a ⋖ b ↔ ∃ p : List (RootConfig (.node Gl Gr)), p.IsChain (· ⋖ ·) ∧ p.head? = some ⊥ ∧
      p.getLast? = some (antipodalConfig (.node Gl Gr) S) ∧ [a.1, b.1] <:+: p := by
  rw [covBy_subtype_iff hG hGS]
  constructor
  · intro hab
    obtain ⟨A, hA, hAh⟩ := exists_covBy_path_to (bot_le : ⊥ ≤ a.1)
    obtain ⟨B, hB, hBl⟩ := exists_covBy_path_from ((mem_rootConfigsIn_iff_le hG hGS b.1).1 b.2)
    refine ⟨A ++ [a.1] ++ b.1 :: B, hA.append_overlap (isChain_cons_cons.2 ⟨hab, hB⟩)
      (cons_ne_nil _ _), ?_, ?_, ⟨A, B, by simp⟩⟩
    · cases A <;> simpa using hAh
    · rw [append_assoc, singleton_append, getLast?_append_of_ne_nil _ (cons_ne_nil _ _),
        getLast?_cons_cons]
      exact hBl
  · rintro ⟨p, hp, -, -, hab⟩
    exact isChain_pair.1 (hp.infix hab)

-- If no two labels below either root subtree of `G` are antipodal in `S`, the trees split their
-- common labels in the same way at the root, so they have the same antipodal pairs.
private theorem antipodal_iff_of_sides {Gl Gr Sl Sr : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup)
    (hGS : (PlaneTree.node Sl Sr).leaves = (PlaneTree.node Gl Gr).leaves)
    (hl : ∀ x ∈ Gl.leaves, ∀ y ∈ Gl.leaves, ¬ Antipodal (.node Sl Sr) x y)
    (hr : ∀ x ∈ Gr.leaves, ∀ y ∈ Gr.leaves, ¬ Antipodal (.node Sl Sr) x y) :
    ∀ x ∈ (PlaneTree.node Gl Gr).leaves, ∀ y ∈ (PlaneTree.node Gl Gr).leaves,
      (Antipodal (.node Sl Sr) x y ↔ Antipodal (.node Gl Gr) x y) := by
  have hS : (PlaneTree.node Sl Sr).leaves.Nodup := hGS ▸ hG
  -- Each label of `G` is below exactly one root subtree of each tree.
  have hGl : ∀ z ∈ (PlaneTree.node Gl Gr).leaves, z ∈ Gl.leaves ↔ z ∉ Gr.leaves := fun z hz =>
    ⟨fun h1 h2 => notMem_right_of_mem_left hG h1 h2, (mem_leaves_node.1 hz).resolve_right⟩
  have hSl : ∀ z ∈ (PlaneTree.node Gl Gr).leaves, z ∈ Sl.leaves ↔ z ∉ Sr.leaves := fun z hz =>
    ⟨fun h1 h2 => notMem_right_of_mem_left hS h1 h2, (mem_leaves_node.1 (hGS ▸ hz)).resolve_right⟩
  have hGlG : ∀ z ∈ Gl.leaves, z ∈ (PlaneTree.node Gl Gr).leaves :=
    fun z hz => mem_leaves_node.2 (Or.inl hz)
  have hGrG : ∀ z ∈ Gr.leaves, z ∈ (PlaneTree.node Gl Gr).leaves :=
    fun z hz => mem_leaves_node.2 (Or.inr hz)
  -- The labels below one root subtree of `G` are all below the same root subtree of `S`.
  have hconst : ∀ t : PlaneTree α, (∀ z ∈ t.leaves, z ∈ (PlaneTree.node Gl Gr).leaves) →
      (∀ x ∈ t.leaves, ∀ y ∈ t.leaves, ¬ Antipodal (.node Sl Sr) x y) →
      ∀ x ∈ t.leaves, ∀ y ∈ t.leaves, (x ∈ Sr.leaves → y ∈ Sr.leaves) := by
    intro t ht hna x hx y hy hxr
    by_contra hyr
    exact hna y hy x hx (antipodal_node.2 (Or.inl ⟨(hSl y (ht y hy)).2 hyr, hxr⟩))
  obtain ⟨wl, hwl⟩ := Multiset.exists_mem_of_ne_zero (leaves_ne_zero Gl)
  obtain ⟨wr, hwr⟩ := Multiset.exists_mem_of_ne_zero (leaves_ne_zero Gr)
  obtain ⟨sl, hsl⟩ := Multiset.exists_mem_of_ne_zero (leaves_ne_zero Sl)
  obtain ⟨sr, hsr⟩ := Multiset.exists_mem_of_ne_zero (leaves_ne_zero Sr)
  have hslG : sl ∈ (PlaneTree.node Gl Gr).leaves := hGS ▸ mem_leaves_node.2 (Or.inl hsl)
  have hsrG : sr ∈ (PlaneTree.node Gl Gr).leaves := hGS ▸ mem_leaves_node.2 (Or.inr hsr)
  -- The right subtree of `S` is below the right or the left subtree of `G`, on these labels.
  have hAB : (∀ z ∈ (PlaneTree.node Gl Gr).leaves, z ∈ Sr.leaves ↔ z ∈ Gr.leaves) ∨
      ∀ z ∈ (PlaneTree.node Gl Gr).leaves, z ∈ Sr.leaves ↔ z ∈ Gl.leaves := by
    by_cases hwrS : wr ∈ Sr.leaves
    · have hwlS : wl ∉ Sr.leaves := by
        intro hwlS
        refine (hSl sl hslG).1 hsl ?_
        rcases mem_leaves_node.1 hslG with h | h
        · exact hconst Gl hGlG hl wl hwl sl h hwlS
        · exact hconst Gr hGrG hr wr hwr sl h hwrS
      refine Or.inl fun z hz => ⟨fun hzS => ?_, fun hzr => hconst Gr hGrG hr wr hwr z hzr hwrS⟩
      by_contra hzr
      exact hwlS (hconst Gl hGlG hl z ((hGl z hz).2 hzr) wl hwl hzS)
    · have hwlS : wl ∈ Sr.leaves := by
        by_contra hwlS
        rcases mem_leaves_node.1 hsrG with h | h
        · exact hwlS (hconst Gl hGlG hl sr h wl hwl hsr)
        · exact hwrS (hconst Gr hGrG hr sr h wr hwr hsr)
      refine Or.inr fun z hz => ⟨fun hzS => ?_, fun hzl => hconst Gl hGlG hl wl hwl z hzl hwlS⟩
      by_contra hzl
      exact hwrS (hconst Gr hGrG hr z (not_not.1 ((not_congr (hGl z hz)).1 hzl)) wr hwr hzS)
  intro x hx y hy
  rw [antipodal_node, antipodal_node, hSl x hx, hSl y hy, hGl x hx, hGl y hy]
  rcases hAB with h | h
  · rw [h x hx, h y hy]
  · rw [h x hx, h y hy, hGl x hx, hGl y hy, not_not, not_not]
    exact or_comm

-- Every non-root internal node of `G` has no two antipodal leaves exactly when `G` and `S` have the
-- same antipodal pairs.
theorem nonAntipodalNodes_eq_top_iff {Gl Gr Sl Sr : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup)
    (hGS : (PlaneTree.node Sl Sr).leaves = (PlaneTree.node Gl Gr).leaves) :
    nonAntipodalNodes (.node Gl Gr) (.node Sl Sr) = ⊤ ↔
      ∀ x ∈ (PlaneTree.node Gl Gr).leaves, ∀ y ∈ (PlaneTree.node Gl Gr).leaves,
        (Antipodal (.node Sl Sr) x y ↔ Antipodal (.node Gl Gr) x y) := by
  have hS : (PlaneTree.node Sl Sr).leaves.Nodup := hGS ▸ hG
  rw [eq_top_iff]
  constructor
  · intro h
    -- No two labels below a root subtree of `G` are antipodal in `S`.
    have hside : ∀ b : Bool, ∀ x ∈ labelsBelow (.node Gl Gr) [b],
        ∀ y ∈ labelsBelow (.node Gl Gr) [b], ¬ Antipodal (.node Sl Sr) x y := by
      intro b x hx y hy
      by_cases hb : [b] ∈ internalNodes (.node Gl Gr)
      · exact h (LowerSet.mem_top (a := (⟨⟨[b], hb⟩, cons_ne_nil _ _⟩ : NonRootNode _)))
          x hx y hy
      · -- The child is a leaf, below which there is a single label.
        have hleaf : [b] ∈ leafNodes (.node Gl Gr) :=
          (mem_nodes_iff_or.1 (singleton_mem_nodes_node Gl Gr b)).resolve_left hb
        obtain ⟨a, ha⟩ := mem_leafNodes_iff.1 hleaf
        have hx' : x = a := by simpa [labelsBelow, ha, leaves] using hx
        have hy' : y = a := by simpa [labelsBelow, ha, leaves] using hy
        subst hx' hy'
        rw [antipodal_node]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact notMem_right_of_mem_left hS h1 h2
        · exact notMem_right_of_mem_left hS h2 h1
    refine antipodal_iff_of_sides hG hGS ?_ ?_
    · simpa only [labelsBelow_node_singleton_false] using hside false
    · simpa only [labelsBelow_node_singleton_true] using hside true
  · intro h u _ x hx y hy hxy
    obtain ⟨b, q, hbq⟩ := exists_cons_of_ne_nil u.2
    have hpre : [b] <+: u.1.1 := hbq ▸ prefix_append [b] q
    have hx' := Multiset.mem_of_le (labelsBelow_le_of_prefix hpre) hx
    have hy' := Multiset.mem_of_le (labelsBelow_le_of_prefix hpre) hy
    have hxG := Multiset.mem_of_le (labelsBelow_le_leaves _ _) hx
    have hyG := Multiset.mem_of_le (labelsBelow_le_leaves _ _) hy
    rw [h x hxG y hyG, antipodal_node] at hxy
    cases b
    · rw [labelsBelow_node_singleton_false] at hx' hy'
      rcases hxy with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact notMem_right_of_mem_left hG hy' h2
      · exact notMem_right_of_mem_left hG hx' h1
    · rw [labelsBelow_node_singleton_true] at hx' hy'
      rcases hxy with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact notMem_right_of_mem_left hG h1 hx'
      · exact notMem_right_of_mem_left hG h2 hy'

-- For the matching pair, every coalescence can happen below the root.
theorem antipodalConfig_self {Gl Gr : PlaneTree α} (hG : (PlaneTree.node Gl Gr).leaves.Nodup) :
    antipodalConfig (.node Gl Gr) (.node Gl Gr) = ⊤ := by
  rw [antipodalConfig, (nonAntipodalNodes_eq_top_iff hG rfl).2 fun _ _ _ _ => Iff.rfl,
    OrderIso.map_top]

theorem ncard_rootConfigsIn {Gl Gr S : PlaneTree α} (hG : (PlaneTree.node Gl Gr).leaves.Nodup)
    (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves) :
    (rootConfigsIn (.node Gl Gr) S).ncard = (Set.Iic (antipodalConfig (.node Gl Gr) S)).ncard := by
  have h : rootConfigsIn (.node Gl Gr) S =
      (fun d : RootConfig (.node Gl Gr) => d.1) '' Set.Iic (antipodalConfig (.node Gl Gr) S) := by
    ext c
    constructor
    · intro hc
      have hc' := rootConfigsIn_subset hG hGS hc
      exact ⟨⟨c, hc'⟩, Set.mem_Iic.2 ((mem_rootConfigsIn_iff_le hG hGS ⟨c, hc'⟩).1 hc), rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (mem_rootConfigsIn_iff_le hG hGS d).2 (Set.mem_Iic.1 hd)
  exact h ▸ Set.ncard_image_of_injective (f := fun d : RootConfig (.node Gl Gr) => d.1) _
    fun a b hab => RootConfig.ext hab

-- **Corollary 12.** For a fixed gene tree, the species trees with the most root configurations
-- are those with the same antipodal pairs as the matching pair.
theorem forall_ncard_rootConfigsIn_le_iff {Gl Gr S : PlaneTree α}
    (hG : (PlaneTree.node Gl Gr).leaves.Nodup) (hGS : S.leaves = (PlaneTree.node Gl Gr).leaves) :
    (∀ S' : PlaneTree α, S'.leaves = (PlaneTree.node Gl Gr).leaves →
        (rootConfigsIn (.node Gl Gr) S').ncard ≤ (rootConfigsIn (.node Gl Gr) S).ncard) ↔
      ∀ x ∈ (PlaneTree.node Gl Gr).leaves, ∀ y ∈ (PlaneTree.node Gl Gr).leaves,
        (Antipodal S x y ↔ Antipodal (.node Gl Gr) x y) := by
  obtain ⟨Sl, Sr, rfl⟩ := exists_node_of_leaves_eq hGS
  rw [← nonAntipodalNodes_eq_top_iff hG hGS]
  have hle : ∀ S' : PlaneTree α, S'.leaves = (PlaneTree.node Gl Gr).leaves →
      (rootConfigsIn (.node Gl Gr) S').ncard ≤ Nat.card (RootConfig (.node Gl Gr)) := by
    intro S' hS'
    rw [ncard_rootConfigsIn hG hS', ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  constructor
  · intro h
    have h1 := h _ rfl
    rw [ncard_rootConfigsIn hG rfl, antipodalConfig_self hG, Set.Iic_top,
      ncard_rootConfigsIn hG hGS] at h1
    have huniv := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h1
    have htop : antipodalConfig (.node Gl Gr) (.node Sl Sr) = ⊤ :=
      top_le_iff.1 (show ⊤ ∈ Set.Iic _ from huniv ▸ Set.mem_univ _)
    rw [antipodalConfig] at htop
    exact (RootConfig.orderIso _).symm.injective (htop.trans (OrderIso.map_top _).symm)
  · intro h S' hS'
    rw [ncard_rootConfigsIn hG hGS, antipodalConfig, h, OrderIso.map_top, Set.Iic_top,
      Set.ncard_univ]
    exact hle S' hS'

end NonMatching

/-! ### The statement of the page -/

/-- **Cartesian product decomposition of the ancestral configuration lattice** (Lappo and
Rosenberg, Theorem 6, Propositions 7, 8 and 10, Theorem 11 and Corollary 12). Labeled topologies
are planar rooted binary trees with leaves labeled by $\alpha$. For a species tree $S$, the gene
tree of the same topology and the lattice $C(S)$ of their root ancestral configurations ordered
by coalescence (`RootConfig`), the Hasse diagram $D(S)$ is the covering relation $\lessdot$ of
$C(S)$; for the root subtrees of a tree, $C$ is taken with none for a single leaf
(`SubtreeRootConfig`), so that $D$ of a single leaf is the empty digraph. For a partial order $P$,
the Hasse diagram of `WithTop P` is the diagram of $P$ with a new node and an edge to it from each
maximal element of $P$, a single node when $P$ is empty: for $P = C(S)$, whose greatest element
$m$ is its only maximal element, it is $\widehat{D(S)}$, with the edge $m \to m'$.

1. *Theorem 6.* For a species tree with at least two leaves and root subtrees $l$ and $r$, there
   is a bijection $e$ from $C(S)$ onto the pairs of vertices of $\widehat{D(l)}$ and
   $\widehat{D(r)}$ such that $b$ covers $a$ exactly when $e(a)$ and $e(b)$ have the same first
   coordinate and the second coordinate of $e(b)$ covers that of $e(a)$, or the same second
   coordinate and the first coordinate of $e(b)$ covers that of $e(a)$: $D(S)$ is isomorphic to
   the Cartesian product $\widehat{D(l)} \mathbin\square \widehat{D(r)}$. Hence
   $c(S) = (c(l) + 1)(c(r) + 1)$, with $c(l) = 0$ for a single leaf.
2. *Proposition 7.* Every $D(S)$ is obtained from the empty digraph and the one-node digraph by
   repeated use of $D_1 \mathbin{\widehat\square} D_2 = \widehat{D_1} \mathbin\square
   \widehat{D_2}$ (`HatBoxGenerated`), up to isomorphism.
3. *Proposition 8.* If $C_p$ is a caterpillar with $p$ leaves (each of its internal nodes has a
   leaf as a child; `IsCaterpillar`) and $S'$ has $n + 1$ leaves, then the number of maximal
   chains of `WithTop (SubtreeRootConfig S') × WithTop (SubtreeRootConfig C_p)`, whose Hasse
   diagram is $D(S') \mathbin{\widehat\square} D(C_p)$, is
   $\binom{n + p - 1}{p - 1}$ times the number of maximal chains of $C(S')$, the number of
   labeled histories of $S'$ (one, the empty chain, when $S'$ is a single leaf).
4. *Proposition 10, Theorem 11 and Corollary 12.* Let $G$ be a gene tree with at least two leaves
   and distinct labels, and $S$ a species tree whose leaves carry the same labels. Let $C(G, S)$
   be the set of root configurations of the realizations of $G$ in $S$ (`rootConfigsIn`), and
   $\mathbf c$ the root configuration of $(G, G)$ in which exactly the coalescences of
   non-antipodal pairs of lineages have happened (`antipodalConfig`), two lineages being
   antipodal when some leaf below one and some leaf below the other lie in different subtrees of
   the root of $S$ (`Antipodal`). Then $C(G, S) \subseteq C(G, G)$; a root configuration of
   $(G, G)$ is in $C(G, S)$ exactly when it lies on a directed path of $D(G, G)$ from its least
   element, the configuration of all leaf lineages, to $\mathbf c$; and $b$ covers $a$ in
   $C(G, S)$, ordered by coalescence, exactly when $(a, b)$ is an edge of such a path: $D(G, S)$
   is the subgraph of $D(G, G)$ formed by these paths. Finally, a species tree $S$ with the labels
   of $G$ has the largest number $c(G, S)$ of root configurations among all such species trees
   exactly when two leaves of $G$ are antipodal for $(G, S)$ if and only if they are antipodal for
   $(G, G)$. -/
theorem rootConfig_hasse_cartesianProduct :
    (∀ l r : PlaneTree α,
      (∃ e : RootConfig (.node l r) ≃ WithTop (SubtreeRootConfig l) × WithTop (SubtreeRootConfig r),
        ∀ a b, a ⋖ b ↔ (e a).1 = (e b).1 ∧ (e a).2 ⋖ (e b).2 ∨
          (e a).2 = (e b).2 ∧ (e a).1 ⋖ (e b).1) ∧
      Nat.card (RootConfig (.node l r)) =
        (Nat.card (SubtreeRootConfig l) + 1) * (Nat.card (SubtreeRootConfig r) + 1)) ∧
    (∀ t : PlaneTree α, HatBoxGenerated (SubtreeRootConfig t)) ∧
    (∀ s c : PlaneTree α, Epidemiology.TransmissionTrees.IsCaterpillar c.shape →
      Nat.card (Flag (WithTop (SubtreeRootConfig s) × WithTop (SubtreeRootConfig c))) =
        (s.leaves.card - 1 + (c.leaves.card - 1)).choose (c.leaves.card - 1) *
          Nat.card (Flag (SubtreeRootConfig s))) ∧
    (∀ Gl Gr S : PlaneTree α, (PlaneTree.node Gl Gr).leaves.Nodup →
      S.leaves = (PlaneTree.node Gl Gr).leaves →
      rootConfigsIn (.node Gl Gr) S ⊆ rootConfigs (.node Gl Gr) ∧
      (∀ d : RootConfig (.node Gl Gr), d.1 ∈ rootConfigsIn (.node Gl Gr) S ↔
        ∃ p : List (RootConfig (.node Gl Gr)), p.IsChain (· ⋖ ·) ∧ p.head? = some ⊥ ∧
          p.getLast? = some (antipodalConfig (.node Gl Gr) S) ∧ d ∈ p) ∧
      (∀ a b : {d : RootConfig (.node Gl Gr) // d.1 ∈ rootConfigsIn (.node Gl Gr) S},
        a ⋖ b ↔ ∃ p : List (RootConfig (.node Gl Gr)), p.IsChain (· ⋖ ·) ∧ p.head? = some ⊥ ∧
          p.getLast? = some (antipodalConfig (.node Gl Gr) S) ∧ [a.1, b.1] <:+: p) ∧
      ((∀ S' : PlaneTree α, S'.leaves = (PlaneTree.node Gl Gr).leaves →
          (rootConfigsIn (.node Gl Gr) S').ncard ≤ (rootConfigsIn (.node Gl Gr) S).ncard) ↔
        ∀ x ∈ (PlaneTree.node Gl Gr).leaves, ∀ y ∈ (PlaneTree.node Gl Gr).leaves,
          (Antipodal S x y ↔ Antipodal (.node Gl Gr) x y))) :=
  ⟨fun l r => ⟨⟨(RootConfig.prodOrderIso l r).toEquiv, RootConfig.covBy_iff_prodOrderIso⟩,
      RootConfig.card_node l r⟩,
    hatBoxGenerated_subtreeRootConfig, card_flag_withTop_prod_of_isCaterpillar,
    fun _ _ _ hG hGS => ⟨rootConfigsIn_subset hG hGS, mem_rootConfigsIn_iff_exists_path hG hGS,
      covBy_iff_exists_path hG hGS, forall_ncard_rootConfigsIn_le_iff hG hGS⟩⟩

end Domains.Biology.PopulationGenetics.AncestralConfiguration

end
