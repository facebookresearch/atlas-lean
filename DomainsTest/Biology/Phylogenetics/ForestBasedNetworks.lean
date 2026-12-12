/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ForestBasedNetworks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation

/-!
# Small arboreal networks

Tests distinguish a subdivision forest from one tree and test the effect of retaining unary tree
vertices in the definition of a semi-binary network. All three examples use ordinary graph
isomorphism, not homeomorphism after suppression of unary vertices.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.ForestBasedNetworks

open Domains.Biology.Phylogenetics.ForestBasedNetworks SimpleGraph Relation

private theorem acyclic_of_forward {n : ℕ} {D : Digraph (Fin n)}
    (order : ∀ u v, D.Adj u v → u < v) : D.IsAcyclic := by
  intro v h
  have forward {a b} (p : TransGen D.Adj a b) : a < b := by
    induction p with
    | single h => exact order _ _ h
    | tail _ h ih => exact ih.trans (order _ _ h)
  exact lt_irrefl v (forward h)

private theorem tree_of_distances {V : Type*} [Finite V] (G : SimpleGraph V)
    (o : V) (d : V → ℕ) (step : ∀ x, x ≠ o → ∃ y, d y < d x ∧ G.Adj y x)
    (size : Nat.card G.edgeSet + 1 = Nat.card V) : G.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨G.connected_iff_exists_forall_reachable.mpr ⟨o, ?_⟩,
    size⟩
  intro x
  induction x using (measure d).wf.induction with
  | h x ih =>
    by_cases hx : x = o
    · subst x; exact .rfl
    obtain ⟨y, hy, hxy⟩ := step x hx
    exact (ih y hy).trans hxy.reachable

private def singletonOn : NetworkOn (Set.univ : Set (Fin 1)) where
  toDigraph := ⊥
  valid := {
    finite := inferInstance
    acyclic := acyclic_of_forward (by decide)
    connected := by decide
    root := ⟨0, fun _ => id⟩
    rootBranches := fun r _ => Or.inl fun v => Subsingleton.elim v r
    semiBinary := by unfold IsHybrid ExistsUnique; decide }
  leafSet := fun _ => ⟨fun _ => Set.mem_univ _, fun _ _ => id⟩

-- The singleton is both a root and a leaf. Neither trivial-forest criterion can hold, since
-- a subdivision forest must have at least two different components.
example : IsRoot singletonOn.toDigraph 0 ∧ IsSink singletonOn.toDigraph 0 ∧
    (¬ ∃ F, IsSubdivisionForest singletonOn.toDigraph F ∧
      ∀ u, ∃! x, (fromRel F.Adj).Reachable u x ∧ x ∈ (Set.univ : Set (Fin 1))) ∧
    ¬ ∃ P, IsSubdivisionForest singletonOn.toDigraph P ∧ singletonOn.toDigraph.IsBranching P := by
  have hn : ¬ IsForestBased singletonOn.toDigraph := by
    rintro ⟨F, hf⟩
    obtain ⟨u, v, huv⟩ := hf.separated
    obtain rfl := Subsingleton.elim u v
    exact huv (.refl _)
  obtain ⟨h₁, h₂⟩ := trivialForest_iff singletonOn
  exact ⟨fun _ => id, fun _ => id, mt h₁.mpr hn, mt h₂.mpr hn⟩

/-- The one-root cherry has arcs from 0 to the two leaves 1 and 2 and no other arcs.
Sources: example derived here from Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §§2–3,
https://doi.org/10.1007/s11538-022-01081-9. -/
abbrev cherry : Digraph (Fin 3) := Digraph.mk' fun u v => decide (u = 0 ∧ v ≠ 0)

private theorem cherry_tree : (fromRel cherry.Adj).IsTree := by
  apply tree_of_distances _ 0 (![0, 1, 1] : Fin 3 → ℕ)
  · decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide

private theorem cherry_network : IsNetwork cherry where
  finite := inferInstance
  acyclic := acyclic_of_forward (by decide)
  connected := cherry_tree.connected
  root := ⟨0, by unfold IsRoot; decide⟩
  rootBranches := by unfold IsRoot; decide
  semiBinary := by unfold IsHybrid ExistsUnique; decide

private abbrev cherryPath : Digraph (Fin 3) :=
  Digraph.mk' fun u v => decide (u = 0 ∧ v = 1)

private theorem cherry_forest : IsSubdivisionForest cherry cherryPath where
  acyclic := acyclic_of_forward (by decide)
  undirected := cherry_tree.isAcyclic.anti (by
    change ∀ ⦃u v⦄, (fromRel cherryPath.Adj).Adj u v → (fromRel cherry.Adj).Adj u v
    decide)
  parent := by decide
  separated := ⟨0, 2, by decide⟩
  sub := by change ∀ ⦃u v⦄, cherryPath.Adj u v → cherry.Adj u v; decide
  leaves := by unfold IsSink; decide
  contact := by decide

/-- The one-root, two-leaf cherry is arboreal and forest-based, but not proper forest-based.
A subdivision forest keeps only `0 → 1` and has singleton component `2`.
Sources: example derived here from Huber, Moulton & Scholz, *Forest-Based Networks* (2022),
§§2–3 and Theorem 3 (single-root case), https://doi.org/10.1007/s11538-022-01081-9. -/
theorem cherry_not_proper : IsNetwork cherry ∧ (fromRel cherry.Adj).IsTree ∧
    (∀ r, IsRoot cherry r ↔ r = 0) ∧ (∀ x, IsSink cherry x ↔ x = 1 ∨ x = 2) ∧
    IsForestBased cherry ∧ ¬ IsProperForestBased cherry := by
  have roots : ∀ r, IsRoot cherry r ↔ r = 0 := by unfold IsRoot; decide
  refine ⟨cherry_network, cherry_tree, roots, by unfold IsSink; decide,
    ⟨cherryPath, cherry_forest⟩, ?_⟩
  have one : Nat.card {r // IsRoot cherry r} = 1 := Nat.card_eq_one_iff_exists.mpr
    ⟨⟨0, (roots 0).mpr rfl⟩, fun r => Subtype.ext ((roots _).mp r.property)⟩
  intro h
  have bound := h.1
  omega

private abbrev cherryTaxa : {s : Set (Fin 3) // s.Nontrivial} :=
  ⟨{v | v ≠ 0}, 1, by decide, 2, by decide, by decide⟩

private def cherryOn : NetworkOn cherryTaxa.val where
  toDigraph := cherry
  valid := cherry_network
  leafSet := by change ∀ v, (∀ w, ¬ cherry.Adj v w) ↔ v ≠ 0; decide

private theorem cherry_binary : IsBinaryNetwork cherry where
  toIsNetwork := cherry_network
  binary := by unfold IsHybrid IsSink; decide

-- The same cherry has a singleton-leaf base forest and a support tree on both taxa.
example : (∃ F, IsSubdivisionForest cherry F ∧
    ∀ u, ∃! x, (fromRel F.Adj).Reachable u x ∧ x ∈ cherryTaxa.val) ∧
    ∃ T ≤ cherry, T.IsRootedTree 0 ∧ ∀ v, IsSink T v ↔ v ∈ cherryTaxa.val := by
  have h : IsForestBased cherry := ⟨cherryPath, cherry_forest⟩
  exact ⟨(trivialForest_iff cherryOn).1.mp h, exists_supportTree (X := cherryTaxa) cherryOn
    cherry_binary (by change ∀ r, (∀ u, ¬ cherry.Adj u r) ↔ r = 0; decide) h⟩

/-- The two-root network with arcs `0 → 2,5`, `1 → 3,6`, `2 → 4`, `3 → 4`, `4 → 7`.
The two unary tree vertices 2 and 3 each have the hybrid 4 as their only child.
Sources: example derived here from the semi-binary definition of Huber, Moulton & Scholz,
*Forest-Based Networks* (2022), §2, https://doi.org/10.1007/s11538-022-01081-9. -/
abbrev doubleUnary : Digraph (Fin 8) := Digraph.mk' fun u v => decide
  ((u = 0 ∧ (v = 2 ∨ v = 5)) ∨ (u = 1 ∧ (v = 3 ∨ v = 6)) ∨
    ((u = 2 ∨ u = 3) ∧ v = 4) ∨ (u = 4 ∧ v = 7))

private theorem doubleUnary_tree : (fromRel doubleUnary.Adj).IsTree := by
  apply tree_of_distances _ 4 (![2, 2, 1, 1, 0, 3, 3, 1] : Fin 8 → ℕ)
  · decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide

private theorem doubleUnary_network : IsNetwork doubleUnary where
  finite := inferInstance
  acyclic := acyclic_of_forward (by decide)
  connected := doubleUnary_tree.connected
  root := ⟨0, by unfold IsRoot; decide⟩
  rootBranches := by unfold IsRoot; decide
  semiBinary := by unfold IsHybrid ExistsUnique; decide

/-- This arboreal semi-binary network on three leaves has exactly two roots. Its sole hybrid has
a non-hybrid child and hence meets the chain condition with a one-vertex chain. Nevertheless it
is not forest-based: both unary parents of the hybrid must retain their only outgoing arc.
Sources: counterexample derived here using the literal degree conditions in Huber, Moulton &
Scholz, *Forest-Based Networks* (2022), §2 and Theorem 3,
https://doi.org/10.1007/s11538-022-01081-9. -/
theorem doubleUnary_not_forestBased : IsNetwork doubleUnary ∧ (fromRel doubleUnary.Adj).IsTree ∧
    (∀ r, IsRoot doubleUnary r ↔ r = 0 ∨ r = 1) ∧
    (∀ x, IsSink doubleUnary x ↔ x = 5 ∨ x = 6 ∨ x = 7) ∧
    (∀ h, IsHybrid doubleUnary h ↔ h = 4) ∧
    (∀ h, IsHybrid doubleUnary h → ∃ l : List (Fin 8), l.Nodup ∧ l.head? = some h ∧
      l.IsChain (fun a b => ∃ k, IsHybrid doubleUnary k ∧ doubleUnary.Adj a k ∧
        doubleUnary.Adj b k) ∧ ∃ v, l.getLast? = some v ∧
        ∃ w, doubleUnary.Adj v w ∧ ¬ IsHybrid doubleUnary w) ∧ ¬ IsForestBased doubleUnary := by
  have hh : ∀ h, IsHybrid doubleUnary h ↔ h = 4 := by unfold IsHybrid; decide
  refine ⟨doubleUnary_network, doubleUnary_tree, by unfold IsRoot; decide,
    by unfold IsSink; decide, hh, ?_, ?_⟩
  · intro h hhy
    obtain rfl := (hh h).mp hhy
    exact ⟨[4], by simp, rfl, by simp, 4, rfl, 7, by decide, by unfold IsHybrid; decide⟩
  · rintro ⟨F, hf⟩
    have forced (v : Fin 8) (hv : v = 2 ∨ v = 3) : F.Adj v 4 := by
      have child : ∀ u : Fin 8, u = 2 ∨ u = 3 → ∀ w, doubleUnary.Adj u w ↔ w = 4 := by decide
      by_contra h
      have sink : IsSink F v := fun w e => h (((child _ hv _).mp (hf.sub e)) ▸ e)
      exact (hf.leaves v).mp sink 4 ((child _ hv _).mpr rfl)
    exact (by decide : (2 : Fin 8) ≠ 3) (hf.parent (forced 2 (Or.inl rfl))
      (forced 3 (Or.inr rfl)))

/-- The cherry with one edge subdivided: `0 → 1 → 2` and `0 → 3`; 2 and 3 are the leaves.
Sources: example derived here from Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
abbrev subdividedCherry : Digraph (Fin 4) := Digraph.mk' fun u v => decide
  ((u = 0 ∧ (v = 1 ∨ v = 3)) ∨ (u = 1 ∧ v = 2))

private theorem subdivided_tree : (fromRel subdividedCherry.Adj).IsTree := by
  apply tree_of_distances _ 0 (![0, 1, 2, 1] : Fin 4 → ℕ)
  · decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide

private theorem subdivided_network : IsNetwork subdividedCherry where
  finite := inferInstance
  acyclic := acyclic_of_forward (by decide)
  connected := subdivided_tree.connected
  root := ⟨0, by unfold IsRoot; decide⟩
  rootBranches := by unfold IsRoot; decide
  semiBinary := by unfold IsHybrid ExistsUnique; decide

private theorem certify_cluster {n : ℕ} {X : Type*} (D : Digraph (Fin n)) (leaf : X → Fin n)
    (C : Fin n → X → Prop) (forward : ∀ u v, D.Adj u v → u < v)
    (step : ∀ v x, C v x ↔ v = leaf x ∨ ∃ w, D.Adj v w ∧ C w x) (v : Fin n) (x : X) :
    ReflTransGen D.Adj v (leaf x) ↔ C v x := by
  induction v using (measure (fun v : Fin n => n - v.val)).wf.induction with
  | h v ih =>
    have step_ih {w} (e : D.Adj v w) : ReflTransGen D.Adj w (leaf x) ↔ C w x := by
      apply ih w
      change n - w.val < n - v.val
      have hw := w.isLt
      have hwv : v.val < w.val := forward _ _ e
      omega
    rw [ReflTransGen.cases_head_iff, step v x]
    exact or_congr_right (exists_congr fun _ => and_congr_right fun e => step_ih e)

/-- The two taxa of the cherry label vertices 1 and 2, respectively.
Sources: example derived here using Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
def cherryLeaf : Bool ≃ {v // IsSink cherry v} where
  toFun x := ⟨if x then 2 else 1, by cases x <;> unfold IsSink <;> decide⟩
  invFun v := decide (v.val = 2)
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    rintro ⟨v, hv⟩
    apply Subtype.ext
    have h : ∀ w : Fin 3, (∀ u, ¬ cherry.Adj w u) → (if w = 2 then 2 else 1) = w := by decide
    simpa using h v hv

/-- The same two taxa of the subdivided cherry label vertices 2 and 3, respectively.
Sources: example derived here using Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
def subdividedLeaf : Bool ≃ {v // IsSink subdividedCherry v} where
  toFun x := ⟨if x then 3 else 2, by cases x <;> unfold IsSink <;> decide⟩
  invFun v := decide (v.val = 3)
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    rintro ⟨v, hv⟩
    apply Subtype.ext
    have h : ∀ w : Fin 4, (∀ u, ¬ subdividedCherry.Adj w u) →
        (if w = 3 then 3 else 2) = w := by decide
    simpa using h v hv

private abbrev C₁ (v : Fin 3) (x : Bool) : Prop := v = 0 ∨ v = (cherryLeaf x).val
private abbrev C₂ (v : Fin 4) (x : Bool) : Prop :=
  v = 0 ∨ v = (subdividedLeaf x).val ∨ (v = 1 ∧ x = false)

/-- The cherry and its one-edge subdivision are arboreal networks on the same two labeled leaves.
Neither has a bad (hybrid-to-hybrid) arc; their leaf cluster systems agree. There is no vertex
bijection at all between them and hence no leaf-preserving graph isomorphism.
Sources: counterexample derived here using Huber, Moulton & Scholz, *Forest-Based Networks*
(2022), §§2, 6 and Proposition 2, https://doi.org/10.1007/s11538-022-01081-9. -/
theorem subdivision_same_clusters : IsNetwork cherry ∧ IsNetwork subdividedCherry ∧
    (fromRel cherry.Adj).IsTree ∧ (fromRel subdividedCherry.Adj).IsTree ∧
    (∀ v, IsSink cherry v ↔ v ∈ Set.range (fun b => (cherryLeaf b).val)) ∧
    (∀ v, IsSink subdividedCherry v ↔ v ∈ Set.range (fun b => (subdividedLeaf b).val)) ∧
    (∀ v, ¬ IsHybrid cherry v) ∧ (∀ v, ¬ IsHybrid subdividedCherry v) ∧
    clusterSystem cherry cherryLeaf = clusterSystem subdividedCherry subdividedLeaf ∧
    IsEmpty (Fin 3 ≃ Fin 4) := by
  refine ⟨cherry_network, subdivided_network, cherry_tree, subdivided_tree,
    by change ∀ v, (∀ w, ¬ cherry.Adj v w) ↔ ∃ b, (cherryLeaf b).val = v; decide,
    by change ∀ v, (∀ w, ¬ subdividedCherry.Adj v w) ↔ ∃ b, (subdividedLeaf b).val = v; decide,
    by unfold IsHybrid; decide, by unfold IsHybrid; decide, ?_, ?_⟩
  · have h₁ := certify_cluster cherry (fun b => (cherryLeaf b).val) C₁ (by decide) (by decide)
    have h₂ := certify_cluster subdividedCherry (fun b => (subdividedLeaf b).val) C₂
      (by decide) (by decide)
    let f : Fin 3 → Fin 4 := ![0, 2, 3]
    let g : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    have hf : ∀ v x, C₂ (f v) x ↔ C₁ v x := by decide
    have hg : ∀ v x, C₁ (g v) x ↔ C₂ v x := by decide
    ext S
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨f v, Set.ext fun x => (h₂ _ x).trans ((hf v x).trans (h₁ _ x).symm)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨g v, Set.ext fun x => (h₁ _ x).trans ((hg v x).trans (h₂ _ x).symm)⟩
  · exact ⟨fun e => by simpa using Fintype.card_congr e⟩

end DomainsTest.Biology.Phylogenetics.ForestBasedNetworks
