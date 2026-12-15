/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Leaf-labelled counts of tree-child and normal networks from vertex-labelled ones

Fuchs, Gittenberger and Mansouri pass from the numbers $T_{k,n}$ and $N_{k,n}$ of
vertex-labelled tree-child and normal networks with $n$ vertices and $k$ reticulation vertices to
the numbers $\tilde T_{k,\ell}$ and $\tilde N_{k,\ell}$ of leaf-labelled ones with $\ell$ leaves:
$\tilde\star_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,\star_{k,\,2\ell + 2k - 1}$ for
$\star \in \{T, N\}$. This module proves both relations for the counts of
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`.

## Main results

* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.leafLabelledCount_eq`: the
  leaf-labelled counts of tree-child and of normal networks from the vertex-labelled ones.

## Implementation notes

Write $n = 2\ell + 2k - 1$. The proof counts in two ways the presentations whose isomorphism
classes the leaf-labelled counts count: a tree-child (resp. normal) network on `Fin n` with a
root and $k$ reticulations, together with an injective labelling by `Fin ℓ` whose image is its
set of leaves.

* *Each network has $\ell!$ leaf labellings.* Every vertex `v` of a network with root `r` has
  $2[v \text{ is a leaf}] + 2[v \text{ is a reticulation}] + \operatorname{outdeg} v
  = 1 + \operatorname{indeg} v + [v = r]$, and the out-degrees and the in-degrees both sum to the
  number of edges, so a network on `Fin n` with $k$ reticulations has exactly $\ell$ leaves.
  There are thus $\ell!\,\star_{k,n}$ presentations.
* *Each isomorphism class has $n!$ presentations.* The permutations of `Fin n` act on the
  presentations by renaming the vertices, and two presentations are isomorphic exactly when they
  lie in one orbit. The action is free: an automorphism of a tree-child network that fixes every
  leaf fixes every vertex, by induction from the leaves up, since a vertex with a child has a
  child that is no reticulation, and that child has the vertex as its only parent. The
  orbit–stabilizer theorem then gives $n!\,\tilde\star_{k,\ell} = \ell!\,\star_{k,n}$.

The source states both relations, with a reference to the authors' earlier paper; the proof
above is derived here.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Section 1 (the networks, the
  four counts, and the relations in the displays following Eq. (4) and Eq. (6)).
-/

public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree)

/-! ### Invariance under isomorphism -/

section Iso

variable {V W : Type*} {G : Digraph V} {H : Digraph W} (e : V ≃ W)

/-- An isomorphism keeps out-degrees. -/
private theorem outDegree_iso (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (v : V) :
    outDegree H (e v) = outDegree G v :=
  (Nat.card_congr (e.subtypeEquiv fun w => hG v w)).symm

/-- The adjacency of the target of an isomorphism, read through its inverse. -/
private theorem adj_symm (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (a b : W) :
    H.Adj a b ↔ G.Adj (e.symm a) (e.symm b) := by
  rw [hG, e.apply_symm_apply, e.apply_symm_apply]

variable [Finite V] [Finite W]

/-- An isomorphism keeps in-degrees. -/
private theorem inDegree_iso (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (v : V) :
    inDegree H (e v) = inDegree G v :=
  (Nat.card_congr (e.subtypeEquiv fun u => hG u v)).symm

/-- An isomorphism carries a network rooted at `r` to a network rooted at `e r`. -/
private theorem isNetwork_iso {r : V} (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (h : IsNetwork G r) : IsNetwork H (e r) := by
  obtain ⟨hacyc, hreach, hr0, hr2, hdeg⟩ := h
  refine ⟨fun w hw => hacyc (e.symm w) ?_, fun w => ?_, ?_, ?_, fun w hw => ?_⟩
  · exact Relation.TransGen.lift e.symm (fun a b hab => (adj_symm e hG a b).mp hab) w w hw
  · simpa [Function.onFun] using
      Relation.ReflTransGen.lift e (fun a b hab => (hG a b).mp hab) r (e.symm w) (hreach (e.symm w))
  · rw [inDegree_iso e hG, hr0]
  · rw [outDegree_iso e hG, hr2]
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [inDegree_iso e hG, outDegree_iso e hG]
    exact hdeg v fun hv => hw (hv ▸ rfl)

/-- An isomorphism keeps reticulations. -/
private theorem isReticulation_iso (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (v : V) :
    IsReticulation H (e v) ↔ IsReticulation G v := by
  rw [IsReticulation, IsReticulation, inDegree_iso e hG]

/-- An isomorphism carries a tree-child network to a tree-child network. -/
private theorem isTreeChild_iso {r : V} (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (h : IsTreeChild G r) : IsTreeChild H (e r) := by
  refine ⟨isNetwork_iso e hG h.1, fun w hw => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [outDegree_iso e hG] at hw
  obtain ⟨u, hvu, hu⟩ := h.2 v hw
  exact ⟨e u, (hG v u).mp hvu, by rwa [isReticulation_iso e hG]⟩

/-- An isomorphism carries a normal network to a normal network. -/
private theorem isNormal_iso {r : V} (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (h : IsNormal G r) : IsNormal H (e r) :=
  ⟨isTreeChild_iso e hG h.1, fun u v w huv huw hwv =>
    h.2 (e.symm u) (e.symm v) (e.symm w) ((adj_symm e hG u v).mp huv)
      ((adj_symm e hG u w).mp huw)
      (Relation.TransGen.lift e.symm (fun a b hab => (adj_symm e hG a b).mp hab) w v hwv)⟩

/-- An isomorphism keeps the number of reticulations. -/
private theorem reticulationCount_iso (hG : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) :
    reticulationCount H = reticulationCount G :=
  (Nat.card_congr (e.subtypeEquiv fun v => (isReticulation_iso e hG v).symm)).symm

end Iso

/-! ### The number of leaves -/

/-- **A network on `2ℓ + 2k - 1` vertices with `k` reticulations has `ℓ` leaves**, by the degree
sum. Every vertex `v` has
`2 [v is a leaf] + 2 [v is a reticulation] + outdeg v = 1 + indeg v + [v = r]`, and the
out-degrees and the in-degrees both sum to the number of edges. -/
private theorem leafCount_eq_of_isNetwork {k ℓ : ℕ} {G : Digraph (Fin (2 * ℓ + 2 * k - 1))}
    {r : Fin (2 * ℓ + 2 * k - 1)} (hG : IsNetwork G r) (hk : reticulationCount G = k) :
    leafCount G = ℓ := by
  classical
  obtain ⟨-, -, hr0, hr2, hdeg⟩ := hG
  have hin (v) : inDegree G v = ∑ u, if G.Adj u v then 1 else 0 := by
    rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hout (v) : outDegree G v = ∑ w, if G.Adj v w then 1 else 0 := by
    change Nat.card {w // G.Adj v w} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hpt (v) : 2 * (if outDegree G v = 0 then 1 else 0) +
      2 * (if inDegree G v = 2 then 1 else 0) + outDegree G v =
        1 + inDegree G v + (if v = r then 1 else 0) := by
    by_cases hv : v = r
    · subst hv
      simp [hr0, hr2]
    · rcases hdeg v hv with ⟨h1, h0 | h2⟩ | ⟨h2, h1⟩
      · simp [h0, h1, hv]
      · simp [h1, h2, hv]
      · simp [h1, h2, hv]
  have hsum := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hpt v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hsum
  have hL : leafCount G = (Finset.univ.filter fun v => outDegree G v = 0).card := by
    rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : reticulationCount G = (Finset.univ.filter fun v => inDegree G v = 2).card := by
    change Nat.card {v // inDegree G v = 2} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE : ∑ v, outDegree G v = ∑ v, inDegree G v := by
    simp only [hin, hout]
    exact Finset.sum_comm
  simp only [Nat.cast_id, ← hL, ← hR, hk, hE, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Finset.filter_eq', Finset.mem_univ, ite_true,
    Finset.card_singleton] at hsum
  omega

/-! ### Automorphisms fixing the leaves -/

/-- **An automorphism of a tree-child network that fixes every leaf is the identity.** By
induction from the leaves up: a vertex `v` with a child has a child `w` that is no reticulation;
`w` is fixed by induction and has `v` as its only parent, so the parent `e v` of `e w = w` is
`v`. -/
private theorem apply_eq_self_of_isTreeChild {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (hG : IsTreeChild G r) (e : V ≃ V) (he : ∀ u v, G.Adj u v ↔ G.Adj (e u) (e v))
    (hleaf : ∀ v, outDegree G v = 0 → e v = v) (v : V) : e v = v := by
  obtain ⟨⟨hacyc, -, hr0, -, hdeg⟩, htc⟩ := hG
  have hwf : WellFounded fun a b : V => G.Adj b a :=
    (Digraph.isAcyclic_iff_wellFounded (G := ⟨fun a b => G.Adj b a⟩)).mp fun v hv =>
      hacyc v (Relation.transGen_swap.mp hv)
  refine hwf.induction (C := fun x => e x = x) v fun v ih => ?_
  by_cases h0 : outDegree G v = 0
  · exact hleaf v h0
  obtain ⟨w, hvw, hw⟩ := htc v h0
  have : Nonempty {u // G.Adj u w} := ⟨⟨v, hvw⟩⟩
  have hwr : w ≠ r := by
    rintro rfl
    exact (Nat.card_pos (α := {u // G.Adj u w})).ne' hr0
  have hw1 : inDegree G w = 1 := by
    rcases hdeg w hwr with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact h1
    · exact absurd h2 hw
  have hpar : G.Adj (e v) w := by simpa [ih w hvw] using (he v w).mp hvw
  have : Subsingleton {u // G.Adj u w} := (Nat.card_eq_one_iff_unique.mp hw1).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨e v, hpar⟩ : {u // G.Adj u w}) ⟨v, hvw⟩)

/-! ### Renaming the vertices of a presentation -/

/-- The digraph `G` with its vertices renamed along `e`. -/
private def mapGraph {V W : Type*} (e : V ≃ W) (G : Digraph V) : Digraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)

/-- Renaming along `e` is an isomorphism along `e`. -/
private theorem adj_mapGraph {V W : Type*} (e : V ≃ W) (G : Digraph V) (u v : V) :
    G.Adj u v ↔ (mapGraph e G).Adj (e u) (e v) := by
  simp [mapGraph]

/-- A presentation with its vertices renamed along a permutation `e`: the graph, the root and the
leaf labelling are carried along `e`. -/
private def transport {m ℓ : ℕ} (e : Equiv.Perm (Fin m)) (p : LeafLabelled m ℓ) :
    LeafLabelled m ℓ :=
  ⟨(mapGraph e p.val.1, e p.val.2.1, e ∘ p.val.2.2), e.injective.comp p.2.1, fun w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    dsimp only
    rw [outDegree_iso e (adj_mapGraph e p.val.1), p.2.2]
    simp⟩

/-- Renaming `p` along `e` gives `q` exactly when `e` carries the root, the labelled leaves and the
edges of `p` to those of `q`. -/
private theorem transport_eq_iff {m ℓ : ℕ} (e : Equiv.Perm (Fin m)) (p q : LeafLabelled m ℓ) :
    transport e p = q ↔ e p.val.2.1 = q.val.2.1 ∧ (∀ i, e (p.val.2.2 i) = q.val.2.2 i) ∧
      ∀ u v, p.val.1.Adj u v ↔ q.val.1.Adj (e u) (e v) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl, adj_mapGraph e p.val.1⟩
  · rintro ⟨hr, hl, ha⟩
    refine Subtype.ext (Prod.ext ?_ (Prod.ext hr (funext hl)))
    ext u v
    change p.val.1.Adj (e.symm u) (e.symm v) ↔ q.val.1.Adj u v
    simpa using ha (e.symm u) (e.symm v)

/-- Two presentations are isomorphic exactly when a renaming carries one to the other. -/
private theorem leafLabelledIso_iff {m ℓ : ℕ} (p q : LeafLabelled m ℓ) :
    LeafLabelledIso p q ↔ ∃ e : Equiv.Perm (Fin m), transport e p = q := by
  simp only [transport_eq_iff]
  rfl

/-- A renaming that fixes a tree-child presentation is the identity. -/
private theorem eq_one_of_transport_eq {m ℓ : ℕ} {e : Equiv.Perm (Fin m)} {p : LeafLabelled m ℓ}
    (hp : IsTreeChild p.val.1 p.val.2.1) (h : transport e p = p) : e = 1 := by
  obtain ⟨-, hl, ha⟩ := (transport_eq_iff e p p).mp h
  refine Equiv.Perm.ext fun v => ?_
  refine (apply_eq_self_of_isTreeChild hp e ha (fun w hw => ?_) v).trans
    (Equiv.Perm.one_apply v).symm
  obtain ⟨i, rfl⟩ := (p.2.2 w).mp hw
  exact hl i

/-- The renamings act on the presentations with a property that renaming keeps. -/
@[instance_reducible]
private def transportAction {m ℓ : ℕ} (P : Digraph (Fin m) → Fin m → Prop)
    (hP : ∀ (e : Equiv.Perm (Fin m)) G r, P G r → P (mapGraph e G) (e r)) :
    MulAction (Equiv.Perm (Fin m)) {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1} where
  smul e x := ⟨transport e x.val, hP e _ _ x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-! ### Counting -/

/-- A free action of a group `Γ` on a finite type `X` has `|X| = |X / Γ| * |Γ|`, by the
orbit–stabilizer theorem. -/
private theorem card_eq_card_orbitRel_mul {Γ X : Type*} [Group Γ] [MulAction Γ X] [Finite X]
    (hfree : ∀ (g : Γ) (x : X), g • x = x → g = 1) :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient Γ X) * Nat.card Γ := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient Γ X)
  have horbit (x : X) : Nat.card (MulAction.orbit Γ x) = Nat.card Γ := by
    have hstab : MulAction.stabilizer Γ x = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun g hg => hfree g x hg
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Γ x)
    rwa [Nat.card_prod, hstab, Subgroup.card_bot, mul_one] at h
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits Γ X), Nat.card_sigma]
  simp only [horbit, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- For a property of rooted digraphs on `Fin m` that renaming keeps and that makes them
tree-child, each isomorphism class of presentations with the property has `m!` presentations. -/
private theorem card_quot_mul_factorial {m ℓ : ℕ} (P : Digraph (Fin m) → Fin m → Prop)
    (hP : ∀ (e : Equiv.Perm (Fin m)) G r, P G r → P (mapGraph e G) (e r))
    (hTC : ∀ G r, P G r → IsTreeChild G r) :
    Nat.card (Quot fun p q : {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1} =>
        LeafLabelledIso p.val q.val) * m.factorial =
      Nat.card {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1} := by
  let := transportAction (ℓ := ℓ) P hP
  have : Finite (LeafLabelled m ℓ) := Finite.of_injective Subtype.val Subtype.val_injective
  have hfree (e : Equiv.Perm (Fin m)) (x : {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1})
      (h : e • x = x) : e = 1 :=
    eq_one_of_transport_eq (hTC _ _ x.2) (congrArg Subtype.val h)
  have hrel (p q : {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1}) :
      LeafLabelledIso p.val q.val ↔ MulAction.orbitRel (Equiv.Perm (Fin m)) _ p q := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff,
      leafLabelledIso_iff]
    exact exists_congr fun e => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [Nat.card_congr (Quot.congrRight hrel), card_eq_card_orbitRel_mul hfree, Nat.card_perm,
    Nat.card_fin]
  rfl

/-- A digraph with `ℓ` leaves has `ℓ!` leaf labellings. -/
private theorem card_labellings {m ℓ : ℕ} {G : Digraph (Fin m)} (h : leafCount G = ℓ) :
    Nat.card {f : Fin ℓ → Fin m //
      Function.Injective f ∧ ∀ v, outDegree G v = 0 ↔ ∃ i, f i = v} = ℓ.factorial := by
  let E : {f : Fin ℓ → Fin m // Function.Injective f ∧ ∀ v, outDegree G v = 0 ↔ ∃ i, f i = v} ≃
      (Fin ℓ ≃ {v : Fin m // outDegree G v = 0}) :=
    { toFun := fun f => Equiv.ofBijective (fun i => ⟨f.1 i, (f.2.2 _).mpr ⟨i, rfl⟩⟩)
        ⟨fun i j hij => f.2.1 (congrArg Subtype.val hij), fun v => by
          obtain ⟨i, hi⟩ := (f.2.2 v.1).mp v.2
          exact ⟨i, Subtype.ext hi⟩⟩
      invFun := fun g => ⟨fun i => (g i).1, fun i j hij => g.injective (Subtype.ext hij),
        fun v => ⟨fun hv => ⟨g.symm ⟨v, hv⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (g i).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  obtain ⟨e₀⟩ : Nonempty (Fin ℓ ≃ {v : Fin m // outDegree G v = 0}) :=
    Finite.card_eq.mp ((Nat.card_fin ℓ).trans h.symm)
  rw [Nat.card_congr (E.trans ((Equiv.refl _).equivCongr e₀.symm)), Nat.card_perm, Nat.card_fin]

/-- For a property of rooted digraphs on `Fin m` that gives them `ℓ` leaves, the presentations
with the property are the rooted digraphs with the property, each with its `ℓ!` labellings. -/
private theorem card_leafLabelled {m ℓ : ℕ} (P : Digraph (Fin m) → Fin m → Prop)
    (hP : ∀ G r, P G r → leafCount G = ℓ) :
    Nat.card {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1} =
      ℓ.factorial * Nat.card {p : Digraph (Fin m) × Fin m // P p.1 p.2} := by
  let E : {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1} ≃
      Σ s : {p : Digraph (Fin m) × Fin m // P p.1 p.2}, {f : Fin ℓ → Fin m //
        Function.Injective f ∧ ∀ v, outDegree s.val.1 v = 0 ↔ ∃ i, f i = v} :=
    { toFun := fun x => ⟨⟨(x.val.val.1, x.val.val.2.1), x.2⟩, ⟨x.val.val.2.2, x.val.2⟩⟩
      invFun := fun y => ⟨⟨(y.1.val.1, y.1.val.2, y.2.val), y.2.2⟩, y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Fintype.ofFinite {p : Digraph (Fin m) × Fin m // P p.1 p.2}
  rw [Nat.card_congr E, Nat.card_sigma,
    Finset.sum_congr rfl fun s _ => card_labellings (hP _ _ s.2), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- The relation for a property of rooted digraphs on `Fin m` that renaming keeps, that makes
them tree-child and that gives them `ℓ` leaves. -/
private theorem card_quot_eq {m ℓ : ℕ} (P : Digraph (Fin m) → Fin m → Prop)
    (hP : ∀ (e : Equiv.Perm (Fin m)) G r, P G r → P (mapGraph e G) (e r))
    (hTC : ∀ G r, P G r → IsTreeChild G r) (hleaf : ∀ G r, P G r → leafCount G = ℓ) :
    (Nat.card (Quot fun p q : {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1} =>
        LeafLabelledIso p.val q.val) : ℚ) =
      (ℓ.factorial : ℚ) / (m.factorial : ℚ) *
        (Nat.card {p : Digraph (Fin m) × Fin m // P p.1 p.2} : ℚ) := by
  have h := card_quot_mul_factorial (ℓ := ℓ) P hP hTC
  rw [card_leafLabelled P hleaf] at h
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  exact_mod_cast h

/-- **Leaf-labelled counts from vertex-labelled ones** (Fuchs, Gittenberger and Mansouri, the
displays after Eqs. (4) and (6)). A network with $\ell$ leaves and $k$ reticulation vertices has
$2\ell + 2k - 1$ vertices, and

$$\tilde T_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,T_{k,\,2\ell + 2k - 1}, \qquad
\tilde N_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,N_{k,\,2\ell + 2k - 1}.$$

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, the displays following Eq. (4) and Eq. (6). -/
theorem leafLabelledCount_eq (k ℓ : ℕ) :
    (leafLabelledTreeChildCount k ℓ : ℚ) =
      (ℓ.factorial : ℚ) / ((2 * ℓ + 2 * k - 1).factorial : ℚ) *
        (vertexLabelledTreeChildCount k (2 * ℓ + 2 * k - 1) : ℚ) ∧
    (leafLabelledNormalCount k ℓ : ℚ) =
      (ℓ.factorial : ℚ) / ((2 * ℓ + 2 * k - 1).factorial : ℚ) *
        (vertexLabelledNormalCount k (2 * ℓ + 2 * k - 1) : ℚ) :=
  ⟨card_quot_eq (fun G r => IsTreeChild G r ∧ reticulationCount G = k)
      (fun e G _ h => ⟨isTreeChild_iso e (adj_mapGraph e G) h.1,
        (reticulationCount_iso e (adj_mapGraph e G)).trans h.2⟩)
      (fun _ _ h => h.1) (fun _ _ h => leafCount_eq_of_isNetwork h.1.1 h.2),
    card_quot_eq (fun G r => IsNormal G r ∧ reticulationCount G = k)
      (fun e G _ h => ⟨isNormal_iso e (adj_mapGraph e G) h.1,
        (reticulationCount_iso e (adj_mapGraph e G)).trans h.2⟩)
      (fun _ _ h => h.1.1) (fun _ _ h => leafCount_eq_of_isNetwork h.1.1.1 h.2)⟩

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
