/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Minor
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Contracting an edge

For vertices `x ≠ y` of a simple graph `G`, the contraction `G / xy` lives on the vertices other
than `y`; the vertex `x` stands for the merged vertex, adjacent to every neighbour of `x` or `y`.
When `x` and `y` are adjacent, `G / xy` is a minor of `G`. If `G` is 3-connected with at least
five vertices and `G - {x, y, w}` is connected for every `w`, then `G / xy` is 3-connected.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- **Contraction of an edge.** For vertices $x, y$ of $G$, the graph on the vertices other than
$y$ in which distinct $p, q$ are adjacent when $p q$ is an edge of $G$, or $p = x$ and $y q$ is an
edge of $G$, or $q = x$ and $p y$ is an edge of $G$. -/
def contractEdge (G : SimpleGraph V) (x y : V) : SimpleGraph {v // v ≠ y} where
  Adj p q := p ≠ q ∧ (G.Adj p q ∨ ((p : V) = x ∧ G.Adj y q) ∨ ((q : V) = x ∧ G.Adj p y))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Away from the merged vertex, adjacency in the contraction is adjacency in `G`. -/
theorem contractEdge_adj_of_ne {x y : V} {p q : {v // v ≠ y}} (hp : (p : V) ≠ x)
    (hq : (q : V) ≠ x) : (contractEdge G x y).Adj p q ↔ G.Adj p q := by
  constructor
  · rintro ⟨_, h | ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact h
    · exact absurd h hp
    · exact absurd h hq
  · intro h
    exact ⟨fun e => G.ne_of_adj h (congrArg Subtype.val e), Or.inl h⟩

/-- The neighbours of the merged vertex are the neighbours of `x` or `y`. -/
theorem contractEdge_adj_merged {x y : V} (hxy : x ≠ y) {q : {v // v ≠ y}} :
    (contractEdge G x y).Adj ⟨x, hxy⟩ q ↔ (q : V) ≠ x ∧ (G.Adj x q ∨ G.Adj y q) := by
  constructor
  · rintro ⟨hne, h | ⟨_, h⟩ | ⟨h, h'⟩⟩
    · exact ⟨fun e => hne (Subtype.ext e.symm), Or.inl h⟩
    · exact ⟨fun e => hne (Subtype.ext e.symm), Or.inr h⟩
    · exact absurd (Subtype.ext h) (Ne.symm hne)
  · rintro ⟨hq, h | h⟩
    · exact ⟨fun e => hq (congrArg Subtype.val e).symm, Or.inl h⟩
    · exact ⟨fun e => hq (congrArg Subtype.val e).symm, Or.inr (Or.inl ⟨rfl, h⟩)⟩

open Classical in
/-- The contraction map, sending `y` to the merged vertex `x` and fixing the other vertices. -/
noncomputable def contractMap {x y : V} (hxy : x ≠ y) (v : V) : {v // v ≠ y} :=
  if h : v = y then ⟨x, hxy⟩ else ⟨v, h⟩

/-- The contraction map fixes every vertex $v \ne y$: $\pi(v) = v$. -/
theorem contractMap_of_ne {x y : V} (hxy : x ≠ y) {v : V} (hv : v ≠ y) :
    contractMap hxy v = ⟨v, hv⟩ := by
  classical
  simp [contractMap, hv]

/-- The contraction map sends $y$ to the merged vertex: $\pi(y) = x$. -/
theorem contractMap_y {x y : V} (hxy : x ≠ y) : contractMap hxy y = ⟨x, hxy⟩ := by
  classical
  simp [contractMap]

/-- Only $x$ and $y$ map to the merged vertex: $\pi(u) = x \Rightarrow u = x \lor u = y$. -/
theorem contractMap_eq_merged {x y : V} (hxy : x ≠ y) {u : V}
    (h : contractMap hxy u = ⟨x, hxy⟩) : u = x ∨ u = y := by
  by_cases hu : u = y
  · exact Or.inr hu
  · rw [contractMap_of_ne hxy hu] at h
    exact Or.inl (congrArg Subtype.val h)

/-- The contraction map is injective away from $y$: for $u, v \ne y$, $\pi(u) = \pi(v) \Rightarrow u
= v$. -/
theorem eq_of_contractMap_eq {x y : V} (hxy : x ≠ y) {u v : V} (hu : u ≠ y) (hv : v ≠ y)
    (h : contractMap hxy u = contractMap hxy v) : u = v := by
  rw [contractMap_of_ne hxy hu, contractMap_of_ne hxy hv] at h
  exact congrArg Subtype.val h

/-- **Contracting an edge gives a minor.** If $x y$ is an edge of $G$, then $G / xy$ is a minor
of $G$. -/
theorem isMinor_contractEdge {x y : V} (hxy : G.Adj x y) : IsMinor (contractEdge G x y) G := by
  have hne : x ≠ y := G.ne_of_adj hxy
  have hfib : ∀ u v, contractMap hne u = contractMap hne v → u = v ∨ (u = x ∧ v = y) ∨
      (u = y ∧ v = x) := by
    intro u v h
    by_cases hu : u = y <;> by_cases hv : v = y
    · exact Or.inl (hu.trans hv.symm)
    · rw [hu, contractMap_y, contractMap_of_ne hne hv] at h
      exact Or.inr (Or.inr ⟨hu, (congrArg Subtype.val h).symm⟩)
    · rw [hv, contractMap_y, contractMap_of_ne hne hu] at h
      exact Or.inr (Or.inl ⟨congrArg Subtype.val h, hv⟩)
    · rw [contractMap_of_ne hne hu, contractMap_of_ne hne hv] at h
      exact Or.inl (congrArg Subtype.val h)
  refine IsMinor.of_surjective (contractMap hne)
    (fun p : {v // v ≠ y} => ⟨p.1, contractMap_of_ne hne p.2⟩) ?_ ?_
  · intro u v h
    rcases hfib u v h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.nil, by simp⟩
    · refine ⟨.cons hxy .nil, fun w hw => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact h.symm
    · refine ⟨.cons hxy.symm .nil, fun w hw => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact h.symm
  · rintro p q ⟨_, h | ⟨hp, h⟩ | ⟨hq, h⟩⟩
    · exact ⟨p, q, contractMap_of_ne hne p.2, contractMap_of_ne hne q.2, h⟩
    · refine ⟨y, q, ?_, contractMap_of_ne hne q.2, h⟩
      rw [contractMap_y]
      exact Subtype.ext hp.symm
    · refine ⟨p, y, contractMap_of_ne hne p.2, ?_, h⟩
      rw [contractMap_y]
      exact Subtype.ext hq.symm

/-- Connectivity passes along surjective maps that send edges to edges or to single vertices. -/
theorem connected_of_surjective {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (h : G₁.Connected) (f : α → β) (hf : Function.Surjective f)
    (hadj : ∀ a b, G₁.Adj a b → f a = f b ∨ G₂.Adj (f a) (f b)) : G₂.Connected := by
  have hreach : ∀ a b, G₁.Reachable a b → G₂.Reachable (f a) (f b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | cons hab _ ih =>
      rcases hadj _ _ hab with he | he
      · rw [he]
        exact ih
      · exact he.reachable.trans ih
  have : Nonempty α := h.nonempty
  refine (connected_iff _).mpr ⟨fun u v => ?_, ⟨f (Classical.arbitrary α)⟩⟩
  obtain ⟨a, rfl⟩ := hf u
  obtain ⟨b, rfl⟩ := hf v
  exact hreach a b (h.preconnected a b)

/-- Removing one vertex: $\#\{v \mid v \ne y\} = \#V - 1$. -/
theorem card_ne_eq [Fintype V] [DecidableEq V] (y : V) :
    Fintype.card {v // v ≠ y} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **Contracting a contractible edge keeps 3-connectivity.** Let $G$ be 3-connected with at
least five vertices, $x y$ an edge, and $G - \{x, y, w\}$ connected for every vertex $w$. Then
$G / xy$ is 3-connected. -/
theorem isVertexConnected_contractEdge [Fintype V] [DecidableEq V] (hG : G.IsVertexConnected 3)
    (hcard : 5 ≤ Fintype.card V) {x y : V} (hxy : G.Adj x y)
    (hw : ∀ w, (G.induce ((({x, y, w} : Finset V)) : Set V)ᶜ).Connected) :
    (contractEdge G x y).IsVertexConnected 3 := by
  have hne : x ≠ y := G.ne_of_adj hxy
  set z : {v // v ≠ y} := ⟨x, hne⟩ with hz
  refine ⟨by rw [card_ne_eq]; omega, fun S hS => ?_⟩
  by_cases hzS : z ∈ S
  · -- the merged vertex is removed: compare with `G - {x, y, w}`
    obtain ⟨w, ⟨q₁, hq₁S, hq₁w⟩, hw'⟩ : ∃ w : V, (∃ q₁ ∈ S, (q₁ : V) = w) ∧
        ∀ q : {v // v ≠ y}, q ∈ S → (q : V) = x ∨ (q : V) = w := by
      have h1 : (S.erase z).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hzS]
        omega
      by_cases hnon : (S.erase z).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hnon
        refine ⟨q₀, ⟨q₀, Finset.mem_of_mem_erase hq₀, rfl⟩, fun q hq => ?_⟩
        by_cases hqz : q = z
        · exact Or.inl (congrArg Subtype.val hqz)
        · exact Or.inr (congrArg Subtype.val
            (Finset.card_le_one.mp h1 _ (Finset.mem_erase.mpr ⟨hqz, hq⟩) _ hq₀))
      · refine ⟨x, ⟨z, hzS, rfl⟩, fun q hq => Or.inl ?_⟩
        by_contra hqx
        exact hnon ⟨q, Finset.mem_erase.mpr ⟨fun h => hqx (congrArg Subtype.val h), hq⟩⟩
    let T : Finset V := {x, y, w}
    let f : ((T : Set V)ᶜ : Set V) → ((S : Set {v // v ≠ y})ᶜ : Set {v // v ≠ y}) := fun v =>
      ⟨⟨v, fun h => v.2 (by simp [T, h])⟩, fun h => by
        have hmem : ∀ u : V, (u = x ∨ u = y ∨ u = w) → u ∈ (T : Set V) := by
          intro u hu
          simpa [T] using hu
        rcases hw' _ h with h' | h'
        · exact v.2 (hmem _ (Or.inl h'))
        · exact v.2 (hmem _ (Or.inr (Or.inr h')))⟩
    refine connected_of_surjective (hw w) f (fun q => ?_) (fun a b hab => Or.inr ?_)
    · refine ⟨⟨q.1.1, fun h => ?_⟩, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h
      rcases h with h | h | h
      · exact q.2 (by rw [show q.1 = z from Subtype.ext h]; exact hzS)
      · exact q.1.2 h
      · exact q.2 (by rw [show q.1 = q₁ from Subtype.ext (h.trans hq₁w.symm)]; exact hq₁S)
    · have ha : (a : V) ≠ x := fun h => a.2 (by simp [h])
      have hb : (b : V) ≠ x := fun h => b.2 (by simp [h])
      exact (contractEdge_adj_of_ne ha hb).mpr hab
  · -- the merged vertex survives: compare with `G - S`
    let T : Finset V := S.image Subtype.val
    have hT : T.card < 3 := lt_of_le_of_lt Finset.card_image_le hS
    have hmemT : ∀ {v : V} (hv : v ≠ y), (⟨v, hv⟩ : {v // v ≠ y}) ∈ S → v ∈ (T : Set V) :=
      fun hv h => by simp only [T, Finset.coe_image]; exact ⟨_, h, rfl⟩
    let f : ((T : Set V)ᶜ : Set V) → ((S : Set {v // v ≠ y})ᶜ : Set {v // v ≠ y}) := fun v =>
      ⟨contractMap hne v, fun h => by
        by_cases hvy : (v : V) = y
        · rw [hvy, contractMap_y] at h
          exact hzS h
        · rw [contractMap_of_ne hne hvy] at h
          exact v.2 (hmemT hvy h)⟩
    refine connected_of_surjective (hG.connected_induce_compl T hT) f (fun q => ?_)
      (fun a b hab => ?_)
    · have hq : (q.1 : V) ∉ (T : Set V) := by
        simp only [T, Finset.coe_image, Set.mem_image, not_exists, not_and]
        intro r hr hrq
        exact q.2 (by rw [show q.1 = r from Subtype.ext hrq.symm]; exact hr)
      refine ⟨⟨q.1.1, hq⟩, Subtype.ext ?_⟩
      exact contractMap_of_ne hne q.1.2
    · have hab' : G.Adj a b := hab
      change (f a = f b) ∨ (contractEdge G x y).Adj (f a).1 (f b).1
      by_cases hay : (a : V) = y
      · by_cases hbx : (b : V) = x
        · left
          apply Subtype.ext
          change contractMap hne a = contractMap hne b
          rw [hay, contractMap_y, contractMap_of_ne hne (hbx ▸ hne)]
          exact Subtype.ext hbx.symm
        · right
          change (contractEdge G x y).Adj (contractMap hne a) (contractMap hne b)
          have hby : (b : V) ≠ y := fun h => G.ne_of_adj hab' (hay.trans h.symm)
          rw [hay, contractMap_y, contractMap_of_ne hne hby]
          refine (contractEdge_adj_merged hne).mpr ⟨hbx, Or.inr ?_⟩
          change G.Adj y (b : V)
          rw [← hay]
          exact hab'
      by_cases hby : (b : V) = y
      · by_cases hax : (a : V) = x
        · left
          apply Subtype.ext
          change contractMap hne a = contractMap hne b
          rw [hby, contractMap_y, contractMap_of_ne hne (hax ▸ hne)]
          exact Subtype.ext hax
        · right
          change (contractEdge G x y).Adj (contractMap hne a) (contractMap hne b)
          rw [hby, contractMap_y, contractMap_of_ne hne hay]
          refine ((contractEdge_adj_merged hne).mpr ⟨hax, Or.inr ?_⟩).symm
          change G.Adj y (a : V)
          rw [← hby]
          exact hab'.symm
      · right
        change (contractEdge G x y).Adj (contractMap hne a) (contractMap hne b)
        rw [contractMap_of_ne hne hay, contractMap_of_ne hne hby]
        exact ⟨fun h => G.ne_of_adj hab' (Subtype.mk.inj h), Or.inl hab'⟩

end MetaMathlibExt.FourColor
