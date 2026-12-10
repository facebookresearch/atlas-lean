/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Minor
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Logic.Equiv.Fintype

/-!
# Reduction of a minimal counterexample to a 3-connected graph

If every graph with fewer vertices that is a minor of a finite simple graph `G` is
`n`-colorable, and `G` is not 3-connected, then `G` is `n`-colorable. The proof splits `G` along
a separation `S` of order at most two, chosen of minimum order: each side, with the two vertices
of `S` made adjacent, is a minor of `G` with fewer vertices (the edge of `S` is realised through
a component on the other side), and the two colorings are glued after permuting the colors of
one of them so that they agree on `S`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph

variable {V : Type*}

/-- **Side of a separation.** For sets $X, S$ of vertices of a simple graph $G$, the side graph on
$X$ joins distinct $p, q \in X$ when they are adjacent in $G$ or both lie in $S$. -/
def sideGraph (G : SimpleGraph V) (X S : Set V) : SimpleGraph X where
  Adj p q := G.Adj p q ∨ (p ≠ q ∧ (p : V) ∈ S ∧ (q : V) ∈ S)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => G.irrefl h) fun h => h.1 rfl⟩

/-- **Gluing colorings along a clique separator.** Let $X_1, X_2$ cover the vertices of $G$,
contain $S$ and meet only inside $S$, and let every edge of $G$ lie inside $X_1$ or inside $X_2$.
If both side graphs (with $S$ made a clique) are $n$-colorable, so is $G$. -/
theorem colorable_of_sideGraph {n : ℕ} (G : SimpleGraph V) (S X₁ X₂ : Set V)
    (hS₁ : S ⊆ X₁) (hS₂ : S ⊆ X₂) (hcov : ∀ v, v ∉ X₁ → v ∈ X₂)
    (hinter : ∀ v, v ∈ X₁ → v ∈ X₂ → v ∈ S)
    (hedge : ∀ u v, G.Adj u v → (u ∈ X₁ ∧ v ∈ X₁) ∨ (u ∈ X₂ ∧ v ∈ X₂))
    (h₁ : (sideGraph G X₁ S).Colorable n) (h₂ : (sideGraph G X₂ S).Colorable n) :
    G.Colorable n := by
  classical
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  let f : S → Fin n := fun s => c₁ ⟨s, hS₁ s.2⟩
  let g : S → Fin n := fun s => c₂ ⟨s, hS₂ s.2⟩
  have hf : Function.Injective f := by
    intro s s' h
    by_contra hne
    exact c₁.valid (Or.inr ⟨fun h' => hne (Subtype.ext (Subtype.mk.inj h')), s.2, s'.2⟩) h
  have hg : Function.Injective g := by
    intro s s' h
    by_contra hne
    exact c₂.valid (Or.inr ⟨fun h' => hne (Subtype.ext (Subtype.mk.inj h')), s.2, s'.2⟩) h
  let e : {y // y ∈ Set.range g} ≃ {y // y ∈ Set.range f} :=
    (Equiv.ofInjective g hg).symm.trans (Equiv.ofInjective f hf)
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have hσ : ∀ s : S, σ (g s) = f s := by
    intro s
    change e.extendSubtype (g s) = f s
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨s, rfl⟩]
    simp only [e, Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply]
    rfl
  let col : V → Fin n := fun v =>
    if h : v ∈ X₁ then c₁ ⟨v, h⟩ else σ (c₂ ⟨v, hcov v h⟩)
  have hcol₂ : ∀ v (h : v ∈ X₂), col v = σ (c₂ ⟨v, h⟩) := by
    intro v h
    by_cases h₁ : v ∈ X₁
    · have hs : v ∈ S := hinter v h₁ h
      simp only [col, dite_eq_left h₁]
      exact (hσ ⟨v, hs⟩).symm
    · simp only [col, dite_eq_right h₁]
  refine ⟨Coloring.mk col fun {u v} huv => ?_⟩
  rcases hedge u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp only [col, dite_eq_left hu, dite_eq_left hv]
    exact c₁.valid (Or.inl huv)
  · rw [hcol₂ u hu, hcol₂ v hv]
    exact fun h => c₂.valid (Or.inl huv) (σ.injective h)

/-- Along a walk from a vertex outside `S` to a vertex of `S`, some vertex of the walk lies in
`S` and is adjacent to a vertex reachable from the start in `G - S`. -/
theorem exists_adj_mem_of_walk (G : SimpleGraph V) (S : Set V) :
    ∀ {b x : V} (p : G.Walk b x) (hb : b ∉ S), x ∈ S →
      ∃ u, ∃ hu : u ∉ S, ∃ z ∈ p.support, z ∈ S ∧ G.Adj u z ∧
        (G.induce Sᶜ).Reachable ⟨b, hb⟩ ⟨u, hu⟩
  | _, _, .nil, hb, hx => absurd hx hb
  | b, _, .cons (v := c) h q, hb, hx => by
      by_cases hc : c ∈ S
      · exact ⟨b, hb, c, by simp, hc, h, Reachable.refl _⟩
      · obtain ⟨u, hu, z, hz, hzS, huz, hr⟩ := exists_adj_mem_of_walk G S q hc hx
        refine ⟨u, hu, z, by simp [hz], hzS, huz, ?_⟩
        have hadj : (G.induce Sᶜ).Adj ⟨b, hb⟩ ⟨c, hc⟩ := h
        exact hadj.reachable.trans hr

/-- The set of vertices reachable from `b` in `G - S`, as a set of vertices of `G`. -/
def reachSet (G : SimpleGraph V) (S : Set V) (b : (Sᶜ : Set V)) : Set V :=
  {v | ∃ hv : v ∉ S, (G.induce Sᶜ).Reachable b ⟨v, hv⟩}

/-- Every vertex of a walk of `G - S` lies in the reachability class of its start. -/
theorem mem_reachSet_of_mem_support (G : SimpleGraph V) (S : Set V) {b x y : (Sᶜ : Set V)}
    (hbx : (G.induce Sᶜ).Reachable b x) (q : (G.induce Sᶜ).Walk x y) {z : (Sᶜ : Set V)}
    (hz : z ∈ q.support) : (z : V) ∈ reachSet G S b := by
  classical
  obtain ⟨q₁, _, _⟩ := Walk.mem_support_iff_exists_append.mp hz
  exact ⟨z.2, hbx.trans ⟨q₁⟩⟩

/-- Reachability classes of `G - S` are connected inside themselves in `G`. -/
theorem reachSet_connected (G : SimpleGraph V) (S : Set V) (b : (Sᶜ : Set V)) :
    ∀ u ∈ reachSet G S b, ∀ v ∈ reachSet G S b,
      ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ reachSet G S b := by
  classical
  rintro u ⟨hu, hbu⟩ v ⟨hv, hbv⟩
  obtain ⟨q⟩ := hbu.symm.trans hbv
  refine ⟨q.map (Embedding.induce Sᶜ).toHom, fun x hx => ?_⟩
  have hx' : x ∈ (q.map (Embedding.induce Sᶜ).toHom).support := hx
  rw [Walk.support_map, List.mem_map] at hx'
  obtain ⟨z, hz, rfl⟩ := hx'
  exact mem_reachSet_of_mem_support G S hbu q hz

/-- Adjoining to a set that is connected inside itself a vertex adjacent to one of its members
gives a set that is connected inside itself. -/
theorem connected_insert (G : SimpleGraph V) {Y : Set V} {s : V}
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ Y)
    (hs : ∃ u ∈ Y, G.Adj s u) :
    ∀ u ∈ insert s Y, ∀ v ∈ insert s Y, ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ insert s Y := by
  obtain ⟨w, hw, hsw⟩ := hs
  have toS : ∀ v ∈ Y, ∃ p : G.Walk s v, ∀ x ∈ p.support, x ∈ insert s Y := by
    intro v hv
    obtain ⟨p, hp⟩ := hY w hw v hv
    refine ⟨.cons hsw p, fun x hx => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hp x hx)
  rintro u (rfl | hu) v (rfl | hv)
  · exact ⟨.nil, by simp⟩
  · exact toS v hv
  · obtain ⟨p, hp⟩ := toS u hu
    exact ⟨p.reverse, fun x hx => hp x (by simpa using hx)⟩
  · obtain ⟨p, hp⟩ := hY u hu v hv
    exact ⟨p, fun x hx => Set.mem_insert_of_mem _ (hp x hx)⟩

/-- **The side of a 2-separation is a minor.** Let $s \ne t$ lie in $X$ and let $Y$ be a set of
vertices disjoint from $X$ that is connected inside itself and contains a neighbour of $s$ and a
neighbour of $t$. Then the side graph on $X$ with $\{s, t\}$ made adjacent is a minor of $G$. -/
theorem isMinor_sideGraph_pair (G : SimpleGraph V) (X Y : Set V) {s t : V}
    (hYX : Disjoint Y X)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ Y)
    (hYs : ∃ u ∈ Y, G.Adj s u) (hYt : ∃ u ∈ Y, G.Adj u t) :
    IsMinor (sideGraph G X {s, t}) G := by
  classical
  obtain ⟨ut, hut, hutt⟩ := hYt
  let B : X → Set V := fun p => if (p : V) = s then insert s Y else {(p : V)}
  have hself : ∀ p : X, (p : V) ∈ B p := by
    intro p
    by_cases h : (p : V) = s
    · simp only [B, ite_eq_left h, h, Set.mem_insert_iff, true_or]
    · simp only [B, ite_eq_right h, Set.mem_singleton_iff]
  refine ⟨{ branch := B
            nonempty := fun p => ⟨p, hself p⟩
            disjoint := ?_
            connected := ?_
            adj := ?_ }⟩
  · intro p q hpq
    change Disjoint (B p) (B q)
    have hne : (p : V) ≠ q := fun h => hpq (Subtype.ext h)
    have key : ∀ p q : X, (p : V) ≠ q → (p : V) = s → Disjoint (B p) (B q) := by
      intro p q hne hp
      have hq : (q : V) ≠ s := fun h => hne (hp.trans h.symm)
      simp only [B, ite_eq_left hp, ite_eq_right hq, Set.disjoint_singleton_right,
        Set.mem_insert_iff, not_or]
      exact ⟨hq, fun h => Set.disjoint_left.mp hYX h q.2⟩
    by_cases hp : (p : V) = s
    · exact key p q hne hp
    by_cases hq : (q : V) = s
    · exact (key q p hne.symm hq).symm
    simp only [B, ite_eq_right hp, ite_eq_right hq, Set.disjoint_singleton]
    exact hne
  · intro p
    by_cases hp : (p : V) = s
    · simp only [B, ite_eq_left hp]
      exact connected_insert G hY hYs
    · simp only [B, ite_eq_right hp]
      rintro u rfl v rfl
      exact ⟨.nil, by simp⟩
  · rintro p q (h | ⟨hne, hp, hq⟩)
    · exact ⟨p, hself p, q, hself q, h⟩
    · have hne' : (p : V) ≠ q := fun h => hne (Subtype.ext h)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact absurd (hp.trans hq.symm) hne'
      · refine ⟨ut, ?_, q, hself q, hq ▸ hutt⟩
        simp only [B, ite_eq_left hp]
        exact Set.mem_insert_of_mem _ hut
      · refine ⟨p, hself p, ut, ?_, hp ▸ hutt.symm⟩
        simp only [B, ite_eq_left hq]
        exact Set.mem_insert_of_mem _ hut
      · exact absurd (hp.trans hq.symm) hne'

/-- **Minimal counterexamples are 3-connected.** Let $G$ be a simple graph on a finite vertex set
$V$ such that every graph with fewer vertices that is a minor of $G$ is $4$-colorable. If $G$ is
not 3-vertex-connected, then $G$ is $4$-colorable. -/
theorem colorable_of_not_isVertexConnected_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsMinor H G → H.Colorable 4)
    (hG : ¬ G.IsVertexConnected 3) : G.Colorable 4 := by
  classical
  by_cases hcard : Fintype.card V ≤ 4
  · exact G.colorable_of_fintype.mono hcard
  push Not at hcard
  have hex : ∃ k, ∃ S : Finset V, S.card = k ∧ ¬ (G.induce (S : Set V)ᶜ).Connected := by
    by_contra hno
    push Not at hno
    exact hG ⟨by omega, fun S _ => hno _ S rfl⟩
  have hk : Nat.find hex < 3 := by
    by_contra hk
    push Not at hk
    apply hG
    refine ⟨by omega, fun S hS => ?_⟩
    by_contra hcon
    exact absurd (Nat.find_min' hex ⟨S, rfl, hcon⟩) (by omega)
  obtain ⟨S, hSk, hS⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset V, T.card < S.card → (G.induce (T : Set V)ᶜ).Connected := by
    intro T hT
    by_contra hcon
    exact Nat.find_min hex (hSk ▸ hT) ⟨T, rfl, hcon⟩
  have hS2 : S.card ≤ 2 := by omega
  -- two vertices of `G - S` that are not joined in `G - S`
  have hne : Nonempty ((S : Set V)ᶜ : Set V) := by
    by_contra hno
    have hall : ∀ v, v ∈ S := fun v => by
      by_contra hv
      exact hno ⟨⟨v, hv⟩⟩
    have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset V)) => hall v)
    rw [Finset.card_univ] at this
    omega
  have hpre : ¬ (G.induce (S : Set V)ᶜ).Preconnected := fun hp =>
    hS (connected_iff _ |>.mpr ⟨hp, hne⟩)
  simp only [Preconnected, not_forall] at hpre
  obtain ⟨a, b, hab⟩ := hpre
  let C : Set V := reachSet G (S : Set V) a
  have hCS : ∀ v ∈ C, v ∉ (S : Set V) := fun v hv => hv.1
  have haC : (a : V) ∈ C := ⟨a.2, Reachable.refl _⟩
  have hbC : (b : V) ∉ C := fun ⟨_, h⟩ => hab h
  have hclos : ∀ u v, u ∈ C → v ∉ (S : Set V) → G.Adj u v → v ∈ C := by
    rintro u v ⟨hu, hau⟩ hv huv
    have hadj : (G.induce (S : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact ⟨hv, hau.trans hadj.reachable⟩
  let X₁ : Set V := C ∪ (S : Set V)
  let X₂ : Set V := Cᶜ
  have hedge : ∀ u v, G.Adj u v → (u ∈ X₁ ∧ v ∈ X₁) ∨ (u ∈ X₂ ∧ v ∈ X₂) := by
    intro u v huv
    by_cases hu : u ∈ C
    · left
      refine ⟨Or.inl hu, ?_⟩
      by_cases hv : v ∈ (S : Set V)
      · exact Or.inr hv
      · exact Or.inl (hclos u v hu hv huv)
    by_cases huS : u ∈ (S : Set V)
    · by_cases hv : v ∈ C
      · exact Or.inl ⟨Or.inr huS, Or.inl hv⟩
      · exact Or.inr ⟨hu, hv⟩
    · right
      refine ⟨hu, fun hv => hu ?_⟩
      exact hclos v u hv huS huv.symm
  have hcard₁ : Fintype.card X₁ < Fintype.card V := by
    refine Fintype.card_subtype_lt (x := (b : V)) ?_
    rintro (h | h)
    · exact hbC h
    · exact b.2 h
  have hcard₂ : Fintype.card X₂ < Fintype.card V :=
    Fintype.card_subtype_lt (x := (a : V)) fun h => h haC
  have hminor :
      IsMinor (sideGraph G X₁ (S : Set V)) G ∧ IsMinor (sideGraph G X₂ (S : Set V)) G := by
    by_cases h1 : S.card ≤ 1
    · have hsub : ∀ X : Set V, IsMinor (sideGraph G X (S : Set V)) G := by
        intro X
        refine IsMinor.of_injective ⟨Subtype.val, fun {p q} h => ?_⟩ Subtype.val_injective
        rcases h with h | ⟨hne, hp, hq⟩
        · exact h
        · exact absurd (Subtype.ext (Finset.card_le_one.mp h1 _ hp _ hq)) hne
      exact ⟨hsub X₁, hsub X₂⟩
    have h2 : S.card = 2 := by omega
    obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp h2
    have hconn : ∀ y : V, (G.induce ((({y} : Finset V)) : Set V)ᶜ).Connected := fun y =>
      hmin {y} (by rw [Finset.card_singleton, h2]; omega)
    have key : ∀ (b₀ : ((({s, t} : Finset V) : Set V)ᶜ : Set V)) (x y : V), x ≠ y →
        x ∈ ({s, t} : Finset V) → y ∈ ({s, t} : Finset V) →
        ∃ u ∈ reachSet G (({s, t} : Finset V) : Set V) b₀, G.Adj u x := by
      intro b₀ x y hxy hx hy
      have hb₀ : (b₀ : V) ∉ ((({y} : Finset V)) : Set V) := by
        intro h
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at h
        exact b₀.2 (by rw [h]; exact_mod_cast hy)
      have hx' : x ∉ ((({y} : Finset V)) : Set V) := by
        rw [Finset.coe_singleton, Set.mem_singleton_iff]
        exact hxy
      obtain ⟨q⟩ := (hconn y).preconnected ⟨b₀, hb₀⟩ ⟨x, hx'⟩
      let p : G.Walk b₀ x := q.map (Embedding.induce _).toHom
      have hzy : ∀ z ∈ p.support, z ≠ y := by
        intro z hz
        have hz' : z ∈ (q.map (Embedding.induce _).toHom).support := hz
        rw [Walk.support_map, List.mem_map] at hz'
        obtain ⟨w, _, rfl⟩ := hz'
        have hw := w.2
        simpa using hw
      obtain ⟨u, hu, z, hz, hzS, huz, hr⟩ :=
        exists_adj_mem_of_walk G (({s, t} : Finset V) : Set V) p b₀.2 (by exact_mod_cast hx)
      have hzx : z = x := by
        have hzy' := hzy z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hzS with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp_all
      subst hzx
      exact ⟨u, ⟨hu, hr⟩, huz⟩
    have hs_mem : s ∈ ({s, t} : Finset V) := by simp
    have ht_mem : t ∈ ({s, t} : Finset V) := by simp
    have hpair : (({s, t} : Finset V) : Set V) = {s, t} := by simp
    have side : ∀ (X : Set V) (b₀ : ((({s, t} : Finset V) : Set V)ᶜ : Set V)),
        Disjoint (reachSet G (({s, t} : Finset V) : Set V) b₀) X →
        IsMinor (sideGraph G X (({s, t} : Finset V) : Set V)) G := by
      intro X b₀ hdis
      rw [hpair]
      obtain ⟨us, hus, husx⟩ := key b₀ s t hst hs_mem ht_mem
      exact isMinor_sideGraph_pair G X _ hdis (reachSet_connected G _ b₀) ⟨us, hus, husx.symm⟩
        (key b₀ t s hst.symm ht_mem hs_mem)
    refine ⟨side X₁ b ?_, side X₂ a disjoint_compl_right⟩
    rw [Set.disjoint_left]
    rintro v ⟨hv, hbv⟩ (⟨_, hav⟩ | hvS)
    · exact hab (hav.trans hbv.symm)
    · exact hv hvS
  obtain ⟨hm₁, hm₂⟩ := hminor
  exact colorable_of_sideGraph G (S : Set V) X₁ X₂ (fun v hv => Or.inr hv)
    (fun v hv hvC => hCS v hvC hv) (fun v hv => fun hvC => hv (Or.inl hvC))
    (fun v hv₁ hv₂ => hv₁.resolve_left hv₂) hedge
    (ih X₁ _ hcard₁ hm₁) (ih X₂ _ hcard₂ hm₂)

end MetaMathlibExt.FourColor
