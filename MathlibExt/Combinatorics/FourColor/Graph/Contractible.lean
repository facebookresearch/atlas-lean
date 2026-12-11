/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Reduction
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Set.Card

/-!
# Contractible edges of 3-connected graphs

Every 3-connected finite simple graph with at least five vertices has an edge `xy` such that
deleting `x`, `y` and any third vertex leaves the graph connected (C. Thomassen, *Planarity and
duality of finite and infinite graphs*, J. Combin. Theory Ser. B 29 (1980) 244-271; see also
R. Diestel, *Graph Theory*, Lemma 3.2.1). Contracting such an edge keeps the graph 3-connected.

The proof takes an edge `xy`, a vertex `w` with `G - {x, y, w}` disconnected, and a component `C`
of `G - {x, y, w}` of least size; a neighbour `v` of `w` in `C` and a 3-separator `{w, v, u}`
then yield a strictly smaller component inside `C`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph

variable {V : Type*}

/-- A walk of `G` avoiding `S` gives reachability in `G - S`. -/
theorem reachable_induce_of_walk (G : SimpleGraph V) (S : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∉ S) (hb : b ∉ S), (∀ x ∈ p.support, x ∉ S) →
      (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => Reachable.refl _
  | _, _, .cons (v := c) h q, ha, hb, hS => by
      have hc : c ∉ S := hS c (by simp)
      have hadj : (G.induce Sᶜ).Adj ⟨_, ha⟩ ⟨c, hc⟩ := h
      exact hadj.reachable.trans
        (reachable_induce_of_walk G S q hc hb fun x hx => hS x (by simp [hx]))

/-- Reachability classes of `G - S` are closed under adjacency outside `S`. -/
theorem mem_reachSet_of_adj (G : SimpleGraph V) {S : Set V} {c : (Sᶜ : Set V)} {u z : V}
    (hu : u ∈ reachSet G S c) (hz : z ∉ S) (h : G.Adj u z) : z ∈ reachSet G S c := by
  obtain ⟨hu', hcu⟩ := hu
  have hadj : (G.induce Sᶜ).Adj ⟨u, hu'⟩ ⟨z, hz⟩ := h
  exact ⟨hz, hcu.trans hadj.reachable⟩

/-- A vertex of `G - S` lies in its own reachability class. -/
theorem self_mem_reachSet (G : SimpleGraph V) {S : Set V} (c : (Sᶜ : Set V)) :
    (c : V) ∈ reachSet G S c :=
  ⟨c.2, Reachable.refl _⟩

/-- Reachability classes of `G - S` avoid `S`. -/
theorem notMem_of_mem_reachSet (G : SimpleGraph V) {S : Set V} {c : (Sᶜ : Set V)} {u : V}
    (hu : u ∈ reachSet G S c) : u ∉ S :=
  hu.1

/-- In a 3-connected graph, every vertex of a separator of at most three vertices has a neighbour
in every component of the rest. -/
theorem exists_adj_mem_reachSet [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 3) (T : Finset V) (hT : T.card ≤ 3)
    (c d : (((T : Set V))ᶜ : Set V)) (hcd : ¬ (G.induce (T : Set V)ᶜ).Reachable c d)
    {t : V} (ht : t ∈ T) : ∃ u ∈ reachSet G (T : Set V) c, G.Adj t u := by
  classical
  by_contra hno
  push Not at hno
  have hT₀ : (T.erase t).card < 3 := by
    rw [Finset.card_erase_of_mem ht]
    have : 0 < T.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega
  have hc₀ : (c : V) ∉ ((T.erase t : Finset V) : Set V) := fun h =>
    c.2 (Finset.mem_of_mem_erase h)
  have hd₀ : (d : V) ∉ ((T.erase t : Finset V) : Set V) := fun h =>
    d.2 (Finset.mem_of_mem_erase h)
  obtain ⟨q⟩ := (hG.connected_induce_compl _ hT₀).preconnected ⟨c, hc₀⟩ ⟨d, hd₀⟩
  let p : G.Walk c d := q.map (Embedding.induce _).toHom
  have hp : ∀ z ∈ p.support, z ∉ ((T.erase t : Finset V) : Set V) := by
    intro z hz
    have hz' : z ∈ (q.map (Embedding.induce _).toHom).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨w, _, rfl⟩ := hz'
    exact w.2
  have hdC : (d : V) ∉ reachSet G (T : Set V) c := fun ⟨_, h⟩ => hcd h
  obtain ⟨u, hu, z, hz, hzC, huz, _⟩ :=
    exists_adj_mem_of_walk G (reachSet G (T : Set V) c)ᶜ p (by simpa using self_mem_reachSet G c)
      hdC
  have hu : u ∈ reachSet G (T : Set V) c := by simpa using hu
  have hzT : z ∈ T := by
    by_contra hzT
    exact hzC (mem_reachSet_of_adj G hu (by simpa using hzT) huz)
  have hzt : z = t := by
    by_contra hzt
    exact hp z hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzt, hzT⟩))
  subst hzt
  exact hno u hu huz.symm

/-- **Contractible edges** (Thomassen 1980). Every 3-connected finite simple graph with at least
five vertices has adjacent vertices $x, y$ such that $G - \{x, y, w\}$ is connected for every
vertex $w$. -/
theorem exists_contractible_edge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 3) (hcard : 5 ≤ Fintype.card V) :
    ∃ x y, G.Adj x y ∧ ∀ w, (G.induce ((({x, y, w} : Finset V)) : Set V)ᶜ).Connected := by
  classical
  by_contra hno
  push Not at hno
  -- a separator of three vertices leaves a nonempty graph
  have hne : ∀ T : Finset V, T.card ≤ 3 → Nonempty (((T : Set V))ᶜ : Set V) := by
    intro T hT
    by_contra hno'
    have hall : ∀ v, v ∈ T := fun v => by
      by_contra hv
      exact hno' ⟨⟨v, hv⟩⟩
    have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset V)) => hall v)
    rw [Finset.card_univ] at this
    omega
  have hcard3 : ∀ x y w : V, ({x, y, w} : Finset V).card ≤ 3 := by
    intro x y w
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le y ({w} : Finset V)
    rw [Finset.card_singleton] at this
    omega
  have hsplit : ∀ T : Finset V, T.card ≤ 3 → ¬ (G.induce (T : Set V)ᶜ).Connected →
      ∃ c d : (((T : Set V))ᶜ : Set V), ¬ (G.induce (T : Set V)ᶜ).Reachable c d := by
    intro T hT hdis
    have hpre : ¬ (G.induce (T : Set V)ᶜ).Preconnected := fun hp =>
      hdis (connected_iff _ |>.mpr ⟨hp, hne T hT⟩)
    simp only [Preconnected, not_forall] at hpre
    exact hpre
  -- `G` has an edge
  have hconn : G.Connected := hG.connected (by omega)
  obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x y, G.Adj x y := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated x)
    exact ⟨x, y, hxy⟩
  let P : ℕ → Prop := fun k => ∃ (x y w : V) (c : ((((({x, y, w} : Finset V)) : Set V))ᶜ : Set V)),
    G.Adj x y ∧ ¬ (G.induce ((({x, y, w} : Finset V)) : Set V)ᶜ).Connected ∧
      (reachSet G ((({x, y, w} : Finset V)) : Set V) c).ncard = k
  have hex : ∃ k, P k := by
    obtain ⟨w, hw⟩ := hno x₀ y₀ hxy₀
    obtain ⟨c, _, _⟩ := hsplit _ (hcard3 _ _ _) hw
    exact ⟨_, x₀, y₀, w, c, hxy₀, hw, rfl⟩
  obtain ⟨x, y, w, c, hxy, hdis, hk⟩ := Nat.find_spec hex
  generalize hTdef : ({x, y, w} : Finset V) = T at c hdis hk
  set C : Set V := reachSet G (T : Set V) c with hCdef
  -- `w` is distinct from `x` and `y`
  have hwxy : w ≠ x ∧ w ≠ y := by
    have h2 : ∀ a b : V, ({a, b, a} : Finset V) = {a, b} ∧ ({a, b, b} : Finset V) = {a, b} := by
      intro a b
      constructor <;> ext <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    constructor <;> rintro rfl <;> apply hdis
    · rw [← hTdef, (h2 w y).1]
      exact hG.connected_induce_compl _ ((Finset.card_le_two).trans_lt (by omega))
    · rw [← hTdef, (h2 x w).2]
      exact hG.connected_induce_compl _ ((Finset.card_le_two).trans_lt (by omega))
  -- a vertex outside `T` not reachable from `c`
  obtain ⟨d, hcd⟩ : ∃ d : (((T : Set V))ᶜ : Set V), ¬ (G.induce (T : Set V)ᶜ).Reachable c d := by
    obtain ⟨p, q, hpq⟩ := hsplit T (hTdef ▸ hcard3 x y w) hdis
    by_cases hcp : (G.induce (T : Set V)ᶜ).Reachable c p
    · exact ⟨q, fun hcq => hpq (hcp.symm.trans hcq)⟩
    · exact ⟨p, hcp⟩
  -- a neighbour `v` of `w` in `C`
  obtain ⟨v, hvC, hwv⟩ := exists_adj_mem_reachSet hG T (hTdef ▸ hcard3 x y w) c d hcd
    (t := w) (by simp [← hTdef])
  have hvT : v ∉ T := by simpa using notMem_of_mem_reachSet G hvC
  -- the separator `{w, v, u}`
  obtain ⟨u, hu⟩ := hno w v hwv
  set T' : Finset V := {w, v, u} with hT'def
  obtain ⟨p, q, hpq⟩ := hsplit T' (hcard3 _ _ _) hu
  have hxT' : x ∈ T' → x = u := by
    intro hx
    simp only [hT'def, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · exact absurd hx.symm hwxy.1
    · exact absurd (hx ▸ (by simp [← hTdef] : x ∈ T)) hvT
    · exact hx
  have hyT' : y ∈ T' → y = u := by
    intro hy
    simp only [hT'def, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy | hy
    · exact absurd hy.symm hwxy.2
    · exact absurd (hy ▸ (by simp [← hTdef] : y ∈ T)) hvT
    · exact hy
  -- the vertex `r` among `x, y` outside `T'`
  obtain ⟨r, hrxy, hrT'⟩ : ∃ r : V, (r = x ∨ r = y) ∧ r ∉ T' := by
    by_cases hx : x ∈ T'
    · refine ⟨y, Or.inr rfl, fun hy => G.ne_of_adj hxy ?_⟩
      exact (hxT' hx).trans (hyT' hy).symm
    · exact ⟨x, Or.inl rfl, hx⟩
  let r' : (((T' : Set V))ᶜ : Set V) := ⟨r, by simpa using hrT'⟩
  -- a component `H` of `G - T'` avoiding `x` and `y`
  obtain ⟨h, hrh⟩ : ∃ h : (((T' : Set V))ᶜ : Set V),
      ¬ (G.induce (T' : Set V)ᶜ).Reachable h r' := by
    by_cases hpr : (G.induce (T' : Set V)ᶜ).Reachable p r'
    · exact ⟨q, fun hqr => hpq (hpr.trans hqr.symm)⟩
    · exact ⟨p, hpr⟩
  set H : Set V := reachSet G (T' : Set V) h with hHdef
  have hxyH : ∀ z, (z = x ∨ z = y) → z ∉ H := by
    intro z hz hzH
    obtain ⟨hzT', hhz⟩ := hzH
    apply hrh
    refine hhz.trans ?_
    rcases hrxy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Reachable.refl _
    · have hadj : (G.induce (T' : Set V)ᶜ).Adj ⟨z, hzT'⟩ r' := hxy.symm
      exact hadj.reachable
    · have hadj : (G.induce (T' : Set V)ᶜ).Adj ⟨z, hzT'⟩ r' := hxy
      exact hadj.reachable
    · exact Reachable.refl _
  -- a neighbour `v'` of `v` in `H`; it lies in `C`
  obtain ⟨v', hv'H, hvv'⟩ := exists_adj_mem_reachSet hG T' (hcard3 _ _ _) h r' hrh
    (t := v) (by simp [hT'def])
  have hv'T : v' ∉ (T : Set V) := by
    intro hv'
    simp only [← hTdef, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv'
    rcases hv' with hv' | hv' | hv'
    · exact hxyH v' (Or.inl hv') hv'H
    · exact hxyH v' (Or.inr hv') hv'H
    · exact notMem_of_mem_reachSet G hv'H (by simp [hT'def, hv'])
  have hv'C : v' ∈ C := mem_reachSet_of_adj G hvC hv'T hvv'
  -- `H ⊆ C`
  have hHC : H ⊆ C := by
    intro z hzH
    obtain ⟨hv'T', hhv'⟩ := hv'H
    obtain ⟨hzT', hhz⟩ := hzH
    obtain ⟨qq⟩ := hhv'.symm.trans hhz
    let pp : G.Walk v' z := qq.map (Embedding.induce _).toHom
    have hpp : ∀ a ∈ pp.support, a ∉ (T : Set V) := by
      intro a ha
      have ha' : a ∈ (qq.map (Embedding.induce _).toHom).support := ha
      rw [Walk.support_map, List.mem_map] at ha'
      obtain ⟨b, hb, rfl⟩ := ha'
      have hbH : (b : V) ∈ H := mem_reachSet_of_mem_support G _ hhv' qq hb
      intro hbT
      simp only [← hTdef, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hbT
      rcases hbT with hb' | hb' | hb'
      · exact hxyH _ (Or.inl hb') hbH
      · exact hxyH _ (Or.inr hb') hbH
      · refine notMem_of_mem_reachSet G hbH ?_
        simp only [hT'def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact Or.inl hb'
    have hzT : z ∉ (T : Set V) := hpp z pp.end_mem_support
    obtain ⟨_, hcv'⟩ := hv'C
    exact ⟨hzT, hcv'.trans (reachable_induce_of_walk G (T : Set V) pp hv'T hzT hpp)⟩
  have hvH : v ∉ H := fun hvH => notMem_of_mem_reachSet G hvH (by simp [hT'def])
  have hlt : H.ncard < C.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hHC, fun he => hvH (he ▸ hvC)⟩)
      (Set.toFinite C)
  have hPH : P H.ncard := ⟨w, v, u, h, hwv, hu, rfl⟩
  exact Nat.find_min hex (hk ▸ hlt) hPH

end MetaMathlibExt.FourColor
