/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import MathlibExt.Combinatorics.NoncrossingPartition.Pairing
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank

/-!
# Intermediate genomes are non-crossing chord diagrams in the breakpoint graph

WIP.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.IntermediateGenomes

open SimpleGraph

variable {V : Type*}

/-! ### The model -/

-- The union graph of two genomes; for `A` and `B` it is the circular breakpoint graph.
def breakpointGraph (X Y : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => X u = v ∨ Y u = v

-- The number of components (cycles) of the union graph.
noncomputable def numCycles (X Y : V → V) : ℕ := Nat.card (breakpointGraph X Y).ConnectedComponent

section Basic

variable {X Y : V → V}

theorem breakpointGraph_adj (hX : Function.Involutive X) (hY : Function.Involutive Y) {u v : V} :
    (breakpointGraph X Y).Adj u v ↔ u ≠ v ∧ (X u = v ∨ Y u = v) := by
  simp only [breakpointGraph, fromRel_adj]
  constructor
  · rintro ⟨h, (h1 | h1) | (h1 | h1)⟩
    · exact ⟨h, Or.inl h1⟩
    · exact ⟨h, Or.inr h1⟩
    · exact ⟨h, Or.inl (by rw [← h1, hX])⟩
    · exact ⟨h, Or.inr (by rw [← h1, hY])⟩
  · rintro ⟨h, h1⟩
    exact ⟨h, Or.inl h1⟩

theorem breakpointGraph_comm (X Y : V → V) : breakpointGraph X Y = breakpointGraph Y X := by
  ext u v
  simp only [breakpointGraph, fromRel_adj]
  tauto

theorem numCycles_comm (X Y : V → V) : numCycles X Y = numCycles Y X := by
  rw [numCycles, numCycles, breakpointGraph_comm]

theorem adj_self_left {u : V} (hu : X u ≠ u) :
    (breakpointGraph X Y).Adj u (X u) := by
  simp only [breakpointGraph, fromRel_adj]
  exact ⟨hu.symm, by simp⟩

theorem adj_self_right {u : V} (hu : Y u ≠ u) :
    (breakpointGraph X Y).Adj u (Y u) := by
  simp only [breakpointGraph, fromRel_adj]
  exact ⟨hu.symm, by simp⟩

theorem reachable_left (u : V) : (breakpointGraph X Y).Reachable u (X u) := by
  by_cases hu : X u = u
  · rw [hu]
  · exact (adj_self_left (Y := Y) hu).reachable

theorem reachable_right (u : V) : (breakpointGraph X Y).Reachable u (Y u) := by
  by_cases hu : Y u = u
  · rw [hu]
  · exact (adj_self_right (X := X) hu).reachable

end Basic

variable [DecidableEq V]

instance (X Y : V → V) : DecidableRel (breakpointGraph X Y).Adj := fun u v => by
  unfold breakpointGraph; simp only [fromRel_adj]; infer_instance

-- Replace the adjacencies `{p, X p}` and `{r, X r}` by `{p, r}` and `{X p, X r}`.
def dcj (X : V → V) (p r : V) : V → V := fun v =>
  if v = p then r else if v = r then p else if v = X p then X r else if v = X r then X p
  else X v

/-- **Double cut and join on the circular breakpoint graph.** `Y` is obtained from the genome
`X` (an involution of the vertices: `v` and `X v` are adjacent when `X v ≠ v`) by one DCJ: two
distinct adjacencies `{p, X p}` and `{r, X r}` are removed and their four extremities are joined
the other way, as `{p, r}` and `{X p, X r}`. -/
def IsDCJ (X Y : V → V) : Prop :=
  ∃ p r, X p ≠ p ∧ X r ≠ r ∧ p ≠ r ∧ X p ≠ r ∧ Y = dcj X p r


section DCJ

variable {X : V → V} {p r : V}

theorem dcj_apply_left (X : V → V) (p r : V) : dcj X p r p = r := by simp [dcj]

theorem dcj_apply_right (hpr : p ≠ r) : dcj X p r r = p := by
  simp [dcj, Ne.symm hpr]

theorem dcj_apply_left_partner (hX : X p ≠ p) (hr : X p ≠ r) :
    dcj X p r (X p) = X r := by
  simp [dcj, hX, hr]

theorem dcj_apply_right_partner (hX : Function.Involutive X) (hXr : X r ≠ r) (hpr : p ≠ r)
    (hr : X p ≠ r) : dcj X p r (X r) = X p := by
  have h1 : X r ≠ p := fun h => hr (by rw [← h, hX])
  have h2 : X r ≠ X p := fun h => hpr (hX.injective h).symm
  simp [dcj, h1, hXr, h2]

theorem dcj_apply_of_ne {v : V} (h1 : v ≠ p) (h2 : v ≠ r) (h3 : v ≠ X p) (h4 : v ≠ X r) :
    dcj X p r v = X v := by
  simp [dcj, h1, h2, h3, h4]

end DCJ

section DCJProps

variable {X : V → V} {p r : V}

theorem dcj_involutive (hX : Function.Involutive X) (hp : X p ≠ p) (hr : X r ≠ r) (hpr : p ≠ r)
    (hXpr : X p ≠ r) : Function.Involutive (dcj X p r) := by
  have h1 : X r ≠ p := fun h => hXpr (by rw [← h, hX])
  have h2 : X r ≠ X p := fun h => hpr (hX.injective h).symm
  intro v
  by_cases hvp : v = p
  · subst hvp; rw [dcj_apply_left, dcj_apply_right hpr]
  by_cases hvr : v = r
  · subst hvr; rw [dcj_apply_right hpr, dcj_apply_left]
  by_cases hvq : v = X p
  · subst hvq; rw [dcj_apply_left_partner hp hXpr, dcj_apply_right_partner hX hr hpr hXpr]
  by_cases hvs : v = X r
  · subst hvs; rw [dcj_apply_right_partner hX hr hpr hXpr, dcj_apply_left_partner hp hXpr]
  rw [dcj_apply_of_ne hvp hvr hvq hvs]
  have e1 : X v ≠ p := fun h => hvq (by rw [← h, hX])
  have e2 : X v ≠ r := fun h => hvs (by rw [← h, hX])
  have e3 : X v ≠ X p := fun h => hvp (hX.injective h)
  have e4 : X v ≠ X r := fun h => hvr (hX.injective h)
  rw [dcj_apply_of_ne e1 e2 e3 e4, hX]

theorem dcj_ne_self (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) (hpr : p ≠ r)
    (hXpr : X p ≠ r) (v : V) : dcj X p r v ≠ v := by
  have h2 : X r ≠ X p := fun h => hpr (hX.injective h).symm
  by_cases hvp : v = p
  · subst hvp; rw [dcj_apply_left]; exact Ne.symm hpr
  by_cases hvr : v = r
  · subst hvr; rw [dcj_apply_right hpr]; exact hpr
  by_cases hvq : v = X p
  · subst hvq; rw [dcj_apply_left_partner (hXf p) hXpr]; exact h2
  by_cases hvs : v = X r
  · subst hvs; rw [dcj_apply_right_partner hX (hXf r) hpr hXpr]; exact h2.symm
  rw [dcj_apply_of_ne hvp hvr hvq hvs]; exact hXf v

end DCJProps

/-! ### How one DCJ changes the number of cycles -/

omit [DecidableEq V] in
theorem card_le_card_sup_edge_add_one [Finite V] (G : SimpleGraph V) (a b : V) :
    Nat.card G.ConnectedComponent ≤ Nat.card (G ⊔ edge a b).ConnectedComponent + 1 := by
  by_cases h : G.Reachable a b
  · rw [StatMech.Lattice.card_components_sup_edge_of_reachable G a b h]; omega
  · rw [← StatMech.Lattice.card_components_sup_edge_of_not_reachable G a b h]

omit [DecidableEq V] in
-- A set of vertices closed under adjacency contains everything reachable from it.
theorem mem_of_reachable_of_closed {G : SimpleGraph V} {S : V → Prop}
    (hS : ∀ a b, G.Adj a b → S a → S b) {u w : V} (h : G.Reachable u w) (hu : S u) : S w := by
  obtain ⟨wk⟩ := h
  induction wk with
  | nil => exact hu
  | cons hab _ ih => exact ih (hS _ _ hab hu)

section Count

variable [Finite V] {X Y : V → V} {p r : V}

-- One DCJ on `X` raises the number of cycles of `X ∪ Y` by at most one.
theorem numCycles_dcj_le (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hp : X p ≠ p) (hr : X r ≠ r) (hpr : p ≠ r) (hXpr : X p ≠ r) :
    numCycles (dcj X p r) Y ≤ numCycles X Y + 1 := by
  have hX' := dcj_involutive hX hp hr hpr hXpr
  set G := breakpointGraph X Y
  set G' := breakpointGraph (dcj X p r) Y
  have hle : G ≤ G' ⊔ edge p (X p) ⊔ edge r (X r) := by
    intro u v huv
    rw [breakpointGraph_adj hX hY] at huv
    obtain ⟨hne, h | h⟩ := huv
    · by_cases hu1 : u = p
      · subst hu1; subst h; exact Or.inl (Or.inr (by simp [edge_adj, hne]))
      by_cases hu2 : u = X p
      · subst hu2; rw [hX] at h; subst h
        exact Or.inl (Or.inr (by simp [edge_adj, hne]))
      by_cases hu3 : u = r
      · subst hu3; subst h; exact Or.inr (by simp [edge_adj, hne])
      by_cases hu4 : u = X r
      · subst hu4; rw [hX] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
      refine Or.inl (Or.inl ?_)
      rw [breakpointGraph_adj hX' hY, dcj_apply_of_ne hu1 hu3 hu2 hu4]
      exact ⟨hne, Or.inl h⟩
    · refine Or.inl (Or.inl ?_)
      rw [breakpointGraph_adj hX' hY]
      exact ⟨hne, Or.inr h⟩
  have h1 : G'.Reachable p r := by
    have := reachable_left (X := dcj X p r) (Y := Y) p
    rwa [dcj_apply_left] at this
  have h2 : G'.Reachable (X p) (X r) := by
    have := reachable_left (X := dcj X p r) (Y := Y) (X p)
    rwa [dcj_apply_left_partner hp hXpr] at this
  have h3 : (G' ⊔ edge p (X p)).Reachable r (X r) := by
    have hm : G' ≤ G' ⊔ edge p (X p) := le_sup_left
    have he : (G' ⊔ edge p (X p)).Reachable p (X p) :=
      Adj.reachable (Or.inr (by simp [edge_adj, Ne.symm hp]))
    exact (h1.mono hm).symm.trans (he.trans (h2.mono hm))
  have c1 := ConnectedComponent.card_le_card_of_le hle
  rw [StatMech.Lattice.card_components_sup_edge_of_reachable _ _ _ h3] at c1
  have c2 := card_le_card_sup_edge_add_one G' p (X p)
  show Nat.card G'.ConnectedComponent ≤ Nat.card G.ConnectedComponent + 1
  omega

-- If `{p, X p}` is an adjacency of `X` but not of `Y`, the DCJ on `Y` that creates it (cutting
-- `{p, Y p}` and `{X p, Y (X p)}`) splits a cycle of `X ∪ Y` in two.
theorem numCycles_dcj_split (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hXf : ∀ v, X v ≠ v) (hYf : ∀ v, Y v ≠ v) (hpq : Y p ≠ X p) :
    numCycles X (dcj Y p (X p)) = numCycles X Y + 1 := by
  set q := X p with hq
  set Y' := dcj Y p q with hY'
  have hpq' : p ≠ q := (hXf p).symm
  have hqp : X q = p := hX p
  have hsp : Y q ≠ p := fun h => hpq (by rw [← h, hY])
  have hrs : Y p ≠ Y q := fun h => hpq' (hY.injective h)
  have hY'inv := dcj_involutive hY (hYf p) (hYf q) hpq' hpq
  have e1 : Y' p = q := dcj_apply_left Y p q
  have e2 : Y' q = p := dcj_apply_right hpq'
  have e3 : Y' (Y p) = Y q := dcj_apply_left_partner (hYf p) hpq
  have e4 : Y' (Y q) = Y p := dcj_apply_right_partner hY (hYf q) hpq' hpq
  set G := breakpointGraph X Y
  set G' := breakpointGraph X Y'
  have hG : ∀ {u v}, G.Adj u v ↔ u ≠ v ∧ (X u = v ∨ Y u = v) := breakpointGraph_adj hX hY
  have hG' : ∀ {u v}, G'.Adj u v ↔ u ≠ v ∧ (X u = v ∨ Y' u = v) := breakpointGraph_adj hX hY'inv
  -- the two graphs agree once both new edges are added
  have heq : G ⊔ edge (Y p) (Y q) = G' ⊔ edge p (Y p) ⊔ edge q (Y q) := by
    apply le_antisymm
    · intro u v huv
      rcases huv with huv | huv
      · rw [hG] at huv
        obtain ⟨hne, h | h⟩ := huv
        · exact Or.inl (Or.inl (hG'.2 ⟨hne, Or.inl h⟩))
        by_cases hu1 : u = p
        · subst hu1; subst h; exact Or.inl (Or.inr (by simp [edge_adj, hne]))
        by_cases hu2 : u = Y p
        · subst hu2; rw [hY] at h; subst h; exact Or.inl (Or.inr (by simp [edge_adj, hne]))
        by_cases hu3 : u = q
        · subst hu3; subst h; exact Or.inr (by simp [edge_adj, hne])
        by_cases hu4 : u = Y q
        · subst hu4; rw [hY] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
        refine Or.inl (Or.inl (hG'.2 ⟨hne, Or.inr ?_⟩))
        rw [hY', dcj_apply_of_ne hu1 hu3 hu2 hu4]; exact h
      · rw [edge_adj] at huv
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := huv
        · exact Or.inl (Or.inl (hG'.2 ⟨hne, Or.inr e3⟩))
        · exact Or.inl (Or.inl (hG'.2 ⟨hne, Or.inr e4⟩))
    · intro u v huv
      rcases huv with (huv | huv) | huv
      · rw [hG'] at huv
        obtain ⟨hne, h | h⟩ := huv
        · exact Or.inl (hG.2 ⟨hne, Or.inl h⟩)
        by_cases hu1 : u = p
        · subst hu1; rw [e1] at h; subst h; exact Or.inl (hG.2 ⟨hne, Or.inl rfl⟩)
        by_cases hu3 : u = q
        · subst hu3; rw [e2] at h; subst h; exact Or.inl (hG.2 ⟨hne, Or.inl hqp⟩)
        by_cases hu2 : u = Y p
        · subst hu2; rw [e3] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
        by_cases hu4 : u = Y q
        · subst hu4; rw [e4] at h; subst h; exact Or.inr (by simp [edge_adj, hne])
        rw [hY', dcj_apply_of_ne hu1 hu3 hu2 hu4] at h
        exact Or.inl (hG.2 ⟨hne, Or.inr h⟩)
      · rw [edge_adj] at huv
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := huv
        · exact Or.inl (hG.2 ⟨hne, Or.inr rfl⟩)
        · exact Or.inl (hG.2 ⟨hne, Or.inr (hY _)⟩)
      · rw [edge_adj] at huv
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := huv
        · exact Or.inl (hG.2 ⟨hne, Or.inr rfl⟩)
        · exact Or.inl (hG.2 ⟨hne, Or.inr (hY _)⟩)
  -- `Y p` and `Y q` lie on one cycle of `X ∪ Y`
  have hr1 : G.Reachable (Y p) (Y q) :=
    (reachable_right (X := X) (Y := Y) p).symm.trans
      ((reachable_left (X := X) (Y := Y) p).trans (reachable_right (X := X) (Y := Y) q))
  -- `{p, q}` is a whole cycle of `X ∪ Y'`
  have hclosed : ∀ w, G'.Reachable p w → w = p ∨ w = q := by
    intro w hw
    refine mem_of_reachable_of_closed (S := fun w => w = p ∨ w = q) ?_ hw (Or.inl rfl)
    intro a b hab ha
    rw [hG'] at hab
    obtain ⟨_, h | h⟩ := hab
    · rcases ha with rfl | rfl
      · exact Or.inr h.symm
      · exact Or.inl (hqp.symm.trans h).symm
    · rcases ha with rfl | rfl
      · exact Or.inr (e1.symm.trans h).symm
      · exact Or.inl (e2.symm.trans h).symm
  have hnr : ¬ G'.Reachable p (Y p) := by
    intro h
    rcases hclosed _ h with h1 | h1
    · exact hYf p h1
    · exact hpq h1
  have hr2 : (G' ⊔ edge p (Y p)).Reachable q (Y q) := by
    have hm : G' ≤ G' ⊔ edge p (Y p) := le_sup_left
    have hqp' : G'.Reachable q p := by
      have := reachable_left (X := X) (Y := Y') q
      rwa [hqp] at this
    have hrs' : G'.Reachable (Y p) (Y q) := by
      have := reachable_right (X := X) (Y := Y') (Y p)
      rwa [e3] at this
    have he : (G' ⊔ edge p (Y p)).Reachable p (Y p) :=
      Adj.reachable (Or.inr (by simp [edge_adj, (hYf p).symm]))
    exact (hqp'.mono hm).trans (he.trans (hrs'.mono hm))
  have c1 := StatMech.Lattice.card_components_sup_edge_of_reachable G _ _ hr1
  rw [heq, StatMech.Lattice.card_components_sup_edge_of_reachable _ _ _ hr2] at c1
  have c2 := StatMech.Lattice.card_components_sup_edge_of_not_reachable G' _ _ hnr
  show Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1
  omega

end Count

end Domains.Biology.ComputationalBiology.IntermediateGenomes
