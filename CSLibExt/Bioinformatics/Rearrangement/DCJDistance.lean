/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The double-cut-and-join distance formula

Genomes on the same `N` genes are given, as in `MetaMathlibExt.Complexity.NPComplete.DCJMedian`,
by their adjacencies: gene `g` has the extremities `2g` (tail) and `2g + 1` (head), and a genome is
a simple graph on the extremities `Fin (2N)` in which each extremity lies in at most one adjacency
(`IsGenome`; an extremity in none is a telomere). A double cut and join (`IsDCJ`) cuts zero, one
or two adjacencies and rejoins the freed extremities and telomeres, and `DCJWithin A B k` says that
at most `k` of them transform `A` into `B`. The cycles and the odd paths of the adjacency graph of
`A` and `B` are counted on the connected components of the union graph `A ⊔ B` on the extremities
(`IsCycleComponent`, `IsOddPathComponent`, `numCycles`, `numOddPaths`), and `dcj_distance` proves
the formula `2 d_DCJ(A, B) = 2N - 2C - I` of Bergeron, Mixtacki and Stoye.

## Main definitions

* `IsCycleComponent`, `IsOddPathComponent`: the components of `A ⊔ B` that are cycles and odd
  paths of the adjacency graph.
* `numCycles`, `numOddPaths`: their numbers `C` and `I`.

## Main statement

* `dcj_distance`: for genomes `A` and `B`, there is `d` with `2d = 2N - 2C - I` such that at most
  `d` DCJs transform `A` into `B` and no fewer than `d` do.

## Implementation notes

The proof is derived here. Its potential is `2C + I`, written as a sum over the vertex sets of the
components of `A ⊔ B` of a weight, `2` for a cycle, `1` for an odd path and `0` for an even path;
it is even and at most `2N`, and it is `2N` for `A = B`. A DCJ changes adjacencies only at a set
`T` of at most four extremities, so the components that avoid `T` are the same before and after,
with the same weights, and the change is that of the at most two components that meet `T`. These
weigh at most `2` each, at most `1` when they contain a new telomere, and two new cycles force the
old component of a DCJ on two adjacencies to be a cycle; with the parity, one DCJ raises the
potential by at most `2`. When `A ≠ B`, the DCJ that creates an adjacency of `B` that `A` lacks,
or, when every adjacency of `B` is one of `A`, the cut of an adjacency of `A` whose extremities
are telomeres of `B`, raises it by exactly `2`. Induction on `2N - (2C + I)` then gives the number
of DCJs, and the bound along any sequence of DCJs its minimality.

The definitions and the theorem keep the full names, statements and docstrings that they had as
wanted declarations in `WantedExt.Biology.ComputationalBiology.DCJDistanceWanted`.

## References

* A. Bergeron, J. Mixtacki and J. Stoye, "A unifying view of genome rearrangements", WABI 2006,
  LNBI 4175, Springer, pp. 163-173, 2006, doi:10.1007/11851561_16, Theorem 1.
* S. Yancopoulos, O. Attie and R. Friedberg, "Efficient sorting of genomic permutations by
  translocation, inversion and block interchange", Bioinformatics 21(16):3340-3346, 2005 (the
  DCJ operation).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.DCJDistanceWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian

variable {N : ℕ}

/-- The component `K` of `A ⊔ B` corresponds to a cycle of the adjacency graph: every extremity
in `K` lies in an adjacency of `A` and in an adjacency of `B`. -/
def IsCycleComponent (A B : SimpleGraph (Fin (2 * N))) (K : (A ⊔ B).ConnectedComponent) :
    Prop :=
  ∀ v, (A ⊔ B).connectedComponentMk v = K → (∃ w, A.Adj v w) ∧ ∃ w, B.Adj v w

/-- The component `K` of `A ⊔ B` corresponds to an odd path of the adjacency graph: it is not a
cycle and has an odd number of extremities (the edges of its path). -/
def IsOddPathComponent (A B : SimpleGraph (Fin (2 * N))) (K : (A ⊔ B).ConnectedComponent) :
    Prop :=
  ¬ IsCycleComponent A B K ∧ Odd (Nat.card {v // (A ⊔ B).connectedComponentMk v = K})

/-- The number `C` of cycles of the adjacency graph. -/
noncomputable def numCycles (A B : SimpleGraph (Fin (2 * N))) : ℕ :=
  Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K}

/-- The number `I` of odd paths of the adjacency graph. -/
noncomputable def numOddPaths (A B : SimpleGraph (Fin (2 * N))) : ℕ :=
  Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K}

open Finset

section Components

variable {V : Type} [Fintype V]

open Classical in
/-- The vertex set of the component of `v` in `X`. -/
private noncomputable def compSet (X : SimpleGraph V) (v : V) : Finset V :=
  univ.filter (fun w => X.Reachable v w)

private theorem mem_compSet {X : SimpleGraph V} {v w : V} :
    w ∈ compSet X v ↔ X.Reachable v w := by
  simp [compSet]

private theorem self_mem_compSet (X : SimpleGraph V) (v : V) : v ∈ compSet X v :=
  mem_compSet.2 (SimpleGraph.Reachable.refl v)

private theorem compSet_eq_of_reachable {X : SimpleGraph V} {v w : V} (h : X.Reachable v w) :
    compSet X v = compSet X w := by
  ext x
  simp only [mem_compSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private theorem compSet_eq_of_mem {X : SimpleGraph V} {v w : V} (h : w ∈ compSet X v) :
    compSet X w = compSet X v :=
  (compSet_eq_of_reachable (mem_compSet.1 h)).symm

open Classical in
/-- The family of the vertex sets of the components of `X`. -/
private noncomputable def comps (X : SimpleGraph V) : Finset (Finset V) :=
  univ.image (compSet X)

private theorem mem_comps {X : SimpleGraph V} {S : Finset V} :
    S ∈ comps X ↔ ∃ v, compSet X v = S := by
  classical
  simp [comps]

/-- Every vertex of a component set has its neighbours in it. -/
private theorem adj_mem_compSet {X : SimpleGraph V} {v w x : V} (hw : w ∈ compSet X v)
    (h : X.Adj w x) : x ∈ compSet X v :=
  mem_compSet.2 ((mem_compSet.1 hw).trans h.reachable)

/-- A component set is contained in any set that contains its vertex and is closed under
adjacency. -/
private theorem compSet_subset {X : SimpleGraph V} {v : V} {S : Finset V} (hv : v ∈ S)
    (hS : ∀ x ∈ S, ∀ y, X.Adj x y → y ∈ S) : compSet X v ⊆ S := by
  intro w hw
  obtain ⟨p⟩ := mem_compSet.1 hw
  induction p with
  | nil => exact hv
  | cons h _ ih => exact ih (hS _ hv _ h) (mem_compSet.2 ⟨by assumption⟩)

private theorem compSet_eq_singleton {X : SimpleGraph V} {v : V} (hv : ∀ y, ¬ X.Adj v y) :
    compSet X v = {v} := by
  apply le_antisymm
  · exact compSet_subset (mem_singleton_self v) (by
      intro x hx y hxy
      rw [mem_singleton] at hx
      subst hx
      exact absurd hxy (hv y))
  · simpa using self_mem_compSet X v

private theorem compSet_eq_pair [DecidableEq V] {X : SimpleGraph V} {p q : V} (hpq : X.Adj p q)
    (hp : ∀ y, X.Adj p y → y = q) (hq : ∀ y, X.Adj q y → y = p) :
    compSet X p = {p, q} := by
  apply le_antisymm
  · refine compSet_subset (by simp) ?_
    intro x hx y hxy
    rcases mem_insert.1 hx with rfl | hx
    · simp [hp y hxy]
    · rw [mem_singleton] at hx
      subst hx
      simp [hq y hxy]
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact self_mem_compSet X _
    · rw [mem_singleton] at hx
      subst hx
      exact mem_compSet.2 hpq.reachable

/-- Distinct component sets are disjoint. -/
private theorem compSet_disjoint_or_eq (X : SimpleGraph V) (v w : V) :
    compSet X v = compSet X w ∨ Disjoint (compSet X v) (compSet X w) := by
  by_cases h : X.Reachable v w
  · exact Or.inl (compSet_eq_of_reachable h)
  · refine Or.inr (disjoint_left.2 fun x hxv hxw => h ?_)
    exact (mem_compSet.1 hxv).trans (mem_compSet.1 hxw).symm

/-- The component sets partition the vertices. -/
private theorem sum_card_comps (X : SimpleGraph V) :
    ∑ S ∈ comps X, S.card = Fintype.card V := by
  classical
  have hcover : (comps X).biUnion id = univ := by
    ext v
    simp only [mem_biUnion, id, mem_univ, iff_true]
    exact ⟨compSet X v, mem_comps.2 ⟨v, rfl⟩, self_mem_compSet X v⟩
  rw [← card_univ, ← hcover, card_biUnion]
  · rfl
  · intro S hS T hT hST
    obtain ⟨v, rfl⟩ := mem_comps.1 hS
    obtain ⟨w, rfl⟩ := mem_comps.1 hT
    rcases compSet_disjoint_or_eq X v w with h | h
    · exact absurd h hST
    · exact h

/-! ### Agreement away from a set of vertices -/

omit [Fintype V] in
/-- If `X` and `Y` have the same edges at every vertex outside `T`, a vertex whose `X`-component
avoids `T` reaches in `Y` everything it reaches in `X`. -/
private theorem reach_of_avoid {X Y : SimpleGraph V} {T : Finset V}
    (hXY : ∀ x ∉ T, ∀ y, X.Adj x y → Y.Adj x y) :
    ∀ {v w : V}, X.Walk v w → (∀ t ∈ T, ¬ X.Reachable v t) → Y.Reachable v w := by
  intro v w p
  induction p with
  | nil => exact fun _ => SimpleGraph.Reachable.refl _
  | @cons a b c h p ih =>
    intro hv
    have ha : a ∉ T := fun haT => hv a haT (SimpleGraph.Reachable.refl a)
    have hb : ∀ t ∈ T, ¬ X.Reachable b t := fun t ht hbt => hv t ht (h.reachable.trans hbt)
    exact (hXY a ha b h).reachable.trans (ih hb)

omit [Fintype V] in
/-- The converse direction: walks in `Y` from such a vertex are walks in `X`. -/
private theorem reach_of_avoid' {X Y : SimpleGraph V} {T : Finset V}
    (hXY : ∀ x ∉ T, ∀ y, Y.Adj x y → X.Adj x y) :
    ∀ {v w : V}, Y.Walk v w → (∀ t ∈ T, ¬ X.Reachable v t) → X.Reachable v w := by
  intro v w p
  induction p with
  | nil => exact fun _ => SimpleGraph.Reachable.refl _
  | @cons a b c h p ih =>
    intro hv
    have ha : a ∉ T := fun haT => hv a haT (SimpleGraph.Reachable.refl a)
    have hab : X.Adj a b := hXY a ha b h
    have hb : ∀ t ∈ T, ¬ X.Reachable b t := fun t ht hbt => hv t ht (hab.reachable.trans hbt)
    exact hab.reachable.trans (ih hb)

omit [Fintype V] in
/-- A vertex that reaches `T` in `X` reaches `T` in `Y`. -/
private theorem reach_T {X Y : SimpleGraph V} {T : Finset V}
    (hXY : ∀ x ∉ T, ∀ y, X.Adj x y → Y.Adj x y) :
    ∀ {v t : V}, X.Walk v t → t ∈ T → ∃ t' ∈ T, Y.Reachable v t' := by
  intro v t p
  induction p with
  | nil => exact fun ht => ⟨_, ht, SimpleGraph.Reachable.refl _⟩
  | @cons a b c h p ih =>
    intro hc
    by_cases ha : a ∈ T
    · exact ⟨a, ha, SimpleGraph.Reachable.refl a⟩
    · obtain ⟨t', ht', hbt'⟩ := ih hc
      exact ⟨t', ht', (hXY a ha b h).reachable.trans hbt'⟩

/-- For graphs with the same edges at the vertices outside `T`, the component sets that avoid `T`
are the same. -/
private theorem compSet_eq_of_avoid {X Y : SimpleGraph V} {T : Finset V}
    (hXY : ∀ x ∉ T, ∀ y, X.Adj x y ↔ Y.Adj x y) {v : V} (hv : Disjoint (compSet X v) T) :
    compSet Y v = compSet X v := by
  have hv' : ∀ t ∈ T, ¬ X.Reachable v t := fun t ht hvt =>
    disjoint_left.1 hv (mem_compSet.2 hvt) ht
  ext w
  simp only [mem_compSet]
  constructor
  · rintro ⟨p⟩
    exact reach_of_avoid' (fun x hx y => (hXY x hx y).2) p hv'
  · rintro ⟨p⟩
    exact reach_of_avoid (fun x hx y => (hXY x hx y).1) p hv'

open Classical in
private theorem comps_filter_disjoint_eq {X Y : SimpleGraph V} {T : Finset V}
    (hXY : ∀ x ∉ T, ∀ y, X.Adj x y ↔ Y.Adj x y) :
    (comps X).filter (fun S => Disjoint S T) = (comps Y).filter (fun S => Disjoint S T) := by
  have hYX : ∀ x ∉ T, ∀ y, Y.Adj x y ↔ X.Adj x y := fun x hx y => (hXY x hx y).symm
  ext S
  simp only [mem_filter, mem_comps]
  constructor
  · rintro ⟨⟨v, rfl⟩, hS⟩
    exact ⟨⟨v, compSet_eq_of_avoid hXY hS⟩, hS⟩
  · rintro ⟨⟨v, rfl⟩, hS⟩
    exact ⟨⟨v, compSet_eq_of_avoid hYX hS⟩, hS⟩


/-! ### Weights of components and the potential `2C + I` -/

/-- The cycle condition on a vertex set: each of its vertices lies in an adjacency of `G` and in
one of `B`. -/
private def Cyc (G B : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, (∃ w, G.Adj v w) ∧ ∃ w, B.Adj v w

open Classical in
/-- The weight of a component set: `2` for a cycle, `1` for an odd path, `0` for an even path. -/
private noncomputable def wt (G B : SimpleGraph V) (S : Finset V) : ℕ :=
  if Cyc G B S then 2 else if Odd S.card then 1 else 0

/-- The potential `2C + I`, summed over the component sets of `G ⊔ B`. -/
private noncomputable def pot (G B : SimpleGraph V) : ℕ :=
  ∑ S ∈ comps (G ⊔ B), wt G B S

omit [Fintype V] in
private theorem wt_le_two (G B : SimpleGraph V) (S : Finset V) : wt G B S ≤ 2 := by
  unfold wt; split_ifs <;> omega

omit [Fintype V] in
private theorem wt_le_one {G B : SimpleGraph V} {S : Finset V} {v : V} (hv : v ∈ S)
    (hG : ∀ w, ¬ G.Adj v w) : wt G B S ≤ 1 := by
  have hc : ¬ Cyc G B S := fun h => by obtain ⟨w, hw⟩ := (h v hv).1; exact hG w hw
  unfold wt
  split_ifs <;> omega

omit [Fintype V] in
private theorem wt_of_cyc {G B : SimpleGraph V} {S : Finset V} (h : Cyc G B S) :
    wt G B S = 2 := by
  simp [wt, h]

omit [Fintype V] in
private theorem wt_of_not_cyc {G B : SimpleGraph V} {S : Finset V} (h : ¬ Cyc G B S)
    (hodd : Odd S.card) : wt G B S = 1 := by
  simp [wt, h, hodd]

omit [Fintype V] in
/-- The cycle condition only depends on which vertices have a neighbour. -/
private theorem cyc_congr {G H B : SimpleGraph V} {S : Finset V}
    (h : ∀ v ∈ S, (∃ w, G.Adj v w) ↔ ∃ w, H.Adj v w) : Cyc G B S ↔ Cyc H B S := by
  unfold Cyc
  exact ⟨fun hc v hv => ⟨(h v hv).1 (hc v hv).1, (hc v hv).2⟩,
    fun hc v hv => ⟨(h v hv).2 (hc v hv).1, (hc v hv).2⟩⟩

omit [Fintype V] in
private theorem wt_congr {G H B : SimpleGraph V} {S : Finset V}
    (h : ∀ v ∈ S, (∃ w, G.Adj v w) ↔ ∃ w, H.Adj v w) : wt G B S = wt H B S := by
  by_cases hc : Cyc G B S
  · simp [wt, hc, (cyc_congr h).1 hc]
  · have hc' : ¬ Cyc H B S := fun h' => hc ((cyc_congr h).2 h')
    simp [wt, hc, hc']

/-- A component set with the cycle condition has an even number of vertices: the adjacency of
the genome `G` pairs its vertices. -/
private theorem even_card_of_cyc {G B : SimpleGraph V} (hG : IsGenome G) {v : V}
    (h : Cyc G B (compSet (G ⊔ B) v)) : Even (compSet (G ⊔ B) v).card := by
  classical
  set S := compSet (G ⊔ B) v
  have hpart : ∀ x ∈ S, ∃ y, G.Adj x y := fun x hx => (h x hx).1
  let g : (x : V) → x ∈ S → V := fun x hx => (hpart x hx).choose
  have hg : ∀ x hx, G.Adj x (g x hx) := fun x hx => (hpart x hx).choose_spec
  have gmem : ∀ x (hx : x ∈ S), g x hx ∈ S := fun x hx =>
    adj_mem_compSet hx ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl (hg x hx)))
  have hsum : ∑ x ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution g (fun _ _ => by decide) (fun x hx _ => (hg x hx).ne.symm) gmem
      (fun x hx => hG _ _ _ (hg (g x hx) (gmem x hx)) (hg x hx).symm)
  rw [sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).1 hsum

/-- The weight of a component set is at most its number of vertices. -/
private theorem wt_le_card (G B : SimpleGraph V) (v : V) :
    wt G B (compSet (G ⊔ B) v) ≤ (compSet (G ⊔ B) v).card := by
  classical
  unfold wt
  split_ifs with hc ho
  · obtain ⟨w, hw⟩ := (hc v (self_mem_compSet _ v)).1
    have hw' : w ∈ compSet (G ⊔ B) v :=
      adj_mem_compSet (self_mem_compSet _ v) ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hw))
    have : ({v, w} : Finset V).card = 2 := card_pair hw.ne
    rw [← this]
    exact card_le_card (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact self_mem_compSet _ _
      · rw [mem_singleton] at hx; subst hx; exact hw')
  · exact card_pos.2 ⟨v, self_mem_compSet _ v⟩
  · exact Nat.zero_le _

/-- The potential is at most the number of vertices. -/
private theorem pot_le (G B : SimpleGraph V) : pot G B ≤ Fintype.card V := by
  rw [← sum_card_comps (G ⊔ B)]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨v, rfl⟩ := mem_comps.1 hS
  exact wt_le_card G B v

/-- The potential has the parity of the number of vertices. -/
private theorem pot_even {G B : SimpleGraph V} (hG : IsGenome G)
    (hV : Even (Fintype.card V)) : Even (pot G B) := by
  classical
  have hmod : ∀ S ∈ comps (G ⊔ B), ((wt G B S : ℕ) : ZMod 2) = (S.card : ZMod 2) := by
    intro S hS
    obtain ⟨v, rfl⟩ := mem_comps.1 hS
    unfold wt
    split_ifs with hc ho
    · rw [(ZMod.natCast_eq_zero_iff_even).2 (even_card_of_cyc hG hc)]; decide
    · obtain ⟨k, hk⟩ := ho
      rw [hk]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      simp
    · rw [Nat.not_odd_iff_even] at ho
      rw [(ZMod.natCast_eq_zero_iff_even).2 ho]; simp
  have h1 : ((pot G B : ℕ) : ZMod 2) = ((Fintype.card V : ℕ) : ZMod 2) := by
    unfold pot
    rw [← sum_card_comps (G ⊔ B)]
    push_cast
    exact sum_congr rfl hmod
  rw [← ZMod.natCast_eq_zero_iff_even, h1]
  exact (ZMod.natCast_eq_zero_iff_even).2 hV

/-! ### Splitting the potential at a set of vertices -/

open Classical in
/-- The part of the potential carried by the component sets that meet `T`. -/
private noncomputable def potIn (G B : SimpleGraph V) (T : Finset V) : ℕ :=
  ∑ S ∈ (comps (G ⊔ B)).filter (fun S => ¬ Disjoint S T), wt G B S

open Classical in
/-- The part of the potential carried by the component sets that avoid `T`. -/
private noncomputable def potOut (G B : SimpleGraph V) (T : Finset V) : ℕ :=
  ∑ S ∈ (comps (G ⊔ B)).filter (fun S => Disjoint S T), wt G B S

private theorem pot_split (G B : SimpleGraph V) (T : Finset V) :
    pot G B = potIn G B T + potOut G B T := by
  classical
  unfold pot potIn potOut
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- Genomes with the same adjacencies at every vertex outside `T` have the same potential away
from `T`. -/
private theorem potOut_congr {G H B : SimpleGraph V} {T : Finset V}
    (hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y) : potOut G B T = potOut H B T := by
  classical
  have hX : ∀ x ∉ T, ∀ y, (G ⊔ B).Adj x y ↔ (H ⊔ B).Adj x y := by
    intro x hx y
    simp only [SimpleGraph.sup_adj, hGH x hx y]
  unfold potOut
  rw [comps_filter_disjoint_eq hX]
  refine sum_congr rfl fun S hS => wt_congr fun v hv => ?_
  have hvT : v ∉ T := disjoint_left.1 (mem_filter.1 hS).2 hv
  exact ⟨fun ⟨w, hw⟩ => ⟨w, (hGH v hvT w).1 hw⟩, fun ⟨w, hw⟩ => ⟨w, (hGH v hvT w).2 hw⟩⟩

/-- The potential near `T` is at most the sum of the weights of the components of a set `R` of
vertices from which every vertex of `T` is reachable. -/
private theorem potIn_le {G B : SimpleGraph V} {T R : Finset V}
    (hR : ∀ t ∈ T, ∃ r ∈ R, (G ⊔ B).Reachable r t) :
    potIn G B T ≤ ∑ r ∈ R, wt G B (compSet (G ⊔ B) r) := by
  classical
  unfold potIn
  calc ∑ S ∈ (comps (G ⊔ B)).filter (fun S => ¬ Disjoint S T), wt G B S
      ≤ ∑ S ∈ R.image (compSet (G ⊔ B)), wt G B S := by
        refine sum_le_sum_of_subset fun S hS => ?_
        obtain ⟨hS, hST⟩ := mem_filter.1 hS
        obtain ⟨v, rfl⟩ := mem_comps.1 hS
        obtain ⟨t, htv, htT⟩ := not_disjoint_iff.1 hST
        obtain ⟨r, hr, hrt⟩ := hR t htT
        exact mem_image.2 ⟨r, hr, (compSet_eq_of_reachable
          (hrt.trans (mem_compSet.1 htv).symm))⟩
    _ ≤ ∑ r ∈ R, wt G B (compSet (G ⊔ B) r) := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

/-- A family of distinct component sets meeting `T` contributes at most the potential near `T`. -/
private theorem le_potIn {G B : SimpleGraph V} {T : Finset V} {F : Finset (Finset V)}
    (hF : ∀ S ∈ F, S ∈ comps (G ⊔ B) ∧ ¬ Disjoint S T) :
    ∑ S ∈ F, wt G B S ≤ potIn G B T := by
  classical
  unfold potIn
  exact sum_le_sum_of_subset fun S hS => mem_filter.2 (hF S hS)

private theorem compSet_mem_comps (X : SimpleGraph V) (v : V) : compSet X v ∈ comps X :=
  mem_comps.2 ⟨v, rfl⟩

private theorem compSet_not_disjoint {X : SimpleGraph V} {T : Finset V} {v : V} (hv : v ∈ T) :
    ¬ Disjoint (compSet X v) T :=
  not_disjoint_iff.2 ⟨v, self_mem_compSet X v, hv⟩


/-! ### The four kinds of DCJ, vertex by vertex -/

section Moves

omit [Fintype V]

variable {G : SimpleGraph V}

private theorem genome_unique (hG : IsGenome G) {p q x : V} (hpq : G.Adj p q) (hpx : G.Adj p x) :
    x = q :=
  hG p x q hpx hpq

/-- Deleting the adjacency `pq`. -/
private theorem del_adj {p q x y : V} :
    (G.deleteEdges {s(p, q)}).Adj x y ↔ G.Adj x y ∧ ¬ s(x, y) = s(p, q) := by
  simp [SimpleGraph.deleteEdges_adj]

private theorem del_adj_left (hG : IsGenome G) {p q x : V} (hpq : G.Adj p q) :
    ¬ (G.deleteEdges {s(p, q)}).Adj p x := by
  rw [del_adj]
  rintro ⟨hpx, hne⟩
  exact hne (by rw [genome_unique hG hpq hpx])

private theorem del_adj_right (hG : IsGenome G) {p q x : V} (hpq : G.Adj p q) :
    ¬ (G.deleteEdges {s(p, q)}).Adj q x := by
  rw [del_adj]
  rintro ⟨hqx, hne⟩
  exact hne (by rw [genome_unique hG hpq.symm hqx, Sym2.eq_swap])

private theorem del_adj_of_ne {p q x y : V} (hxp : x ≠ p) (hxq : x ≠ q) :
    (G.deleteEdges {s(p, q)}).Adj x y ↔ G.Adj x y := by
  rw [del_adj]
  refine ⟨And.left, fun h => ⟨h, fun he => ?_⟩⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hxp rfl
  · exact hxq rfl

/-- Adding the adjacency `pq`. -/
private theorem join_adj {p q x y : V} :
    (G ⊔ SimpleGraph.edge p q).Adj x y ↔ G.Adj x y ∨ ((x = p ∧ y = q ∨ x = q ∧ y = p) ∧ x ≠ y) := by
  simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]

private theorem join_adj_left {p q x : V} (hp : ∀ x, ¬ G.Adj p x) (hpq : p ≠ q) :
    (G ⊔ SimpleGraph.edge p q).Adj p x ↔ x = q := by
  rw [join_adj]
  constructor
  · rintro (h | ⟨⟨-, rfl⟩ | ⟨h, -⟩, -⟩)
    · exact absurd h (hp x)
    · rfl
    · exact absurd h hpq
  · rintro rfl
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpq⟩

private theorem join_adj_of_ne {p q x y : V} (hxp : x ≠ p) (hxq : x ≠ q) :
    (G ⊔ SimpleGraph.edge p q).Adj x y ↔ G.Adj x y := by
  rw [join_adj]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩
  · exact hxp rfl
  · exact hxq rfl


private theorem join_adj_right {p q x : V} (hq : ∀ x, ¬ G.Adj q x) (hpq : p ≠ q) :
    (G ⊔ SimpleGraph.edge p q).Adj q x ↔ x = p := by
  rw [SimpleGraph.edge_comm]
  exact join_adj_left hq hpq.symm

/-- Replacing the adjacency `pq` and the telomere `r` by the adjacency `pr`. -/
private theorem rep_ne {p q r : V} (hpq : G.Adj p q) (hr : ∀ x, ¬ G.Adj r x) :
    p ≠ r ∧ q ≠ r :=
  ⟨fun h => hr q (h ▸ hpq), fun h => hr p (h ▸ hpq.symm)⟩

private theorem rep_telomere {p q r : V} (hr : ∀ x, ¬ G.Adj r x) :
    ∀ x, ¬ (G.deleteEdges {s(p, q)}).Adj r x :=
  fun x h => hr x (del_adj.1 h).1

private theorem rep_adj_p (hG : IsGenome G) {p q r x : V} (hpq : G.Adj p q)
    (hr : ∀ x, ¬ G.Adj r x) :
    (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r).Adj p x ↔ x = r :=
  join_adj_left (fun _ => del_adj_left hG hpq) (rep_ne hpq hr).1

private theorem rep_adj_r {p q r x : V} (hpq : G.Adj p q)
    (hr : ∀ x, ¬ G.Adj r x) :
    (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r).Adj r x ↔ x = p :=
  join_adj_right (rep_telomere hr) (rep_ne hpq hr).1

private theorem rep_adj_q (hG : IsGenome G) {p q r x : V} (hpq : G.Adj p q)
    (hr : ∀ x, ¬ G.Adj r x) :
    ¬ (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r).Adj q x := by
  have hqp : q ≠ p := hpq.ne.symm
  rw [join_adj_of_ne hqp (rep_ne hpq hr).2]
  exact del_adj_right hG hpq

private theorem rep_adj_of_ne {p q r x y : V} (hxp : x ≠ p) (hxq : x ≠ q) (hxr : x ≠ r) :
    (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r).Adj x y ↔ G.Adj x y := by
  rw [join_adj_of_ne hxp hxr, del_adj_of_ne hxp hxq]

/-- Replacing the adjacencies `pq` and `rs` by `pr` and `qs`. -/
private theorem swap_eq {p q r s : V} :
    G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s =
      ((G.deleteEdges {s(p, q)}).deleteEdges {s(r, s)} ⊔ SimpleGraph.edge p r) ⊔
        SimpleGraph.edge q s := by
  rw [SimpleGraph.deleteEdges_deleteEdges, Set.insert_eq]

private theorem swap_ne (hG : IsGenome G) {p q r s : V} (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hne : s(p, q) ≠ s(r, s)) : p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact hne (by rw [genome_unique hG hpq hrs])
  · exact hne (by rw [genome_unique hG hpq hrs.symm, Sym2.eq_swap])
  · exact hne (by rw [genome_unique hG hpq.symm hrs, Sym2.eq_swap])
  · exact hne (by rw [genome_unique hG hpq.symm hrs.symm])

private theorem swap_adj_rs {p q r s : V} (hrs : G.Adj r s)
    (hne : s(p, q) ≠ s(r, s)) : (G.deleteEdges {s(p, q)}).Adj r s :=
  del_adj.2 ⟨hrs, fun h => hne h.symm⟩

private theorem swap_genome1 (hG : IsGenome G) {p q : V} : IsGenome (G.deleteEdges {s(p, q)}) :=
  fun v x y hx hy => hG v x y (del_adj.1 hx).1 (del_adj.1 hy).1

private theorem swap_adj_p (hG : IsGenome G) {p q r s x : V} (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hne : s(p, q) ≠ s(r, s)) :
    (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s).Adj p x ↔
      x = r := by
  obtain ⟨hpr, hps, hqr, hqs⟩ := swap_ne hG hpq hrs hne
  rw [swap_eq, join_adj_of_ne hpq.ne hps]
  refine join_adj_left (fun x h => ?_) hpr
  exact del_adj_left hG hpq (del_adj.1 h).1

private theorem swap_adj_r (hG : IsGenome G) {p q r s x : V} (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hne : s(p, q) ≠ s(r, s)) :
    (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s).Adj r x ↔
      x = p := by
  obtain ⟨hpr, hps, hqr, hqs⟩ := swap_ne hG hpq hrs hne
  rw [swap_eq, join_adj_of_ne hqr.symm hrs.ne]
  exact join_adj_right (fun x h => del_adj_left (swap_genome1 hG) (swap_adj_rs hrs hne) h) hpr

private theorem swap_adj_q (hG : IsGenome G) {p q r s x : V} (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hne : s(p, q) ≠ s(r, s)) :
    (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s).Adj q x ↔
      x = s := by
  obtain ⟨hpr, hps, hqr, hqs⟩ := swap_ne hG hpq hrs hne
  rw [swap_eq]
  refine join_adj_left (fun x h => ?_) hqs
  rw [join_adj_of_ne hpq.ne.symm hqr] at h
  exact del_adj_right hG hpq (del_adj.1 h).1

private theorem swap_adj_s (hG : IsGenome G) {p q r s x : V} (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hne : s(p, q) ≠ s(r, s)) :
    (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s).Adj s x ↔
      x = q := by
  obtain ⟨hpr, hps, hqr, hqs⟩ := swap_ne hG hpq hrs hne
  rw [swap_eq]
  refine join_adj_right (fun x h => ?_) hqs
  rw [join_adj_of_ne hps.symm hrs.ne.symm] at h
  exact del_adj_right (swap_genome1 hG) (swap_adj_rs hrs hne) h

private theorem swap_adj_of_ne {p q r s x y : V} (hxp : x ≠ p) (hxq : x ≠ q) (hxr : x ≠ r)
    (hxs : x ≠ s) :
    (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s).Adj x y ↔
      G.Adj x y := by
  rw [swap_eq, join_adj_of_ne hxq hxs, join_adj_of_ne hxp hxr, del_adj_of_ne hxr hxs,
    del_adj_of_ne hxp hxq]

end Moves


/-! ### One DCJ raises the potential by at most `2` -/

omit [Fintype V] in
private theorem wt_le_one_of_not_cyc {G B : SimpleGraph V} {S : Finset V} (h : ¬ Cyc G B S) :
    wt G B S ≤ 1 := by
  unfold wt
  split_ifs <;> omega

omit [Fintype V] in
private theorem sup_agree {G H B : SimpleGraph V} {T : Finset V}
    (hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y) :
    ∀ x ∉ T, ∀ y, (G ⊔ B).Adj x y → (H ⊔ B).Adj x y := by
  intro x hx y h
  rw [SimpleGraph.sup_adj] at h ⊢
  exact h.imp (hGH x hx y).1 id

omit [Fintype V] in
private theorem genome_of_local {G H : SimpleGraph V} {T : Finset V} (hG : IsGenome G)
    (hout : ∀ v ∉ T, ∀ x, H.Adj v x → G.Adj v x)
    (hin : ∀ v ∈ T, ∃ u, ∀ x, H.Adj v x → x = u) : IsGenome H := by
  intro v x y hx hy
  by_cases hv : v ∈ T
  · obtain ⟨u, hu⟩ := hin v hv
    rw [hu x hx, hu y hy]
  · exact hG v x y (hout v hv x hx) (hout v hv y hy)

/-- The parity of the potential turns a bound `+3` near `T` into `+2` overall. -/
private theorem pot_le_of_local {G H B : SimpleGraph V} {T : Finset V}
    (hG : IsGenome G) (hH : IsGenome H) (hV : Even (Fintype.card V))
    (hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y) (h : potIn H B T ≤ potIn G B T + 3) :
    pot H B ≤ pot G B + 2 := by
  have h1 := pot_split G B T
  have h2 := pot_split H B T
  have h3 := potOut_congr (B := B) hGH
  obtain ⟨a, ha⟩ := pot_even (B := B) hG hV
  obtain ⟨b, hb⟩ := pot_even (B := B) hH hV
  omega

omit [Fintype V] in
private theorem reach_of_adj {X B : SimpleGraph V} {u v : V} (h : X.Adj u v) :
    (X ⊔ B).Reachable u v :=
  ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl h)).reachable

/-- **One DCJ raises `2C + I` by at most `2`**, and keeps a genome a genome. -/
private theorem pot_dcj_le {G H B : SimpleGraph V} (hG : IsGenome G)
    (hV : Even (Fintype.card V)) (h : IsDCJ G H) : IsGenome H ∧ pot H B ≤ pot G B + 2 := by
  classical
  rcases h with ⟨p, q, hpq, rfl⟩ | ⟨p, q, hpq, hp, hq, rfl⟩ | ⟨p, q, r, hpq, hr, rfl⟩ |
    ⟨p, q, r, s, hpq, hrs, hne, rfl⟩
  · -- deleting `pq`
    have hGH : ∀ x ∉ ({p, q} : Finset V), ∀ y,
        G.Adj x y ↔ (G.deleteEdges {s(p, q)}).Adj x y := by
      intro x hx y
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact (del_adj_of_ne hx.1 hx.2).symm
    have hH : IsGenome (G.deleteEdges {s(p, q)}) := swap_genome1 hG
    refine ⟨hH, pot_le_of_local hG hH hV hGH ?_⟩
    have hle := potIn_le (G := G.deleteEdges {s(p, q)}) (B := B) (T := {p, q}) (R := {p, q})
      (fun t ht => ⟨t, ht, SimpleGraph.Reachable.refl t⟩)
    rw [sum_pair hpq.ne] at hle
    have h1 := wt_le_one (B := B) (self_mem_compSet (G.deleteEdges {s(p, q)} ⊔ B) p)
      (fun w => del_adj_left hG hpq (x := w))
    have h2 := wt_le_one (B := B) (self_mem_compSet (G.deleteEdges {s(p, q)} ⊔ B) q)
      (fun w => del_adj_right hG hpq (x := w))
    omega
  · -- joining the telomeres `p` and `q`
    have hGH : ∀ x ∉ ({p, q} : Finset V), ∀ y,
        G.Adj x y ↔ (G ⊔ SimpleGraph.edge p q).Adj x y := by
      intro x hx y
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact (join_adj_of_ne hx.1 hx.2).symm
    have hH : IsGenome (G ⊔ SimpleGraph.edge p q) := by
      refine genome_of_local hG (T := {p, q}) (fun v hv x h => (hGH v hv x).2 h) ?_
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv
      · exact ⟨q, fun x h => by rw [hv] at h; exact (join_adj_left hp hpq).1 h⟩
      · exact ⟨p, fun x h => by rw [hv] at h; exact (join_adj_right hq hpq).1 h⟩
    refine ⟨hH, pot_le_of_local hG hH hV hGH ?_⟩
    have hle := potIn_le (G := G ⊔ SimpleGraph.edge p q) (B := B) (T := {p, q}) (R := {p})
      (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht
        · rw [ht]; exact ⟨p, mem_singleton_self p, SimpleGraph.Reachable.refl p⟩
        · rw [ht]; exact ⟨p, mem_singleton_self p, reach_of_adj ((join_adj_left hp hpq).2 rfl)⟩)
    rw [sum_singleton] at hle
    have := wt_le_two (G ⊔ SimpleGraph.edge p q) B (compSet (G ⊔ SimpleGraph.edge p q ⊔ B) p)
    omega
  · -- replacing `pq` and the telomere `r` by `pr`
    obtain ⟨hpr, hqr⟩ := rep_ne hpq hr
    have hGH : ∀ x ∉ ({p, q, r} : Finset V), ∀ y,
        G.Adj x y ↔ (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r).Adj x y := by
      intro x hx y
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact (rep_adj_of_ne hx.1 hx.2.1 hx.2.2).symm
    have hH : IsGenome (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r) := by
      refine genome_of_local hG (T := {p, q, r}) (fun v hv x h => (hGH v hv x).2 h) ?_
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv
      · exact ⟨r, fun x h => by rw [hv] at h; exact (rep_adj_p hG hpq hr).1 h⟩
      · exact ⟨v, fun x h => by rw [hv] at h; exact absurd h (rep_adj_q hG hpq hr)⟩
      · exact ⟨p, fun x h => by rw [hv] at h; exact (rep_adj_r hpq hr).1 h⟩
    refine ⟨hH, pot_le_of_local hG hH hV hGH ?_⟩
    have hle := potIn_le (G := G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r) (B := B)
      (T := {p, q, r}) (R := {p, q})
      (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht
        · rw [ht]; exact ⟨p, by simp, SimpleGraph.Reachable.refl p⟩
        · rw [ht]; exact ⟨q, by simp, SimpleGraph.Reachable.refl q⟩
        · rw [ht]; exact ⟨p, by simp, reach_of_adj ((rep_adj_p hG hpq hr).2 rfl)⟩)
    rw [sum_pair hpq.ne] at hle
    have h1 := wt_le_two (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r) B
      (compSet (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r ⊔ B) p)
    have h2 := wt_le_one (B := B)
      (self_mem_compSet (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r ⊔ B) q)
      (fun w => rep_adj_q hG hpq hr (x := w))
    omega
  · -- replacing `pq` and `rs` by `pr` and `qs`
    obtain ⟨hpr, hps, hqr, hqs⟩ := swap_ne hG hpq hrs hne
    set H := G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s
      with hHdef
    have hGH : ∀ x ∉ ({p, q, r, s} : Finset V), ∀ y, G.Adj x y ↔ H.Adj x y := by
      intro x hx y
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact (swap_adj_of_ne hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).symm
    have hH : IsGenome H := by
      refine genome_of_local hG (T := {p, q, r, s}) (fun v hv x h => (hGH v hv x).2 h) ?_
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv | hv
      · exact ⟨r, fun x h => by rw [hv] at h; exact (swap_adj_p hG hpq hrs hne).1 h⟩
      · exact ⟨s, fun x h => by rw [hv] at h; exact (swap_adj_q hG hpq hrs hne).1 h⟩
      · exact ⟨p, fun x h => by rw [hv] at h; exact (swap_adj_r hG hpq hrs hne).1 h⟩
      · exact ⟨q, fun x h => by rw [hv] at h; exact (swap_adj_s hG hpq hrs hne).1 h⟩
    refine ⟨hH, pot_le_of_local hG hH hV hGH ?_⟩
    have hpr' : H.Adj p r := (swap_adj_p hG hpq hrs hne).2 rfl
    have hqs' : H.Adj q s := (swap_adj_q hG hpq hrs hne).2 rfl
    have hle := potIn_le (G := H) (B := B) (T := {p, q, r, s}) (R := {p, q})
      (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht | ht
        · rw [ht]; exact ⟨p, by simp, SimpleGraph.Reachable.refl p⟩
        · rw [ht]; exact ⟨q, by simp, SimpleGraph.Reachable.refl q⟩
        · rw [ht]; exact ⟨p, by simp, reach_of_adj hpr'⟩
        · rw [ht]; exact ⟨q, by simp, reach_of_adj hqs'⟩)
    rw [sum_pair hpq.ne] at hle
    by_cases hc : Cyc H B (compSet (H ⊔ B) p) ∧ Cyc H B (compSet (H ⊔ B) q)
    · -- two cycles after the move: the component of `p` before it is a cycle too
      have hsame : ∀ v, (∃ w, G.Adj v w) ↔ ∃ w, H.Adj v w := by
        intro v
        by_cases hv : v ∈ ({p, q, r, s} : Finset V)
        · simp only [mem_insert, mem_singleton] at hv
          rcases hv with hv | hv | hv | hv <;> subst v
          · exact ⟨fun _ => ⟨r, hpr'⟩, fun _ => ⟨q, hpq⟩⟩
          · exact ⟨fun _ => ⟨s, hqs'⟩, fun _ => ⟨p, hpq.symm⟩⟩
          · exact ⟨fun _ => ⟨p, hpr'.symm⟩, fun _ => ⟨s, hrs⟩⟩
          · exact ⟨fun _ => ⟨q, hqs'.symm⟩, fun _ => ⟨r, hrs.symm⟩⟩
        · exact ⟨fun ⟨w, hw⟩ => ⟨w, (hGH v hv w).1 hw⟩, fun ⟨w, hw⟩ => ⟨w, (hGH v hv w).2 hw⟩⟩
      have hcycG : Cyc G B (compSet (G ⊔ B) p) := by
        intro v hv
        obtain ⟨wlk⟩ := (mem_compSet.1 hv).symm
        obtain ⟨t, ht, hvt⟩ := reach_T (sup_agree (B := B) hGH) wlk (by simp)
        have hv' : v ∈ compSet (H ⊔ B) p ∨ v ∈ compSet (H ⊔ B) q := by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with ht | ht | ht | ht <;> subst t
          · exact Or.inl (mem_compSet.2 hvt.symm)
          · exact Or.inr (mem_compSet.2 hvt.symm)
          · exact Or.inl (mem_compSet.2 ((reach_of_adj hpr').trans hvt.symm))
          · exact Or.inr (mem_compSet.2 ((reach_of_adj hqs').trans hvt.symm))
        have hHv : (∃ w, H.Adj v w) ∧ ∃ w, B.Adj v w := by
          rcases hv' with hv' | hv'
          · exact hc.1 v hv'
          · exact hc.2 v hv'
        exact ⟨(hsame v).2 hHv.1, hHv.2⟩
      have hG2 : 2 ≤ potIn G B {p, q, r, s} := by
        have := le_potIn (G := G) (B := B) (T := {p, q, r, s}) (F := {compSet (G ⊔ B) p})
          (fun S hS => by
            rw [mem_singleton] at hS
            subst hS
            exact ⟨compSet_mem_comps _ p, compSet_not_disjoint (by simp)⟩)
        rw [sum_singleton, wt_of_cyc hcycG] at this
        exact this
      have h1 := wt_le_two H B (compSet (H ⊔ B) p)
      have h2 := wt_le_two H B (compSet (H ⊔ B) q)
      omega
    · rw [not_and_or] at hc
      rcases hc with hc | hc
      · have h1 := wt_le_one_of_not_cyc hc
        have h2 := wt_le_two H B (compSet (H ⊔ B) q)
        omega
      · have h1 := wt_le_two H B (compSet (H ⊔ B) p)
        have h2 := wt_le_one_of_not_cyc hc
        omega


/-! ### Some DCJ raises the potential by `2` -/

private theorem pot_ge_of_local {G H B : SimpleGraph V} {T : Finset V}
    (hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y) (h : potIn G B T + 2 ≤ potIn H B T) :
    pot G B + 2 ≤ pot H B := by
  have h1 := pot_split G B T
  have h2 := pot_split H B T
  have h3 := potOut_congr (B := B) hGH
  omega

omit [Fintype V] in
private theorem sup_agree' {G H B : SimpleGraph V} {T : Finset V}
    (hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y) :
    ∀ x ∉ T, ∀ y, (H ⊔ B).Adj x y → (G ⊔ B).Adj x y :=
  sup_agree fun x hx y => (hGH x hx y).symm

/-- When all of `T` lies in one component of `G ⊔ B`, that component is the union of the
components of `H ⊔ B` through `b` and `c`, if these two contain `T`. -/
private theorem compSet_split [DecidableEq V] {G H B : SimpleGraph V} {T : Finset V}
    (hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y) {a b c : V} (hb : b ∈ T) (hc : c ∈ T)
    (hT : ∀ t ∈ T, t ∈ compSet (G ⊔ B) a)
    (hTH : ∀ t ∈ T, t ∈ compSet (H ⊔ B) b ∨ t ∈ compSet (H ⊔ B) c) :
    compSet (G ⊔ B) a = compSet (H ⊔ B) b ∪ compSet (H ⊔ B) c := by
  ext v
  rw [mem_union]
  constructor
  · intro hv
    obtain ⟨wlk⟩ := (mem_compSet.1 hv).symm.trans (mem_compSet.1 (hT b hb))
    obtain ⟨t, ht, hvt⟩ := reach_T (sup_agree (B := B) hGH) wlk hb
    rcases hTH t ht with h | h
    · exact Or.inl (mem_compSet.2 ((mem_compSet.1 h).trans hvt.symm))
    · exact Or.inr (mem_compSet.2 ((mem_compSet.1 h).trans hvt.symm))
  · rintro (h | h)
    · obtain ⟨wlk⟩ := (mem_compSet.1 h).symm
      obtain ⟨t, ht, hvt⟩ := reach_T (sup_agree' (B := B) hGH) wlk hb
      exact mem_compSet.2 ((mem_compSet.1 (hT t ht)).trans hvt.symm)
    · obtain ⟨wlk⟩ := (mem_compSet.1 h).symm
      obtain ⟨t, ht, hvt⟩ := reach_T (sup_agree' (B := B) hGH) wlk hc
      exact mem_compSet.2 ((mem_compSet.1 (hT t ht)).trans hvt.symm)

/-- The two components after creating the adjacency `pq` of `B`: if `{p, q}` is a component of
`H ⊔ B` that is a cycle, and the rest `K''` of the old component `K` keeps its parity and is a
cycle when `K` is one and a path when `K` is one, the potential near `T` rises by `2`. -/
private theorem potIn_gain [DecidableEq V] {G H B : SimpleGraph V} {T : Finset V}
    {p q p' : V} (hpq : p ≠ q) (hpT : p ∈ T) (hp'T : p' ∈ T)
    (hP : compSet (H ⊔ B) p = {p, q}) (hPc : Cyc H B {p, q}) (hp'P : p' ∉ ({p, q} : Finset V))
    (hT : ∀ t ∈ T, (G ⊔ B).Reachable p t)
    (hsplit : compSet (G ⊔ B) p = {p, q} ∪ compSet (H ⊔ B) p')
    (hcyc : Cyc G B (compSet (G ⊔ B) p) → Cyc H B (compSet (H ⊔ B) p'))
    (hpath : ¬ Cyc G B (compSet (G ⊔ B) p) → ¬ Cyc H B (compSet (H ⊔ B) p')) :
    potIn G B T + 2 ≤ potIn H B T := by
  have hG : potIn G B T ≤ wt G B (compSet (G ⊔ B) p) := by
    have := potIn_le (G := G) (B := B) (T := T) (R := {p})
      (fun t ht => ⟨p, mem_singleton_self p, hT t ht⟩)
    rwa [sum_singleton] at this
  have hne : compSet (H ⊔ B) p ≠ compSet (H ⊔ B) p' := by
    intro h
    exact hp'P (hP ▸ h ▸ self_mem_compSet _ p')
  have hH : wt H B (compSet (H ⊔ B) p) + wt H B (compSet (H ⊔ B) p') ≤ potIn H B T := by
    have := le_potIn (G := H) (B := B) (T := T)
      (F := {compSet (H ⊔ B) p, compSet (H ⊔ B) p'})
      (fun S hS => by
        rcases mem_insert.1 hS with rfl | hS
        · exact ⟨compSet_mem_comps _ p, compSet_not_disjoint hpT⟩
        · rw [mem_singleton] at hS
          subst hS
          exact ⟨compSet_mem_comps _ p', compSet_not_disjoint hp'T⟩)
    rwa [sum_pair hne] at this
  have hdisj : Disjoint ({p, q} : Finset V) (compSet (H ⊔ B) p') := by
    rcases compSet_disjoint_or_eq (H ⊔ B) p p' with h | h
    · exact absurd h hne
    · rwa [hP] at h
  have hcard : (compSet (G ⊔ B) p).card = 2 + (compSet (H ⊔ B) p').card := by
    rw [hsplit, card_union_of_disjoint hdisj, card_pair hpq]
  rw [hP, wt_of_cyc hPc] at hH
  by_cases hc : Cyc G B (compSet (G ⊔ B) p)
  · rw [wt_of_cyc hc] at hG
    rw [wt_of_cyc (hcyc hc)] at hH
    omega
  · have hc' := hpath hc
    by_cases ho : Odd (compSet (G ⊔ B) p).card
    · rw [wt_of_not_cyc hc ho] at hG
      have ho' : Odd (compSet (H ⊔ B) p').card := by
        rw [hcard] at ho
        rcases ho with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      rw [wt_of_not_cyc hc' ho'] at hH
      omega
    · have : wt G B (compSet (G ⊔ B) p) = 0 := by simp [wt, hc, ho]
      omega


/-- Cutting an adjacency `pq` of `G` whose extremities are telomeres of `B` makes two shared
telomeres. -/
private theorem gain_cut {G B : SimpleGraph V} (hG : IsGenome G) {p q : V} (hpq : G.Adj p q)
    (hpB : ∀ x, ¬ B.Adj p x) (hqB : ∀ x, ¬ B.Adj q x) :
    pot G B + 2 ≤ pot (G.deleteEdges {s(p, q)}) B := by
  classical
  set H := G.deleteEdges {s(p, q)}
  have hGH : ∀ x ∉ ({p, q} : Finset V), ∀ y, G.Adj x y ↔ H.Adj x y := by
    intro x hx y
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact (del_adj_of_ne hx.1 hx.2).symm
  refine pot_ge_of_local hGH ?_
  have hK : compSet (G ⊔ B) p = {p, q} := by
    refine compSet_eq_pair ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hpq)) ?_ ?_
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact genome_unique hG hpq hy
      · exact absurd hy (hpB y)
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact genome_unique hG hpq.symm hy
      · exact absurd hy (hqB y)
  have hG0 : potIn G B {p, q} ≤ 0 := by
    have := potIn_le (G := G) (B := B) (T := {p, q}) (R := {p}) (by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht | ht <;> rw [ht]
      · exact ⟨p, mem_singleton_self p, SimpleGraph.Reachable.refl p⟩
      · exact ⟨p, mem_singleton_self p, reach_of_adj hpq⟩)
    rw [sum_singleton, hK] at this
    have hc : ¬ Cyc G B {p, q} := fun h => by
      obtain ⟨w, hw⟩ := (h p (by simp)).2
      exact hpB w hw
    have hw : wt G B {p, q} = 0 := by
      simp [wt, hc, card_pair hpq.ne]
    omega
  have hiso : ∀ v, v = p ∨ v = q → compSet (H ⊔ B) v = {v} := by
    intro v hv
    refine compSet_eq_singleton fun y hy => ?_
    rcases hv with rfl | rfl
    · rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact del_adj_left hG hpq hy
      · exact hpB y hy
    · rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact del_adj_right hG hpq hy
      · exact hqB y hy
  have hone : ∀ v, v = p ∨ v = q → wt H B {v} = 1 := by
    intro v hv
    refine wt_of_not_cyc (fun h => ?_) (by simp)
    obtain ⟨w, hw⟩ := (h v (mem_singleton_self v)).2
    rcases hv with rfl | rfl
    · exact hpB w hw
    · exact hqB w hw
  have hne : compSet (H ⊔ B) p ≠ compSet (H ⊔ B) q := by
    rw [hiso p (Or.inl rfl), hiso q (Or.inr rfl)]
    simpa using hpq.ne
  have := le_potIn (G := H) (B := B) (T := {p, q})
    (F := {compSet (H ⊔ B) p, compSet (H ⊔ B) q})
    (fun S hS => by
      rcases mem_insert.1 hS with rfl | hS
      · exact ⟨compSet_mem_comps _ p, compSet_not_disjoint (by simp)⟩
      · rw [mem_singleton] at hS
        subst hS
        exact ⟨compSet_mem_comps _ q, compSet_not_disjoint (by simp)⟩)
  rw [sum_pair hne, hiso p (Or.inl rfl), hiso q (Or.inr rfl), hone p (Or.inl rfl),
    hone q (Or.inr rfl)] at this
  omega

/-- Joining two telomeres `p`, `q` of `G` that form an adjacency of `B` makes a `2`-cycle. -/
private theorem gain_join {G B : SimpleGraph V} (hB : IsGenome B) {p q : V} (hpqB : B.Adj p q)
    (hp : ∀ x, ¬ G.Adj p x) (hq : ∀ x, ¬ G.Adj q x) :
    pot G B + 2 ≤ pot (G ⊔ SimpleGraph.edge p q) B := by
  classical
  have hpq : p ≠ q := hpqB.ne
  set H := G ⊔ SimpleGraph.edge p q
  have hGH : ∀ x ∉ ({p, q} : Finset V), ∀ y, G.Adj x y ↔ H.Adj x y := by
    intro x hx y
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact (join_adj_of_ne hx.1 hx.2).symm
  refine pot_ge_of_local hGH ?_
  have hK : compSet (G ⊔ B) p = {p, q} := by
    refine compSet_eq_pair ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)) ?_ ?_
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact absurd hy (hp y)
      · exact genome_unique hB hpqB hy
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact absurd hy (hq y)
      · exact genome_unique hB hpqB.symm hy
  have hG0 : potIn G B {p, q} ≤ 0 := by
    have := potIn_le (G := G) (B := B) (T := {p, q}) (R := {p}) (by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht | ht <;> rw [ht]
      · exact ⟨p, mem_singleton_self p, SimpleGraph.Reachable.refl p⟩
      · exact ⟨p, mem_singleton_self p,
          ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)).reachable⟩)
    rw [sum_singleton, hK] at this
    have hc : ¬ Cyc G B {p, q} := fun h => by
      obtain ⟨w, hw⟩ := (h p (by simp)).1
      exact hp w hw
    have hw : wt G B {p, q} = 0 := by
      simp [wt, hc, card_pair hpq]
    omega
  have hP : compSet (H ⊔ B) p = {p, q} := by
    refine compSet_eq_pair ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)) ?_ ?_
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact (join_adj_left hp hpq).1 hy
      · exact genome_unique hB hpqB hy
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact (join_adj_right hq hpq).1 hy
      · exact genome_unique hB hpqB.symm hy
  have hPc : Cyc H B {p, q} := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨⟨q, (join_adj_left hp hpq).2 rfl⟩, ⟨q, hpqB⟩⟩
    · rw [mem_singleton] at hv
      subst hv
      exact ⟨⟨p, (join_adj_right hq hpq).2 rfl⟩, ⟨p, hpqB.symm⟩⟩
  have := le_potIn (G := H) (B := B) (T := {p, q}) (F := {compSet (H ⊔ B) p})
    (fun S hS => by
      rw [mem_singleton] at hS
      subst hS
      exact ⟨compSet_mem_comps _ p, compSet_not_disjoint (by simp)⟩)
  rw [sum_singleton, hP, wt_of_cyc hPc] at this
  omega


/-- Creating the adjacency `pq` of `B` from the adjacency `pp'` and the telomere `q` of `G`. -/
private theorem gain_rep {G B : SimpleGraph V} (hG : IsGenome G) (hB : IsGenome B) {p q p' : V}
    (hpqB : B.Adj p q) (hpp' : G.Adj p p') (hq : ∀ x, ¬ G.Adj q x) :
    pot G B + 2 ≤ pot (G.deleteEdges {s(p, p')} ⊔ SimpleGraph.edge p q) B := by
  classical
  have hpq : p ≠ q := hpqB.ne
  obtain ⟨-, hp'q⟩ := rep_ne hpp' hq
  set H := G.deleteEdges {s(p, p')} ⊔ SimpleGraph.edge p q
  set T : Finset V := {p, p', q}
  have hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y := by
    intro x hx y
    simp only [T, mem_insert, mem_singleton, not_or] at hx
    exact (rep_adj_of_ne hx.1 hx.2.1 hx.2.2).symm
  refine pot_ge_of_local hGH ?_
  have hHp : ∀ x, H.Adj p x ↔ x = q := fun x => rep_adj_p hG hpp' hq
  have hHq : ∀ x, H.Adj q x ↔ x = p := fun x => rep_adj_r hpp' hq
  have hHp' : ∀ x, ¬ H.Adj p' x := fun x => rep_adj_q hG hpp' hq
  have hP : compSet (H ⊔ B) p = {p, q} := by
    refine compSet_eq_pair ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)) ?_ ?_
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact (hHp y).1 hy
      · exact genome_unique hB hpqB hy
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact (hHq y).1 hy
      · exact genome_unique hB hpqB.symm hy
  have hPc : Cyc H B {p, q} := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨⟨q, (hHp q).2 rfl⟩, ⟨q, hpqB⟩⟩
    · rw [mem_singleton] at hv
      subst hv
      exact ⟨⟨p, (hHq p).2 rfl⟩, ⟨p, hpqB.symm⟩⟩
  have hp'P : p' ∉ ({p, q} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hpp'.ne.symm, hp'q⟩
  have hT : ∀ t ∈ T, (G ⊔ B).Reachable p t := by
    intro t ht
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with ht | ht | ht <;> rw [ht] <;>
      first
      | exact reach_of_adj hpp'
      | exact ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)).reachable
  have hsplit : compSet (G ⊔ B) p = {p, q} ∪ compSet (H ⊔ B) p' := by
    rw [← hP]
    refine compSet_split hGH (by simp [T]) (by simp [T]) (fun t ht => mem_compSet.2 (hT t ht)) ?_
    intro t ht
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with ht | ht | ht <;> rw [ht]
    · exact Or.inl (self_mem_compSet _ p)
    · exact Or.inr (self_mem_compSet _ p')
    · exact Or.inl (hP ▸ by simp)
  refine potIn_gain hpq (by simp [T]) (by simp [T]) hP hPc hp'P hT hsplit ?_ ?_
  · intro hc
    obtain ⟨w, hw⟩ := (hc q (mem_compSet.2 (hT q (by simp [T])))).1
    exact absurd hw (hq w)
  · intro _ hc
    obtain ⟨w, hw⟩ := (hc p' (self_mem_compSet _ p')).1
    exact hHp' w hw

/-- Creating the adjacency `pq` of `B` from the adjacencies `pp'` and `qq'` of `G`. -/
private theorem gain_swap {G B : SimpleGraph V} (hG : IsGenome G) (hB : IsGenome B)
    {p q p' q' : V} (hpqB : B.Adj p q) (hpqG : ¬ G.Adj p q) (hpp' : G.Adj p p')
    (hqq' : G.Adj q q') :
    s(p, p') ≠ s(q, q') ∧
    pot G B + 2 ≤ pot (G.deleteEdges {s(p, p'), s(q, q')} ⊔ SimpleGraph.edge p q ⊔
      SimpleGraph.edge p' q') B := by
  classical
  have hpq : p ≠ q := hpqB.ne
  have hne : s(p, p') ≠ s(q, q') := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hpq h1
    · exact hpqG (h1 ▸ h2 ▸ hqq'.symm)
  refine ⟨hne, ?_⟩
  obtain ⟨-, hpq', hp'q, hp'q'⟩ := swap_ne hG hpp' hqq' hne
  set H := G.deleteEdges {s(p, p'), s(q, q')} ⊔ SimpleGraph.edge p q ⊔ SimpleGraph.edge p' q'
  set T : Finset V := {p, p', q, q'}
  have hGH : ∀ x ∉ T, ∀ y, G.Adj x y ↔ H.Adj x y := by
    intro x hx y
    simp only [T, mem_insert, mem_singleton, not_or] at hx
    exact (swap_adj_of_ne hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).symm
  refine pot_ge_of_local hGH ?_
  have hHp : ∀ x, H.Adj p x ↔ x = q := fun x => swap_adj_p hG hpp' hqq' hne
  have hHq : ∀ x, H.Adj q x ↔ x = p := fun x => swap_adj_r hG hpp' hqq' hne
  have hHp' : ∀ x, H.Adj p' x ↔ x = q' := fun x => swap_adj_q hG hpp' hqq' hne
  have hHq' : ∀ x, H.Adj q' x ↔ x = p' := fun x => swap_adj_s hG hpp' hqq' hne
  have hsame : ∀ v, (∃ w, G.Adj v w) ↔ ∃ w, H.Adj v w := by
    intro v
    by_cases hv : v ∈ T
    · simp only [T, mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv | hv <;> subst v
      · exact ⟨fun _ => ⟨q, (hHp q).2 rfl⟩, fun _ => ⟨p', hpp'⟩⟩
      · exact ⟨fun _ => ⟨q', (hHp' q').2 rfl⟩, fun _ => ⟨p, hpp'.symm⟩⟩
      · exact ⟨fun _ => ⟨p, (hHq p).2 rfl⟩, fun _ => ⟨q', hqq'⟩⟩
      · exact ⟨fun _ => ⟨p', (hHq' p').2 rfl⟩, fun _ => ⟨q, hqq'.symm⟩⟩
    · exact ⟨fun ⟨w, hw⟩ => ⟨w, (hGH v hv w).1 hw⟩, fun ⟨w, hw⟩ => ⟨w, (hGH v hv w).2 hw⟩⟩
  have hP : compSet (H ⊔ B) p = {p, q} := by
    refine compSet_eq_pair ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)) ?_ ?_
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact (hHp y).1 hy
      · exact genome_unique hB hpqB hy
    · intro y hy
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hy with hy | hy
      · exact (hHq y).1 hy
      · exact genome_unique hB hpqB.symm hy
  have hPc : Cyc H B {p, q} := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨⟨q, (hHp q).2 rfl⟩, ⟨q, hpqB⟩⟩
    · rw [mem_singleton] at hv
      subst hv
      exact ⟨⟨p, (hHq p).2 rfl⟩, ⟨p, hpqB.symm⟩⟩
  have hp'P : p' ∉ ({p, q} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hpp'.ne.symm, hp'q⟩
  have hT : ∀ t ∈ T, (G ⊔ B).Reachable p t := by
    have hBq : (G ⊔ B).Reachable p q :=
      ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr hpqB)).reachable
    intro t ht
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with ht | ht | ht | ht <;> rw [ht] <;>
      first
      | exact reach_of_adj hpp'
      | exact hBq
      | exact hBq.trans (reach_of_adj hqq')
  have hsplit : compSet (G ⊔ B) p = {p, q} ∪ compSet (H ⊔ B) p' := by
    rw [← hP]
    refine compSet_split hGH (by simp [T]) (by simp [T]) (fun t ht => mem_compSet.2 (hT t ht)) ?_
    intro t ht
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with ht | ht | ht | ht <;> rw [ht]
    · exact Or.inl (self_mem_compSet _ p)
    · exact Or.inr (self_mem_compSet _ p')
    · exact Or.inl (hP ▸ by simp)
    · exact Or.inr (mem_compSet.2 (reach_of_adj ((hHp' q').2 rfl)))
  have hsub : compSet (H ⊔ B) p' ⊆ compSet (G ⊔ B) p := by
    rw [hsplit]; exact subset_union_right
  refine potIn_gain hpq (by simp [T]) (by simp [T]) hP hPc hp'P hT hsplit ?_ ?_
  · intro hc v hv
    obtain ⟨hGv, hBv⟩ := hc v (hsub hv)
    exact ⟨(hsame v).1 hGv, hBv⟩
  · intro hc hc'
    refine hc fun v hv => ?_
    rw [hsplit] at hv
    rcases mem_union.1 hv with hv | hv
    · rcases mem_insert.1 hv with rfl | hv
      · exact ⟨⟨p', hpp'⟩, ⟨q, hpqB⟩⟩
      · rw [mem_singleton] at hv
        subst hv
        exact ⟨⟨q', hqq'⟩, ⟨p, hpqB.symm⟩⟩
    · obtain ⟨hHv, hBv⟩ := hc' v hv
      exact ⟨(hsame v).2 hHv, hBv⟩

/-- **If `G ≠ B`, some DCJ raises `2C + I` by `2`.** -/
private theorem exists_dcj_gain {G B : SimpleGraph V} (hG : IsGenome G) (hB : IsGenome B)
    (hne : G ≠ B) : ∃ H, IsDCJ G H ∧ pot G B + 2 ≤ pot H B := by
  classical
  by_cases hBG : ∃ p q, B.Adj p q ∧ ¬ G.Adj p q
  · obtain ⟨p, q, hpqB, hpqG⟩ := hBG
    by_cases hp : ∃ p', G.Adj p p'
    · obtain ⟨p', hpp'⟩ := hp
      by_cases hq : ∃ q', G.Adj q q'
      · obtain ⟨q', hqq'⟩ := hq
        obtain ⟨hne', hgain⟩ := gain_swap hG hB hpqB hpqG hpp' hqq'
        exact ⟨_, Or.inr (Or.inr (Or.inr ⟨p, p', q, q', hpp', hqq', hne', rfl⟩)), hgain⟩
      · push Not at hq
        exact ⟨_, Or.inr (Or.inr (Or.inl ⟨p, p', q, hpp', hq, rfl⟩)), gain_rep hG hB hpqB hpp' hq⟩
    · push Not at hp
      by_cases hq : ∃ q', G.Adj q q'
      · obtain ⟨q', hqq'⟩ := hq
        exact ⟨_, Or.inr (Or.inr (Or.inl ⟨q, q', p, hqq', hp, rfl⟩)),
          gain_rep hG hB hpqB.symm hqq' hp⟩
      · push Not at hq
        exact ⟨_, Or.inr (Or.inl ⟨p, q, hpqB.ne, hp, hq, rfl⟩), gain_join hB hpqB hp hq⟩
  · push Not at hBG
    obtain ⟨p, q, hpqG, hpqB⟩ : ∃ p q, G.Adj p q ∧ ¬ B.Adj p q := by
      by_contra hcon
      push Not at hcon
      exact hne (SimpleGraph.ext (funext fun x => funext fun y =>
        propext ⟨hcon x y, hBG x y⟩))
    have hpB : ∀ x, ¬ B.Adj p x := fun x hx =>
      hpqB (genome_unique hG hpqG (hBG p x hx) ▸ hx)
    have hqB : ∀ x, ¬ B.Adj q x := fun x hx =>
      hpqB (genome_unique hG hpqG.symm (hBG q x hx) ▸ hx.symm)
    exact ⟨_, Or.inl ⟨p, q, hpqG, rfl⟩, gain_cut hG hpqG hpB hqB⟩


/-! ### The potential of a genome against itself, and along chains of DCJs -/

/-- Against itself, a genome has potential `2N`: each adjacency is a `2`-cycle and each telomere
an odd path of one extremity. -/
private theorem pot_self {B : SimpleGraph V} (hB : IsGenome B) : pot B B = Fintype.card V := by
  classical
  rw [← sum_card_comps (B ⊔ B)]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨v, rfl⟩ := mem_comps.1 hS
  have hBB : ∀ x y, (B ⊔ B).Adj x y ↔ B.Adj x y := fun x y => by simp
  by_cases hv : ∃ w, B.Adj v w
  · obtain ⟨w, hw⟩ := hv
    have hS : compSet (B ⊔ B) v = {v, w} := compSet_eq_pair ((hBB v w).2 hw)
      (fun y hy => genome_unique hB hw ((hBB v y).1 hy))
      (fun y hy => genome_unique hB hw.symm ((hBB w y).1 hy))
    have hc : Cyc B B {v, w} := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨⟨w, hw⟩, ⟨w, hw⟩⟩
      · rw [mem_singleton] at hx
        subst hx
        exact ⟨⟨v, hw.symm⟩, ⟨v, hw.symm⟩⟩
    rw [hS, wt_of_cyc hc, card_pair hw.ne]
  · push Not at hv
    have hS : compSet (B ⊔ B) v = {v} :=
      compSet_eq_singleton fun y hy => hv y ((hBB v y).1 hy)
    rw [hS, wt_of_not_cyc (fun h => by
      obtain ⟨w, hw⟩ := (h v (mem_singleton_self v)).1
      exact hv w hw) (by simp)]
    simp

/-- Along a chain of DCJs from a genome `G` to `H`, the potential rises by at most `2` per DCJ. -/
private theorem pot_chain {B : SimpleGraph V} (hV : Even (Fintype.card V)) :
    ∀ (l : List (SimpleGraph V)) (G H : SimpleGraph V), IsGenome G → l.head? = some G →
      l.getLast? = some H → l.IsChain IsDCJ → pot H B + 2 ≤ pot G B + 2 * l.length := by
  intro l
  induction l with
  | nil => intro G H _ h; simp at h
  | cons a l ih =>
    intro G H hG hhead hlast hchain
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons b l =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hb, hpot⟩ := pot_dcj_le (B := B) hG hV hchain.1
      have := ih b H hb rfl (by rwa [List.getLast?_cons_cons] at hlast) hchain.2
      simp only [List.length_cons] at this ⊢
      omega

/-- From a genome `G` whose potential falls short of `2N` by `2n`, at most `n` DCJs reach `B`. -/
private theorem dcjWithin_of_pot {B : SimpleGraph V} (hB : IsGenome B)
    (hV : Even (Fintype.card V)) :
    ∀ n (G : SimpleGraph V), IsGenome G → pot G B + 2 * n = Fintype.card V → DCJWithin G B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hG hpot
    by_cases hGB : G = B
    · subst hGB
      exact ⟨[G], by simp, rfl, rfl, List.isChain_singleton G⟩
    · obtain ⟨H, hdcj, hgain⟩ := exists_dcj_gain hG hB hGB
      obtain ⟨hH, hle⟩ := pot_dcj_le (B := B) hG hV hdcj
      have hHle := pot_le H B
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨l, hlen, hhead, hlast, hchain⟩ := ih m (by omega) H hH (by omega)
      refine ⟨G :: l, by simp; omega, rfl, ?_, hchain.cons (by
        intro y hy
        rw [hhead, Option.mem_some_iff] at hy
        exact hy ▸ hdcj)⟩
      cases l with
      | nil => simp at hhead
      | cons c l => rwa [List.getLast?_cons_cons]


/-! ### The counts of cycles and odd paths -/

/-- The cycles and odd paths of the adjacency graph, counted on its components, give the
potential: `2C + I = pot A B`. -/
private theorem two_mul_numCycles_add_numOddPaths (A B : SimpleGraph (Fin (2 * N))) :
    2 * numCycles A B + numOddPaths A B = pot A B := by
  classical
  set X := A ⊔ B
  have : Fintype X.ConnectedComponent := Fintype.ofFinite _
  let kset : X.ConnectedComponent → Finset (Fin (2 * N)) := fun K =>
    univ.filter (fun v => X.connectedComponentMk v = K)
  have hmem : ∀ K v, v ∈ kset K ↔ X.connectedComponentMk v = K := fun K v => by simp [kset]
  have hcomp : ∀ v, compSet X v = kset (X.connectedComponentMk v) := by
    intro v
    ext w
    rw [mem_compSet, hmem, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hinj : Set.InjOn kset ↑(univ : Finset X.ConnectedComponent) := by
    intro K _ K' _ h
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      have hv : v ∈ kset K' := h ▸ (hmem _ v).2 rfl
      exact (hmem K' v).1 hv
  have hcomps : comps X = univ.image kset := by
    ext S
    simp only [mem_comps, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, (hcomp v).symm⟩
    · rintro ⟨K, rfl⟩
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ v => exact ⟨v, hcomp v⟩
  have hcyc : ∀ K, IsCycleComponent A B K ↔ Cyc A B (kset K) := by
    intro K
    unfold IsCycleComponent Cyc
    exact ⟨fun h v hv => h v ((hmem K v).1 hv), fun h v hv => h v ((hmem K v).2 hv)⟩
  have hcard : ∀ K, Nat.card {v // X.connectedComponentMk v = K} = (kset K).card := by
    intro K
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hC : numCycles A B = (univ.filter (fun K => Cyc A B (kset K))).card := by
    unfold numCycles
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg card (filter_congr fun K _ => hcyc K)
  have hI : numOddPaths A B =
      (univ.filter (fun K => ¬ Cyc A B (kset K) ∧ Odd (kset K).card)).card := by
    unfold numOddPaths
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg card (filter_congr fun K _ => ?_)
    unfold IsOddPathComponent
    rw [hcyc, hcard]
  unfold pot
  rw [hcomps, sum_image hinj, hC, hI, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  by_cases hc : Cyc A B (kset K)
  · simp [wt, hc]
  · by_cases ho : Odd (kset K).card <;> simp [wt, hc, ho]

end Components

/-- **The DCJ distance formula** (Bergeron–Mixtacki–Stoye 2006, Theorem 1). For genomes $A$
and $B$ on the same $N$ genes (simple graphs on the $2N$ extremities `Fin (2 * N)` in which each
extremity lies in at most one adjacency), there is $d$ with $2d = 2N - 2C - I$, where $C$ and
$I$ are the numbers of cycles and odd paths of the adjacency graph, such that at most $d$ DCJs
transform $A$ into $B$ and no fewer than $d$ DCJs do; that is,
$d_{\mathrm{DCJ}}(A, B) = N - (C + I/2)$.

Source: A. Bergeron, J. Mixtacki and J. Stoye, WABI 2006, LNBI 4175, pp. 163-173, Theorem 1. -/
theorem dcj_distance (A B : SimpleGraph (Fin (2 * N))) (hA : IsGenome A)
    (hB : IsGenome B) :
    ∃ d : ℕ, 2 * (d : ℤ) = 2 * N - 2 * numCycles A B - numOddPaths A B ∧
      DCJWithin A B d ∧ ∀ k, DCJWithin A B k → d ≤ k := by
  have hV : Even (Fintype.card (Fin (2 * N))) := by simp
  have hcardV : Fintype.card (Fin (2 * N)) = 2 * N := Fintype.card_fin _
  obtain ⟨a, ha⟩ := pot_even (B := B) hA hV
  have hle := pot_le A B
  have hbridge := two_mul_numCycles_add_numOddPaths A B
  refine ⟨N - a, ?_, dcjWithin_of_pot hB hV (N - a) A hA (by omega), ?_⟩
  · have : 2 * (N - a) + 2 * numCycles A B + numOddPaths A B = 2 * N := by omega
    omega
  · rintro k ⟨l, hlen, hhead, hlast, hchain⟩
    have := pot_chain (B := B) hV l A B hA hhead hlast hchain
    rw [pot_self hB] at this
    omega

end WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
