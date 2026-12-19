/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.WeightedCographEditing.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
/-! # The finite cograph separation criterion -/

open Finset SimpleGraph

@[expose] public section

namespace Domains.Biology.Phylogenetics.WeightedCographEditing

variable {V : Type*}

/-- A nontrivial partition of `A` whose crossing pairs are all edges of `G`. It is a join
split of `G` and a disconnection of the complement on `A`.

Source: Dondi, Lafond and El-Mabrouk, [Lemma 3](https://doi.org/10.1186/s13015-017-0096-x).

The finite-set formulation expresses the split without numbering the induced vertices. -/
def JoinSplit (G : SimpleGraph V) (A : Finset V) : Prop := by
  classical
  exact ∃ X : Finset V, X ⊆ A ∧ X.Nonempty ∧ (A \ X).Nonempty ∧
    ∀ x ∈ X, ∀ y ∈ A \ X, G.Adj x y

private theorem induced_path_of_four {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d)
    (hne : a ≠ d) : (pathGraph 4).IsIndContained G := by
  let f : Fin 4 → V := ![a, b, c, d]
  have hab' := G.ne_of_adj hab
  have hbc' := G.ne_of_adj hbc
  have hcd' := G.ne_of_adj hcd
  have hac' : a ≠ c := by
    intro e
    subst c
    exact had hcd
  have hbd' : b ≠ d := by
    intro e
    subst d
    exact had hab
  have hGF (x y : V) : G.Adj x y ↔ G.Adj y x := ⟨Adj.symm, Adj.symm⟩
  have hi : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  refine ⟨{ toEmbedding := ⟨f, hi⟩, map_rel_iff' := ?_ }⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pathGraph_adj, f, hab, hbc, hcd,
    hab.symm, hbc.symm, hcd.symm, hac, had, hbd, not_congr (hGF c a) |>.mpr hac,
    not_congr (hGF d a) |>.mpr had, not_congr (hGF d b) |>.mpr hbd]

private theorem find_change {A : Type*} {r : A → A → Prop} {P : A → Prop}
    {x y : A} (h : Relation.ReflTransGen r x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, Relation.ReflTransGen r x u ∧ r u v ∧ P u ∧ ¬ P v := by
  classical
  induction h with
  | refl => exact (hy hx).elim
  | @tail u v hxy huv ih =>
    by_cases hp : P u
    · exact ⟨u, v, hxy, huv, hp, hy⟩
    · exact ih hp

private theorem joinSplit_of_not_preconnected {G : SimpleGraph V} [Fintype V]
    (h : ¬ G.Preconnected) : JoinSplit Gᶜ univ := by
  classical
  change ¬ ∀ a b, G.Reachable a b at h
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  let X := univ.filter (G.Reachable a)
  refine ⟨X, subset_univ _, ⟨a, by simp [X]⟩, ⟨b, by simp [X, hab]⟩, ?_⟩
  intro x hx y hy
  have hax : G.Reachable a x := (mem_filter.mp hx).2
  have hny : ¬ G.Reachable a y := by simpa [X] using (mem_sdiff.mp hy).2
  exact (G.reachable_or_compl_adj x y).resolve_left (fun hxy => hny (hax.trans hxy))

private theorem complPath4_preconnected : (pathGraph 4)ᶜ.Preconnected := by
  have h₀₂ : (pathGraph 4)ᶜ.Adj 0 2 := by decide
  have h₀₃ : (pathGraph 4)ᶜ.Adj 0 3 := by decide
  have h₃₁ : (pathGraph 4)ᶜ.Adj 3 1 := by decide
  have reach (i : Fin 4) : (pathGraph 4)ᶜ.Reachable 0 i := by
    fin_cases i
    · exact Reachable.rfl
    · exact h₀₃.reachable.trans h₃₁.reachable
    · exact h₀₂.reachable
    · exact h₀₃.reachable
  exact fun x y => (reach x).symm.trans (reach y)

private theorem joinSplit_of_preconnected_p4Free {G : SimpleGraph V} [Fintype V]
    (hG : P4Free G) (hc : G.Preconnected) (hn : 1 < Fintype.card V) : JoinSplit G univ := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
    obtain ⟨a, b, hne⟩ := exists_pair_ne V
    have hr := (G.reachable_iff_reflTransGen a b).mp (hc a b)
    rcases hr.cases_head with ht | ⟨c, h, _⟩
    · exact (hne ht).elim
    · exact ⟨a, c, h⟩
  let candidates : Finset (Finset V) := univ.filter (JoinSplit G)
  have hs : ({a, b} : Finset V) ∈ candidates := by
    have hne := G.ne_of_adj hab
    refine mem_filter.mpr ⟨mem_univ _, {a}, by simp, by simp, ⟨b, by simp [hne.symm]⟩, ?_⟩
    intro x hx y hy
    obtain rfl : x = a := mem_singleton.mp hx
    have : y = b := (mem_insert.mp (mem_sdiff.mp hy).1).resolve_left
      (fun he => (mem_sdiff.mp hy).2 (mem_singleton.mpr he)) |> mem_singleton.mp
    rwa [this]
  obtain ⟨A, hA, hmax⟩ := exists_max_image candidates card ⟨_, hs⟩
  obtain ⟨X, hXA, hX, hY, hcross⟩ := (mem_filter.mp hA).2
  have noEdge (x : V) (hx : x ∉ A) (y : V) (hy : y ∈ A) (hxy : G.Adj x y) : False := by
    let K := Gᶜ.induce (A : Set V)
    let yy : (A : Set V) := ⟨y, hy⟩
    let C := A.filter fun v => ∃ hv : v ∈ A, K.Reachable yy ⟨v, hv⟩
    have hCA : C ⊆ A := filter_subset _ _
    have hyC : y ∈ C := mem_filter.mpr ⟨hy, hy, Reachable.rfl⟩
    have complete : ∀ u ∈ C, ∀ v ∈ A \ C, G.Adj u v := by
      intro u hu v hv
      obtain ⟨_, huA, hreach⟩ := mem_filter.mp hu
      obtain ⟨hvA, hvC⟩ := mem_sdiff.mp hv
      have hne : u ≠ v := fun he => hvC (he ▸ hu)
      by_contra hnv
      have hK : K.Adj ⟨u, huA⟩ ⟨v, hvA⟩ := ⟨hne, hnv⟩
      exact hvC (mem_filter.mpr ⟨hvA, hvA, hreach.trans hK.reachable⟩)
    have hD : (A \ C).Nonempty := by
      let belongs (v : (A : Set V)) : Prop := v.val ∈ X
      have keep {u v : (A : Set V)} (h : K.Adj u v) : belongs u ↔ belongs v := by
        constructor
        · intro hu
          by_contra hv
          exact h.2 (hcross u.val hu v.val (mem_sdiff.mpr ⟨v.property, hv⟩))
        · intro hv
          by_contra hu
          exact h.2 ((hcross v.val hv u.val (mem_sdiff.mpr ⟨u.property, hu⟩)).symm)
      have same {u v : (A : Set V)} (h : K.Reachable u v) : belongs u ↔ belongs v := by
        rw [K.reachable_iff_reflTransGen] at h
        induction h with
        | refl => rfl
        | tail _ he ih => exact ih.trans (keep he)
      by_cases hyX : y ∈ X
      · obtain ⟨v, hv⟩ := hY
        obtain ⟨hvA, hvX⟩ := mem_sdiff.mp hv
        exact ⟨v, mem_sdiff.mpr ⟨hvA, fun h => hvX ((same (mem_filter.mp h).2.choose_spec).mp hyX)⟩⟩
      · obtain ⟨v, hv⟩ := hX
        refine ⟨v, mem_sdiff.mpr ⟨hXA hv, ?_⟩⟩
        intro hvC
        exact hyX ((same (mem_filter.mp hvC).2.choose_spec).mpr hv)
    have notExtended : ¬ JoinSplit G (insert x A) := by
      intro he
      exact (Nat.not_lt_of_ge (hmax _ (mem_filter.mpr ⟨mem_univ _, he⟩)))
        (by rw [card_insert_of_notMem hx]; exact Nat.lt_succ_self _)
    have hXnot : ∃ z ∈ C, ¬ G.Adj x z := by
      by_contra hz
      push Not at hz
      apply notExtended
      refine ⟨C, hCA.trans (subset_insert _ _), ⟨y, hyC⟩, ?_, ?_⟩
      · exact ⟨x, mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => hx (hCA h)⟩⟩
      · intro u hu v hv
        obtain ⟨hvA, hvC⟩ := mem_sdiff.mp hv
        rcases mem_insert.mp hvA with rfl | hvA
        · exact (hz u hu).symm
        · exact complete u hu v (mem_sdiff.mpr ⟨hvA, hvC⟩)
    have hYnot : ∃ t ∈ A \ C, ¬ G.Adj x t := by
      by_contra ht
      push Not at ht
      apply notExtended
      refine ⟨insert x C, insert_subset_insert _ hCA, ⟨x, mem_insert_self _ _⟩, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := hD
        obtain ⟨hvA, hvC⟩ := mem_sdiff.mp hv
        exact ⟨v, mem_sdiff.mpr ⟨mem_insert_of_mem hvA, fun h => (mem_insert.mp h).elim
          (fun he => hx (he ▸ hvA)) hvC⟩⟩
      · intro u hu v hv
        obtain ⟨hvA, hvC⟩ := mem_sdiff.mp hv
        have hvD : v ∈ A \ C := mem_sdiff.mpr ⟨(mem_insert.mp hvA).resolve_left
          (fun he => hvC (he.symm ▸ mem_insert_self _ _)), fun h => hvC (mem_insert_of_mem h)⟩
        exact (mem_insert.mp hu).elim (fun he => he.symm ▸ ht v hvD) (fun h => complete u h v hvD)
    obtain ⟨z, hzC, hzx⟩ := hXnot
    obtain ⟨t, htD, htx⟩ := hYnot
    obtain ⟨_, hzA, hyz⟩ := mem_filter.mp hzC
    obtain ⟨u, v, hreach, huv, hxu, hxv⟩ := find_change (P := fun p : (A : Set V) => G.Adj x p.val)
      ((K.reachable_iff_reflTransGen yy ⟨z, hzA⟩).mp hyz) hxy hzx
    have huC : u.val ∈ C := mem_filter.mpr ⟨u.property, u.property,
      (K.reachable_iff_reflTransGen yy u).mpr hreach⟩
    have hvC : v.val ∈ C := mem_filter.mpr ⟨v.property, v.property,
      (K.reachable_iff_reflTransGen yy v).mpr (hreach.tail huv)⟩
    exact hG (induced_path_of_four hxu (complete u.val huC t htD) (complete v.val hvC t htD).symm
      htx hxv huv.2 (fun e => hx (e.symm ▸ v.property)))
  have allIn (y : V) : y ∈ A := by
    obtain ⟨x, hx⟩ := hX
    have hxy := (G.reachable_iff_reflTransGen x y).mp (hc x y)
    induction hxy with
    | refl => exact hXA hx
    | @tail u v _ huv ih =>
      by_contra hnA
      exact noEdge v hnA u ih huv.symm
  have heq : A = univ := Finset.eq_univ_iff_forall.mpr allIn
  exact heq ▸ (mem_filter.mp hA).2

/-- On at least two vertices a `P₄`-free graph splits as a disjoint union or as a join.
Equivalently, it or its complement is disconnected.

Source: Dondi, Lafond and El-Mabrouk, [Lemma 3](https://doi.org/10.1186/s13015-017-0096-x).

The proof here takes a maximal join-split subset of a connected graph. A vertex outside the
subset that is adjacent to it would produce an induced `P₄`. -/
theorem P4Free.joinSplit_or_compl {G : SimpleGraph V} [Fintype V]
    (h : P4Free G) (hn : 1 < Fintype.card V) : JoinSplit G univ ∨ JoinSplit Gᶜ univ := by
  classical
  by_cases hc : G.Preconnected
  · exact Or.inl (joinSplit_of_preconnected_p4Free h hc hn)
  · exact Or.inr (joinSplit_of_not_preconnected hc)

private theorem JoinSplit.not_preconnected_compl {G : SimpleGraph V} [Fintype V]
    (h : JoinSplit G univ) : ¬ Gᶜ.Preconnected := by
  classical
  obtain ⟨X, _, ⟨x, hx⟩, ⟨y, hy⟩, hcross⟩ := h
  intro hc
  have reach {u v : V} (hr : Relation.ReflTransGen Gᶜ.Adj u v) (hu : u ∈ X) : v ∈ X := by
    induction hr with
    | refl => exact hu
    | tail _ hadj ih =>
      by_contra hn
      exact hadj.2 (hcross _ ih _ (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
  exact (mem_sdiff.mp hy).2 (reach ((Gᶜ.reachable_iff_reflTransGen x y).mp (hc x y)) hx)

/-- A finite graph is `P₄`-free precisely when every induced subgraph on at least two vertices
splits as a join or a disjoint union.

Source: Dondi, Lafond and El-Mabrouk, [Lemma 3](https://doi.org/10.1186/s13015-017-0096-x).

The lower bound of two vertices is implicit in the paper's definition of a nontrivial cut. -/
theorem p4Free_iff_induced_join_or_union (G : SimpleGraph V) : P4Free G ↔
    ∀ A : Finset V, 1 < A.card →
      JoinSplit (G.induce (A : Set V)) univ ∨ JoinSplit (G.induce (A : Set V))ᶜ univ := by
  classical
  constructor
  · intro h A hA
    exact (h.induce _).joinSplit_or_compl (by simpa using hA)
  · intro h hp
    obtain ⟨e⟩ := hp
    let A : Finset V := (Set.finite_range e).toFinset
    have hA : (A : Set V) = Set.range e := Set.Finite.coe_toFinset _
    obtain ⟨i⟩ : Nonempty ((pathGraph 4) ≃g G.induce (A : Set V)) := by
      rw [hA]
      exact ⟨e.isoInduceRange⟩
    have h2 : 1 < A.card := Finset.one_lt_card_iff.mpr
      ⟨(i 0).val, (i 1).val, (i 0).property, (i 1).property,
        fun eq => (by decide : (0 : Fin 4) ≠ 1) (i.injective (Subtype.ext eq))⟩
    have hg : (G.induce (A : Set V)).Preconnected :=
      i.preconnected_iff.mp (preconnected_pathGraph 4)
    let i' : (pathGraph 4)ᶜ ≃g (G.induce (A : Set V))ᶜ :=
      { toEquiv := i.toEquiv
        map_rel_iff' := by
          intro x y
          change (i x ≠ i y ∧ ¬ (G.induce (A : Set V)).Adj (i x) (i y)) ↔
            (x ≠ y ∧ ¬ (pathGraph 4).Adj x y)
          rw [i.injective.ne_iff, i.map_adj_iff] }
    have hgc := i'.preconnected_iff.mp complPath4_preconnected
    exact (h A h2).elim (fun hc => hc.not_preconnected_compl hgc)
      (fun hc => hc.not_preconnected_compl (by simpa using hg))

end Domains.Biology.Phylogenetics.WeightedCographEditing
