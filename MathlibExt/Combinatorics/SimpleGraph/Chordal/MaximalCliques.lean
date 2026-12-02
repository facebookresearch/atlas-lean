/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ChordalPerfection

/-!
# Maximal cliques in chordal graphs

A finite nonempty chordal graph has at most as many inclusion-maximal cliques as vertices.
In any perfect elimination ordering, each maximal clique is determined by its first vertex.
A prescribed maximum clique can also be made the suffix of a perfect elimination ordering.

These proofs come from this repository's FormalizedPapers formalization of Úrsula Hébert-Johnson
and Daniel Lokshtanov, *Sampling Unlabeled Chordal Graphs in Expected Polynomial Time* (STACS 2025).
-/

open MathlibExt.Combinatorics.SimpleGraph.Chordal (IsChordal IsSimplicial chordal_induce
  exists_nonadj_isSimplicial_pair_of_chordal)
open MathlibExt.Combinatorics.SimpleGraph.ChordalPerfection
  (IsPerfectElimOrdering exists_isPerfectElimOrdering_of_isChordal)

namespace SimpleGraph

open scoped Classical in
/-- A finite nonempty chordal graph has at most as many inclusion-maximal cliques as vertices. -/
public theorem card_maximalCliques_le_of_isChordal {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordal G) :
    (Finset.univ.filter (fun K : Finset V ↦
      Maximal (fun T : Finset V ↦ G.IsClique (T : Set V)) K)).card ≤ Fintype.card V := by
  classical
  obtain ⟨rank, hrank⟩ := exists_isPerfectElimOrdering_of_isChordal G hG
  let cliques := Finset.univ.filter (fun K : Finset V ↦
    Maximal (fun T : Finset V ↦ G.IsClique (T : Set V)) K)
  have maximal (K : cliques) :
      Maximal (fun T : Finset V ↦ G.IsClique (T : Set V)) K.val :=
    (Finset.mem_filter.mp K.property).2
  have nonempty (K : cliques) : K.val.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    by_contra! hempty
    have hv : v ∈ K.val := (maximal K).2 (y := {v}) (by simp) (by simp [hempty]) (by simp)
    simp [hempty] at hv
  have exists_first (K : cliques) : ∃ v ∈ K.val, ∀ x ∈ K.val, rank v ≤ rank x :=
    Finset.exists_min_image K.val rank (nonempty K)
  choose first hmem hfirst using exists_first
  have eq_later (K : cliques) :
      K.val = Finset.univ.filter (fun x ↦ x = first K ∨ rank (first K) ≤ rank x ∧ G.Adj (first K) x) := by
    have hsub : K.val ⊆ Finset.univ.filter
        (fun x ↦ x = first K ∨ rank (first K) ≤ rank x ∧ G.Adj (first K) x) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases h : x = first K
      · exact Or.inl h
      · exact Or.inr ⟨hfirst K x hx, (maximal K).1 (hmem K) hx (Ne.symm h)⟩
    refine Finset.Subset.antisymm hsub ((maximal K).2 ?_ hsub)
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨hx, hax⟩
    · exact hy.elim (fun h ↦ (hxy h.symm).elim) And.right
    · rcases hy with rfl | ⟨hy, hay⟩
      · exact hax.symm
      · exact hrank.2 (first K) ⟨x, hx⟩ ⟨y, hy⟩ hax hay (fun h ↦ hxy (congrArg Subtype.val h))
  have hinj : Function.Injective first := by
    intro K L h
    apply Subtype.ext
    rw [eq_later K, eq_later L, h]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective first hinj

private theorem exists_simplicial_outside {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsChordal G)
    {C S : Finset V} (hC : G.IsMaximumClique C) (hlt : C.card < S.card) :
    ∃ v : (S : Set V), v.val ∉ C ∧ IsSimplicial (G.induce (S : Set V)) v := by
  classical
  let H := G.induce (S : Set V)
  have hS : ¬ G.IsClique (S : Set V) := fun h ↦ hlt.not_ge (hC.maximum S h)
  have hpair : ∃ a b, a ≠ b ∧ ¬ H.Adj a b := (G.not_isClique_iff).mp hS
  obtain ⟨a, b, hab, hnadj, ha, hb⟩ :=
    exists_nonadj_isSimplicial_pair_of_chordal H (chordal_induce G hG _) hpair
  by_cases hac : a.val ∈ C
  · exact ⟨b, fun hbc ↦ hnadj (hC.isClique hac hbc (fun heq ↦ hab (Subtype.ext heq))), hb⟩
  · exact ⟨a, hac, ha⟩

private theorem exists_rank_with_clique_suffix {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsChordal G)
    {C : Finset V} (hC : G.IsMaximumClique C) (S : Finset V) (hCS : C ⊆ S) :
    ∃ rank : ↥(S : Set V) → ℕ, IsPerfectElimOrdering (G.induce (S : Set V)) rank ∧
      (∀ x, rank x < S.card) ∧ ∀ x, x.val ∈ C ↔ S.card - C.card ≤ rank x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hEq : C = S
    · subst S
      let e : (C : Set V) ≃ Fin C.card := C.equivFin
      refine ⟨fun x ↦ (e x).val, ⟨Fin.val_injective.comp e.injective, ?_⟩,
        fun x ↦ (e x).isLt, fun x ↦ ?_⟩
      · intro v x y _ _ hne
        exact hC.isClique x.val.property y.val.property
          (fun h ↦ hne (Subtype.ext (Subtype.ext h)))
      · simp
    · have hlt : C.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCS, hEq⟩)
      obtain ⟨v, hvC, hv⟩ := exists_simplicial_outside hG hC hlt
      have hCerase : C ⊆ S.erase v.val := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hvC (h ▸ hx), hCS hx⟩
      obtain ⟨rank, hpeo, hbound, hsuffix⟩ :=
        ih _ (Finset.erase_ssubset v.property) hCerase
      have hcard : (S.erase v.val).card + 1 = S.card := Finset.card_erase_add_one v.property
      have hCle := Finset.card_le_card hCerase
      let lift (x : (S : Set V)) (hx : x ≠ v) : (S.erase v.val : Set V) :=
        ⟨x.val, Finset.mem_erase.mpr ⟨fun h ↦ hx (Subtype.ext h), x.property⟩⟩
      let f (x : (S : Set V)) := if h : x = v then 0 else rank (lift x h) + 1
      have fzero : f v = 0 := dite_eq_left rfl
      have fsucc {x} (hx : x ≠ v) : f x = rank (lift x hx) + 1 := dite_eq_right hx
      have flift {x y} (hx : x ≠ v) (hxy : f x ≤ f y) : y ≠ v := by
        rintro rfl
        rw [fzero, fsucc hx] at hxy
        omega
      refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x y hxy
        by_cases hx : x = v
        · by_contra hne
          subst x
          exact flift (Ne.symm hne) hxy.symm.le rfl
        · have hy := flift hx hxy.le
          have heq : rank (lift x hx) = rank (lift y hy) := by
            simpa only [fsucc hx, fsucc hy, Nat.add_right_cancel_iff] using hxy
          have hval : (lift x hx).val = (lift y hy).val := congrArg Subtype.val (hpeo.1 heq)
          exact Subtype.ext hval
      · intro x a b hxa hxb hab
        by_cases hx : x = v
        · subst x
          exact hv a.val b.val hxa hxb (fun h ↦ hab (Subtype.ext h))
        · have ha := flift hx a.property
          have hb := flift hx b.property
          have hle {y} (hy : y ≠ v) (hxy : f x ≤ f y) : rank (lift x hx) ≤ rank (lift y hy) := by
            simpa only [fsucc hx, fsucc hy, Nat.add_le_add_iff_right] using hxy
          exact hpeo.2 (lift x hx) ⟨lift a.val ha, hle ha a.property⟩
            ⟨lift b.val hb, hle hb b.property⟩ hxa hxb
            (fun h ↦ hab (Subtype.ext (Subtype.ext (congrArg (fun y ↦ y.val.val) h))))
      · intro x
        by_cases hx : x = v
        · subst x
          rw [fzero]
          omega
        · rw [fsucc hx]
          have := hbound (lift x hx)
          omega
      · intro x
        by_cases hx : x = v
        · subst x
          rw [fzero]
          simp [hvC, show ¬ S.card - C.card ≤ 0 by omega]
        · rw [fsucc hx]
          exact (hsuffix (lift x hx)).trans (by omega)

/-- Every maximum clique of a finite chordal graph occurs as the final vertices
of some perfect elimination ordering. -/
public theorem exists_isPerfectElimOrdering_with_maximumClique_suffix {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsChordal G) {C : Finset V} (hC : G.IsMaximumClique C) :
    ∃ e : Fin (Fintype.card V) ≃ V, IsPerfectElimOrdering G (fun v ↦ (e.symm v).val) ∧
      ∀ i, e i ∈ C ↔ Fintype.card V - C.card ≤ i.val := by
  obtain ⟨rank, hpeo, hbound, hsuffix⟩ :=
    exists_rank_with_clique_suffix hG hC Finset.univ (Finset.subset_univ C)
  let lift (x : V) : (↑(Finset.univ : Finset V) : Set V) := ⟨x, Finset.mem_univ x⟩
  let f (x : V) : Fin (Fintype.card V) := ⟨rank (lift x), Finset.card_univ (α := V) ▸ hbound (lift x)⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    congrArg Subtype.val (hpeo.1 (congrArg Fin.val h))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)
  refine ⟨e.symm, ⟨Fin.val_injective.comp hinj, ?_⟩, ?_⟩
  · intro v x y hvx hvy hxy
    exact hpeo.2 (lift v) ⟨lift x.val, x.property⟩ ⟨lift y.val, y.property⟩ hvx hvy
      (fun h ↦ hxy (Subtype.ext (congrArg (fun z ↦ z.val.val) h)))
  · intro i
    have hi : rank (lift (e.symm i)) = i.val := congrArg Fin.val (e.apply_symm_apply i)
    simpa only [Finset.card_univ, hi] using hsuffix (lift (e.symm i))

end SimpleGraph
