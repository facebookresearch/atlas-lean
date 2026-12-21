/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RFOptimalRefinement
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for RF-optimal refinement

These tests apply
`WantedExt.Biology.RFOptimalRefinementWanted.rfOptimalRefinement_iff_contains_compatibleSplits`
to star trees, which have no non-trivial splits. The star on three taxa is binary and has a
unique RF-optimal refinement. The star on four taxa is not binary and has none. General
corollaries use the remaining conjuncts.

## Main results

* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.compatible_of_mem_completion`
* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.iso_of_splits_eq_completion`
* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.isOptimal_iff_refines_completion`
* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.exists_isOptimal`
* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.star_four_isOptimal`
* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.star_three_unique_optimum`
* `DomainsTest.Biology.Phylogenetics.RFOptimalRefinement.star_four_no_unique_optimum`

Source: S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru and T. Warnow,
"Non-parametric correction of estimated gene trees using TRACTION", Algorithms for Molecular
Biology 15:1 (2020), "TRACTION algorithm", Step 1, Theorem 1 and Corollary 1,
https://doi.org/10.1186/s13015-019-0161-8.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.RFOptimalRefinement

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.RFOptimalRefinementWanted

/-! ### General corollaries -/

section General

variable (X : Type) [Fintype X] [DecidableEq X] (R : Finset X) (T : PhyloTree X)
  (t : PhyloTree R) (a : R)

/-- The splits of `t` together with the compatible target splits are pairwise compatible. -/
theorem compatible_of_mem_completion {A D : Finset R}
    (hA : A ∈ splits t a ∪ compatibleTargetSplits a t
      (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a))
    (hD : D ∈ splits t a ∪ compatibleTargetSplits a t
      (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a)) :
    Compatible A D :=
  (rfOptimalRefinement_iff_contains_compatibleSplits X R T t a).1 A hA D hD

/-- Any two trees whose splits are those of `t` and the compatible target splits are
isomorphic. -/
theorem iso_of_splits_eq_completion {U U' : PhyloTree R}
    (hU : splits U a = splits t a ∪ compatibleTargetSplits a t
      (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a))
    (hU' : splits U' a = splits t a ∪ compatibleTargetSplits a t
      (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a)) :
    U.Iso U' := by
  obtain ⟨-, t', -, huniq, -⟩ := rfOptimalRefinement_iff_contains_compatibleSplits X R T t a
  obtain ⟨e, he⟩ := huniq U hU
  obtain ⟨e', he'⟩ := huniq U' hU'
  refine ⟨e.symm.trans e', fun x => ?_⟩
  rw [RelIso.trans_apply, ← he, RelIso.symm_apply_apply, he']

/-- A binary refinement of `t` is optimal iff it contains the compatible target splits, iff it
refines the completed tree. -/
theorem isOptimal_iff_refines_completion :
    ∃ t' : PhyloTree R, ∀ B : PhyloTree R, B.IsBinary → Refines a B t →
      (IsOptimal a t (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a) B ↔
        Refines a B t') ∧
      (IsOptimal a t (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a) B ↔
        compatibleTargetSplits a t
          (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a) ⊆ splits B a) := by
  obtain ⟨-, t', -, -, hopt, -⟩ := rfOptimalRefinement_iff_contains_compatibleSplits X R T t a
  exact ⟨t', fun B hB hBt => ⟨(hopt B hB hBt).1.trans (hopt B hB hBt).2, (hopt B hB hBt).1⟩⟩

/-- An RF-optimal binary refinement exists. -/
theorem exists_isOptimal :
    ∃ B : PhyloTree R,
      IsOptimal a t (restrictedSplits T ⟨Subtype.val, Subtype.val_injective⟩ a) B := by
  obtain ⟨-, t', -, -, -, ⟨B, hB, hBt'⟩, hall, -⟩ :=
    rfOptimalRefinement_iff_contains_compatibleSplits X R T t a
  exact ⟨B, hall B hB hBt'⟩

end General

/-! ### Star trees -/

section Star

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem star_degree_some (y : Y) :
    (SimpleGraph.starGraph (none : Option Y)).degree (some y) = 1 :=
  SimpleGraph.degree_starGraph_of_ne_center (Option.some_ne_none y)

theorem star_degree_none :
    (SimpleGraph.starGraph (none : Option Y)).degree none = Fintype.card Y := by
  rw [SimpleGraph.degree_starGraph_center]
  simp

/-- The star tree on `Y`: a centre joined to one leaf per taxon. -/
noncomputable def star (Y : Type) [Fintype Y] [DecidableEq Y] (hY : 3 ≤ Fintype.card Y) :
    PhyloTree Y where
  V := Option Y
  G := SimpleGraph.starGraph none
  isTree := SimpleGraph.isTree_starGraph none
  label := Equiv.ofBijective (fun y => ⟨some y, star_degree_some y⟩) <| by
    refine ⟨fun x y h => Option.some_injective _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨_ | y, hv⟩
    · rw [star_degree_none] at hv
      omega
    · exact ⟨y, rfl⟩
  internal_degree := by
    rintro (_ | y) hv
    · rw [star_degree_none]
      exact hY
    · exact absurd (star_degree_some y) hv

variable (hY : 3 ≤ Fintype.card Y)

theorem star_label (y : Y) : ((star Y hY).label y).1 = (some y : Option Y) := rfl

theorem star_degree_center (v : (star Y hY).V) (hv : v = (none : Option Y)) :
    (star Y hY).G.degree v = Fintype.card Y := by
  subst hv
  exact star_degree_none

theorem star_isBinary (h : Fintype.card Y = 3) : (star Y hY).IsBinary := by
  intro v hv
  rcases v with _ | y
  · exact (star_degree_none (Y := Y)).trans h
  · exact absurd (star_degree_some y) hv

/-- Every side of an edge of a star is a single taxon or all taxa but one. -/
theorem star_edgeSide {A : Finset Y} (hA : A ∈ edgeSides (star Y hY)) :
    ∃ y, (∀ x, x ∈ A ↔ x = y) ∨ (∀ x, x ∈ A ↔ x ≠ y) := by
  have hG : (SimpleGraph.starGraph (none : Option Y)).Connected :=
    (SimpleGraph.isTree_starGraph none).connected
  have hleaf : ∀ x y : Y, x ≠ y →
      2 ≤ (SimpleGraph.starGraph (none : Option Y)).dist (some x) (some y) := by
    intro x y hxy
    have h0 : (SimpleGraph.starGraph (none : Option Y)).dist (some x) (some y) ≠ 0 :=
      fun h => hxy (Option.some_injective _ ((hG.dist_eq_zero_iff).mp h))
    have h1 : (SimpleGraph.starGraph (none : Option Y)).dist (some x) (some y) ≠ 1 := by
      rw [Ne, SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
      simp
    omega
  have hc : ∀ x : Y, (SimpleGraph.starGraph (none : Option Y)).dist (some x) none = 1 := by
    intro x
    rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
    simp
  simp only [edgeSides, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists] at hA
  obtain ⟨u, v, huv, rfl⟩ := hA
  rcases u with _ | y <;> rcases v with _ | z
  · exact absurd huv (SimpleGraph.irrefl _)
  · refine ⟨z, Or.inl fun x => ?_⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, star_label]
    change (SimpleGraph.starGraph none).dist (some x) (some z) <
      (SimpleGraph.starGraph none).dist (some x) none ↔ x = z
    rw [hc]
    constructor
    · intro h
      by_contra hxz
      have := hleaf x z hxz
      omega
    · rintro rfl
      simp
  · refine ⟨y, Or.inr fun x => ?_⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, star_label]
    change (SimpleGraph.starGraph none).dist (some x) none <
      (SimpleGraph.starGraph none).dist (some x) (some y) ↔ x ≠ y
    rw [hc]
    constructor
    · rintro h rfl
      simp at h
    · intro hxy
      have := hleaf x y hxy
      omega
  · have huv' : (SimpleGraph.starGraph (none : Option Y)).Adj (some y) (some z) := huv
    rw [SimpleGraph.starGraph_adj] at huv'
    simp at huv'

/-- A star has no non-trivial splits, also after restriction. -/
theorem restrictedSplits_star {Z : Type} [Fintype Z] [DecidableEq Z] (ι : Z ↪ Y) (a : Z) :
    restrictedSplits (star Y hY) ι a = ∅ := by
  have hle : ∀ {y : Y} {s : Finset Z}, (∀ z, z ∈ s → ι z = y) → s.card ≤ 1 := by
    intro y s hs
    exact Finset.card_le_one.mpr fun z hz w hw => ι.injective ((hs z hz).trans (hs w hw).symm)
  unfold restrictedSplits
  ext A'
  simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨A, hA, rfl⟩ - h1
  obtain ⟨y, hy | hy⟩ := star_edgeSide hY hA
  · exact absurd h1 (not_lt.mpr (hle (y := y) fun z hz => by simpa [hy] using hz))
  · exact not_lt.mpr (hle (y := y) fun z hz => by simpa [hy] using hz)

end Star

/-! ### Stars on three and four taxa -/

/-- Stars have no compatible target splits and no splits of their own. -/
theorem completion_star {X : Type} [Fintype X] [DecidableEq X] {R : Finset X}
    (hX : 3 ≤ Fintype.card X) (hR : 3 ≤ Fintype.card R) (a : R) :
    compatibleTargetSplits a (star R hR)
      (restrictedSplits (star X hX) ⟨Subtype.val, Subtype.val_injective⟩ a) = ∅ ∧
    splits (star R hR) a = ∅ := by
  refine ⟨?_, restrictedSplits_star _ _ _⟩
  rw [restrictedSplits_star]
  unfold compatibleTargetSplits
  simp

/-- With no non-trivial target splits, every binary refinement of the star on four taxa is
RF-optimal. -/
theorem star_four_isOptimal (a : (Finset.univ : Finset (Fin 4)))
    (B : PhyloTree (Finset.univ : Finset (Fin 4))) (hB : B.IsBinary) :
    IsOptimal a (star _ (by simp))
      (restrictedSplits (star (Fin 4) (by simp)) ⟨Subtype.val, Subtype.val_injective⟩ a) B := by
  obtain ⟨-, t', -, -, hopt, -⟩ := rfOptimalRefinement_iff_contains_compatibleSplits (Fin 4)
    Finset.univ (star (Fin 4) (by simp)) (star _ (by simp)) a
  have h := completion_star (by simp) (by simp) a
  have hBt : Refines a B (star _ (by simp)) := by
    intro A hA
    rw [h.2] at hA
    simp at hA
  exact ((hopt B hB hBt).1).mpr (by rw [h.1]; exact Finset.empty_subset _)

/-- The star on three taxa is binary, so it has a unique RF-optimal binary refinement. -/
theorem star_three_unique_optimum (a : (Finset.univ : Finset (Fin 3))) :
    ∃ B : PhyloTree (Finset.univ : Finset (Fin 3)),
      IsOptimal a (star _ (by simp)) (restrictedSplits (star (Fin 3) (by simp))
        ⟨Subtype.val, Subtype.val_injective⟩ a) B ∧
      ∀ D, IsOptimal a (star _ (by simp)) (restrictedSplits (star (Fin 3) (by simp))
        ⟨Subtype.val, Subtype.val_injective⟩ a) D → B.Iso D := by
  obtain ⟨-, t', ht', huniq, -, -, -, hiff⟩ := rfOptimalRefinement_iff_contains_compatibleSplits
    (Fin 3) Finset.univ (star (Fin 3) (by simp)) (star _ (by simp)) a
  have h := completion_star (by simp) (by simp) a
  refine hiff.mpr ?_
  obtain ⟨e, -⟩ := huniq (star _ (by simp)) (by rw [h.1, h.2, Finset.union_empty])
  intro v hv
  rw [← e.degree_eq v] at hv ⊢
  exact star_isBinary _ (by simp) (e v) hv

/-- The star on four taxa is not binary, so its RF-optimal binary refinement is not unique. -/
theorem star_four_no_unique_optimum (a : (Finset.univ : Finset (Fin 4))) :
    ¬ ∃ B : PhyloTree (Finset.univ : Finset (Fin 4)),
      IsOptimal a (star _ (by simp)) (restrictedSplits (star (Fin 4) (by simp))
        ⟨Subtype.val, Subtype.val_injective⟩ a) B ∧
      ∀ D, IsOptimal a (star _ (by simp)) (restrictedSplits (star (Fin 4) (by simp))
        ⟨Subtype.val, Subtype.val_injective⟩ a) D → B.Iso D := by
  obtain ⟨-, t', ht', huniq, -, -, -, hiff⟩ := rfOptimalRefinement_iff_contains_compatibleSplits
    (Fin 4) Finset.univ (star (Fin 4) (by simp)) (star _ (by simp)) a
  have h := completion_star (by simp) (by simp) a
  rw [hiff]
  intro hb
  obtain ⟨e, -⟩ := huniq (star _ (by simp)) (by rw [h.1, h.2, Finset.union_empty])
  obtain ⟨c, hc⟩ : ∃ c : (star (Finset.univ : Finset (Fin 4)) (by simp)).V,
      c = (none : Option (Finset.univ : Finset (Fin 4))) := ⟨_, rfl⟩
  have h4 := star_degree_center _ c hc
  simp only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin] at h4
  have := hb (e.symm c)
  rw [e.symm.degree_eq c] at this
  omega

end DomainsTest.Biology.Phylogenetics.RFOptimalRefinement
