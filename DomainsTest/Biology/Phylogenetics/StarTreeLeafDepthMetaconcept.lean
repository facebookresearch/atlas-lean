/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the star tree leaf depth minimum

The examples apply
`WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted.starTree_minimizes_leafDepthMetaconcept`
to a one-leaf function with an independent value at zero, a three-leaf star, a branching
nonstar with a negative increasing function, and a relabelled star. A constant function
also attains equality on the nonstar.

## Main results

* `DomainsTest.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept.three_leaf_lower_bound`:
  a lower bound for the negative-valued increasing function `x ↦ x - 3`.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept

open WantedExt.Biology.LeafDepthMetaconceptWanted
open WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted
open scoped NNReal

private def shifted (x : ℝ≥0) : ℝ := (x : ℝ) - 3

private theorem shifted_mono : MonotoneOn shifted (Set.Ici (1 : ℝ≥0)) :=
  fun _ _ _ _ hab => sub_le_sub_right (NNReal.coe_le_coe.mpr hab) 3

private theorem shifted_strict : StrictMonoOn shifted (Set.Ici (1 : ℝ≥0)) :=
  fun _ _ _ _ hab => sub_lt_sub_right (NNReal.coe_lt_coe.mpr hab) 3

example : leafDepthMetaconcept (starTree 1) none
    (fun x => if x = 0 then 100 else (x : ℝ) - 3) = 100 := by
  have hf : MonotoneOn (fun x : ℝ≥0 => if x = 0 then (100 : ℝ) else (x : ℝ) - 3)
      (Set.Ici 1) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
    have hb0 : b ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hb)
    simpa only [ite_eq_right ha0, ite_eq_right hb0] using
      sub_le_sub_right (NNReal.coe_le_coe.mpr hab) 3
  simpa using (starTree_minimizes_leafDepthMetaconcept.{0} 1 (by decide) _ hf).2.2.2.1 rfl

private theorem star_three_value : leafDepthMetaconcept (starTree 3) none shifted = -6 := by
  have h := (starTree_minimizes_leafDepthMetaconcept.{0} 3 (by decide) shifted
    shifted_mono).2.2.2.2.1 (by decide)
  norm_num [shifted] at h
  exact h

/-- `DomainsTest.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept.three_leaf_lower_bound`
gives the lower bound `-6` for `x ↦ x - 3` on rooted three-leaf trees with no unary vertices. -/
public theorem three_leaf_lower_bound {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (hrooted : G.IsRootedTree r)
    (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1) (hleaves : G.leaves.card = 3) :
    (-6 : ℝ) ≤ leafDepthMetaconcept G r (fun x => (x : ℝ) - 3) := by
  have h := (starTree_minimizes_leafDepthMetaconcept 3 (by decide) shifted
    shifted_mono).2.2.2.2.2 G r hrooted hbranch hleaves
  rw [star_three_value] at h
  exact h.1

private def fork : Digraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4)

private instance : DecidableRel fork.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4)))

private theorem fork_rooted : fork.IsRootedTree 0 := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨by decide, by unfold ExistsUnique; decide, ?_⟩
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact (Relation.ReflTransGen.single (show fork.Adj 0 2 by decide)).tail (by decide)
  · exact (Relation.ReflTransGen.single (show fork.Adj 0 2 by decide)).tail (by decide)

private theorem fork_branch : ∀ v, (Finset.univ.filter (fork.Adj v)).card ≠ 1 := by decide

private theorem fork_leaves : fork.leaves.card = 3 := by decide

private theorem fork_not_star : ¬ ∃ e : Fin 5 ≃ StarVertex 3, e 0 = none ∧
    ∀ u v, fork.Adj u v ↔ (starTree 3).Adj (e u) (e v) := by
  rintro ⟨e, her, ha⟩
  have he2 : e 2 = none := ((ha 2 3).mp (by decide)).1
  have he : (2 : Fin 5) = 0 := e.injective (he2.trans her.symm)
  exact (by decide : (2 : Fin 5) ≠ 0) he

example : (-6 : ℝ) < leafDepthMetaconcept fork 0 shifted := by
  have h := (starTree_minimizes_leafDepthMetaconcept.{0} 3 (by decide) shifted
    shifted_mono).2.2.2.2.2 fork 0 fork_rooted fork_branch fork_leaves
  rw [← star_three_value]
  exact lt_of_le_of_ne h.1 (fun he => fork_not_star ((h.2 shifted_strict).mp he.symm))

example : leafDepthMetaconcept fork 0 (fun _ => (-2 : ℝ)) =
    leafDepthMetaconcept (starTree 3) none (fun _ => (-2 : ℝ)) := by
  have hc := (starTree_minimizes_leafDepthMetaconcept.{0} 3 (by decide) (fun _ => (-2 : ℝ))
    (fun _ _ _ _ _ => le_refl _)).2.2.1
  simp [leafDepthMetaconcept, fork_leaves, hc]

private def relabelled : Digraph (Fin 4) where
  Adj i j := i = 3 ∧ j ≠ 3

private instance : DecidableRel relabelled.Adj := fun i j =>
  inferInstanceAs (Decidable (i = 3 ∧ j ≠ 3))

private theorem relabelled_rooted : relabelled.IsRootedTree 3 := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨by decide, by unfold ExistsUnique; decide, ?_⟩
  intro v
  by_cases hv : v = 3
  · subst v
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨rfl, hv⟩

private theorem relabelled_branch :
    ∀ v, (Finset.univ.filter (relabelled.Adj v)).card ≠ 1 := by decide

private theorem relabelled_leaves : relabelled.leaves.card = 3 := by decide

private noncomputable def relabelling : Fin 4 ≃ StarVertex 3 :=
  Equiv.ofBijective (fun i => if h : i.val < 3 then some ⟨i.val, h⟩ else none) (by
    constructor
    · intro a b he
      fin_cases a <;> fin_cases b <;> simp_all
    · intro v
      cases v with
      | none => exact ⟨3, rfl⟩
      | some i =>
          refine ⟨⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩, ?_⟩
          simp)

example : leafDepthMetaconcept relabelled 3 shifted =
    leafDepthMetaconcept (starTree 3) none shifted := by
  have h := (starTree_minimizes_leafDepthMetaconcept.{0} 3 (by decide) shifted
    shifted_mono).2.2.2.2.2 relabelled 3 relabelled_rooted relabelled_branch relabelled_leaves
  apply (h.2 shifted_strict).mpr
  refine ⟨relabelling, rfl, ?_⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

end DomainsTest.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept
