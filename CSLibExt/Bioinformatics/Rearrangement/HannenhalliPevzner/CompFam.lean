/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Components
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.OneGap

/-!
# The components of a signed permutation form a noncrossing family

The components of the nontrivial gray edges form a noncrossing family (`ncFam_compFam`), and the
hurdles, superhurdles and fortresses of the statement are the leaves, superhurdles and fortresses
of its subfamily of unoriented components (`hurdles_add_fort`), so that the hurdle calculus of
`Hurdles` applies: the number of hurdles plus one for a fortress is `tau`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

open Classical in
/-- The components of the nontrivial gray edges. -/
noncomputable def compFam (n : ℕ) (π : List ℤ) : Finset (Finset (Fin (n + 1))) :=
  (Finset.univ.filter (IsNontrivial n π)).image (component n π)

theorem mem_compFam {K : Finset (Fin (n + 1))} :
    K ∈ compFam n π ↔ ∃ t, IsNontrivial n π t ∧ component n π t = K := by
  classical
  unfold compFam
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem unoriented_subset : unorientedComponents n π ⊆ compFam n π := by
  classical
  intro K hK
  unfold unorientedComponents at hK
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hK
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hK
  exact mem_compFam.mpr ⟨t, ht, rfl⟩

theorem component_eq_of_conn (h : SValid n π) {t t' : Fin (n + 1)}
    (hc : Conn (2 * n + 2) (gray n π) (ep0 n π t) (ep0 n π t')) :
    component n π t = component n π t' := by
  ext s
  rw [mem_component_iff h, mem_component_iff h]
  have hG := matching_gray h
  constructor
  · intro h1; exact (hc.symm hG).trans h1
  · intro h1; exact hc.trans h1

theorem mem_self_component (h : SValid n π) (t : Fin (n + 1)) : t ∈ component n π t := by
  rw [mem_component_iff h]; exact Relation.ReflTransGen.refl

/-- **The components form a noncrossing family.** -/
theorem ncFam_compFam (h : SValid n π) : NCFam (points n π) (compFam n π) := by
  have hG := matching_gray h
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨t, -, rfl⟩ := mem_compFam.mp hK
    exact ⟨ep0 n π t, (mem_points_component_iff h t _).mpr
      ⟨ep0_lt h (by omega), Relation.ReflTransGen.refl⟩⟩
  · intro K1 hK1 K2 hK2 hne
    obtain ⟨t1, -, rfl⟩ := mem_compFam.mp hK1
    obtain ⟨t2, -, rfl⟩ := mem_compFam.mp hK2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_points_component_iff h] at hx1 hx2
    exact hne (component_eq_of_conn h (hx1.2.trans (hx2.2.symm hG)))
  · intro K1 hK1 K2 hK2 hne x hx y hy
    obtain ⟨t1, -, rfl⟩ := mem_compFam.mp hK1
    obtain ⟨t2, -, rfl⟩ := mem_compFam.mp hK2
    rw [mem_points_component_iff h] at hx hy
    have hne' : ¬ Conn (2 * n + 2) (gray n π) (ep0 n π t1) (ep0 n π t2) :=
      fun hc => hne (component_eq_of_conn h hc)
    have hp1 : ep0 n π t1 < 2 * n + 2 := ep0_lt h (by omega)
    have hp2 : ep0 n π t2 < 2 * n + 2 := ep0_lt h (by omega)
    have hKU : ∀ z, z ∈ points n π (component n π t1) ↔
        z < 2 * n + 2 ∧ Conn (2 * n + 2) (gray n π) (ep0 n π t1) z :=
      fun z => mem_points_component_iff h t1 z
    have sx := sg_of_conn hG hp1 hp2 hne' _ hKU x hx.2
    have sy := sg_of_conn hG hp1 hp2 hne' _ hKU y hy.2
    have n0 : ep0 n π t2 ∉ points n π (component n π t1) := fun hm =>
      conn_disj hG hne' ((hKU _).mp hm).2 Relation.ReflTransGen.refl rfl
    have nx : x ∉ points n π (component n π t1) := fun hm =>
      conn_disj hG hne' ((hKU _).mp hm).2 hx.2 rfl
    have ny : y ∉ points n π (component n π t1) := fun hm =>
      conn_disj hG hne' ((hKU _).mp hm).2 hy.2 rfl
    exact (sx.symm.trans nx n0 ny sy)

theorem separates_iff {U V W : Finset (Fin (n + 1))} :
    Separates n π U V W ↔
      ∃ x ∈ points n π V, ∃ y ∈ points n π W, ¬ Sg (points n π U) x y := by
  unfold Separates
  constructor
  · rintro ⟨x, hx, y, hy, ⟨u1, hu1, a1, a2⟩, u2, hu2, a3⟩
    refine ⟨x, hx, y, hy, (not_sg_iff _ _ _).mpr ⟨⟨u1, hu1, a1, a2⟩, ⟨u2, hu2, a3⟩⟩⟩
  · rintro ⟨x, hx, y, hy, hn⟩
    obtain ⟨⟨u1, hu1, a1, a2⟩, ⟨u2, hu2, a3⟩⟩ := (not_sg_iff _ _ _).mp hn
    exact ⟨x, hx, y, hy, ⟨u1, hu1, a1, a2⟩, u2, hu2, a3⟩

/-- The hurdles of the statement are the leaves. -/
theorem isHurdle_iff (𝒱 : Finset (Finset (Fin (n + 1)))) (U : Finset (Fin (n + 1))) :
    IsHurdle n π 𝒱 U ↔ IsLeaf (points n π) 𝒱 U := by
  unfold IsHurdle IsLeaf
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨V, hV, W, hW, h1, h2, h3⟩
    exact ⟨V, hV, W, hW, h1, h2, Ne.symm h1, Ne.symm h2, separates_iff.mp h3⟩
  · rintro ⟨V, hV, W, hW, h1, h2, -, -, h3⟩
    exact ⟨V, hV, W, hW, h1, h2, separates_iff.mpr h3⟩

theorem hurdles_eq :
    hurdles n π = (leaves (points n π) (unorientedComponents n π)).card := by
  classical
  unfold hurdles leaves
  congr 1
  apply Finset.filter_congr
  intro U _
  exact isHurdle_iff _ _

theorem isFortress_iff :
    IsFortress n π ↔ IsFort (points n π) (unorientedComponents n π) := by
  classical
  unfold IsFortress IsFort IsSuperhurdle IsSuper
  rw [hurdles_eq]
  simp only [isHurdle_iff]

open Classical in
/-- The number of hurdles plus one for a fortress is `tau` of the unoriented components. -/
theorem hurdles_add_fort :
    hurdles n π + (if IsFortress n π then 1 else 0) =
      tau (points n π) (unorientedComponents n π) := by
  by_cases hF : IsFortress n π
  · simp only [hF, ↓reduceIte]
    rw [fort_tau (isFortress_iff.mp hF), hurdles_eq]
  · simp only [hF, ↓reduceIte]
    rw [not_fort_tau (fun h => hF (isFortress_iff.mpr h)), hurdles_eq]
    rfl

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
