/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Group

/-!
# Products of large subsets of a subgroup and a coset

If `A ⊆ a H` and `B ⊆ H b` for a finite subgroup `H` with `#A + #B > #H`, then
`a H b ⊆ A * B`: for `h ∈ H` the translates `a⁻¹ A` and `h (B b⁻¹)⁻¹` are subsets of `H` of total
size more than `#H`, so they meet. Applying this to the four products of `S₁⁻¹, S₂⁻¹` with
`S₁, S₂`, where `S₁ ⊆ H` and `S₂ ⊆ H v` each have more than `#H / 2` elements, identifies
`(S₁ ∪ S₂)⁻¹ * (S₁ ∪ S₂)` with `H ∪ H v ∪ v⁻¹ H ∪ v⁻¹ H v`.

## Main results

* `Subgroup.inv_mul_union_eq_of_card_lt_two_mul`: the product set identity.
-/

@[expose] public section

open Finset
open scoped Pointwise

private lemma mul_mul_mem_mul_of_card_lt {G : Type*} [Group G]
    (H : Subgroup G) [Fintype ↥H] (a b : G)
    (A B : Finset G)
    (hA : ∀ x ∈ A, a⁻¹ * x ∈ (H : Set G))
    (hB : ∀ y ∈ B, y * b⁻¹ ∈ (H : Set G))
    (hcard : Fintype.card ↥H < A.card + B.card)
    (h₀ : G) (hh₀ : h₀ ∈ (H : Set G)) :
    a * h₀ * b ∈ (↑A : Set G) * (↑B : Set G) := by
  classical
  let A' := A.image (a⁻¹ * ·)
  let C := B.image (fun y => h₀ * (y * b⁻¹)⁻¹)
  have hA'card : A'.card = A.card :=
    Finset.card_image_of_injective _ fun _ _ h => mul_left_cancel h
  have hCcard : C.card = B.card := by
    apply Finset.card_image_of_injective
    intro y₁ y₂ heq
    have h1 : (y₁ * b⁻¹)⁻¹ = (y₂ * b⁻¹)⁻¹ := mul_left_cancel heq
    exact mul_right_cancel (inv_injective h1)
  have hA'sub : A' ⊆ (H : Set G).toFinset := by
    intro z hz; rw [Set.mem_toFinset]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hA x hx
  have hCsub : C ⊆ (H : Set G).toFinset := by
    intro z hz; rw [Set.mem_toFinset]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact H.mul_mem hh₀ (H.inv_mem (hB y hy))
  have hinter : (A' ∩ C).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := Finset.card_le_card (Finset.union_subset hA'sub hCsub)
    have h2 : (A' ∪ C).card = A'.card + C.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty)
    have h3 : (H : Set G).toFinset.card = Fintype.card ↥H := by
      rw [Set.toFinset_card]; rfl
    omega
  obtain ⟨p, hp⟩ := hinter
  rw [Finset.mem_inter] at hp
  obtain ⟨x, hxA, hpx⟩ := Finset.mem_image.mp hp.1
  obtain ⟨y, hyB, hpy⟩ := Finset.mem_image.mp hp.2
  have hxy : x * y = a * h₀ * b := by
    have heq : a⁻¹ * x = h₀ * (y * b⁻¹)⁻¹ := hpx.trans hpy.symm
    calc x * y = a * (a⁻¹ * x) * y := by group
      _ = a * (h₀ * (y * b⁻¹)⁻¹) * y := by rw [heq]
      _ = a * h₀ * b := by group
  exact Set.mem_mul.mpr ⟨x, Finset.mem_coe.mpr hxA, y, Finset.mem_coe.mpr hyB, hxy⟩

private lemma lift_product {G : Type*} [Group G]
    (S₁ S₂ A B : Finset G)
    (hA : ∀ x ∈ A, x⁻¹ ∈ (↑S₁ : Set G) ∪ (↑S₂ : Set G))
    (hB : (↑B : Set G) ⊆ (↑S₁ : Set G) ∪ (↑S₂ : Set G))
    {z : G} (hz : z ∈ (↑A : Set G) * (↑B : Set G)) :
    z ∈ ((↑S₁ : Set G) ∪ ↑S₂)⁻¹ * ((↑S₁ : Set G) ∪ ↑S₂) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp hz
  exact Set.mem_mul.mpr ⟨x, Set.mem_inv.mpr (hA x (Finset.mem_coe.mp hx)), y, hB hy, hxy⟩

/-- Let `H` be a finite subgroup, `v ∉ H`, `S₁ ⊆ H` and `S₂ ⊆ H * {v}` with `#H < 2 * #S₁` and
`#H < 2 * #S₂`. Then `(S₁ ∪ S₂)⁻¹ * (S₁ ∪ S₂) = H ∪ H v ∪ v⁻¹ H ∪ v⁻¹ H v`. -/
theorem Subgroup.inv_mul_union_eq_of_card_lt_two_mul {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (v : G) (S₁ S₂ : Finset G)
    (hS₁ : (S₁ : Set G) ⊆ H) (hS₂ : (S₂ : Set G) ⊆ (H : Set G) * {v})
    (hcard1 : Fintype.card H < 2 * #S₁) (hcard2 : Fintype.card H < 2 * #S₂) :
    ((S₁ : Set G) ∪ S₂)⁻¹ * ((S₁ : Set G) ∪ S₂) =
      (H : Set G) ∪ ((H : Set G) * {v}) ∪ ({v⁻¹} * (H : Set G)) ∪ ({v⁻¹} * (H : Set G) * {v}) := by
  classical
  have hS₂_decomp : ∀ y, y ∈ (↑S₂ : Set G) → ∃ h ∈ (H : Set G), y = h * v := by
    intro y hy
    obtain ⟨h, hh, v', hv', heq⟩ := Set.mem_mul.mp (hS₂ hy)
    rw [Set.mem_singleton_iff] at hv'; subst hv'
    exact ⟨h, hh, heq.symm⟩
  ext z; constructor
  · intro hz
    obtain ⟨u, hu, w, hw, huw⟩ := Set.mem_mul.mp hz
    rw [Set.mem_inv] at hu
    rcases hu with hu₁ | hu₂ <;> rcases hw with hw₁ | hw₂
    · refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ?_))
      rw [← huw]
      exact H.mul_mem (by have := H.inv_mem (hS₁ hu₁); rwa [inv_inv] at this) (hS₁ hw₁)
    · refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ?_))
      obtain ⟨h₂, hh₂, hw_eq⟩ := hS₂_decomp w hw₂
      rw [← huw, hw_eq]
      exact Set.mem_mul.mpr ⟨u * h₂,
        H.mul_mem (by have := H.inv_mem (hS₁ hu₁); rwa [inv_inv] at this) hh₂,
        v, Set.mem_singleton_iff.mpr rfl, by group⟩
    · refine Set.mem_union_left _ (Set.mem_union_right _ ?_)
      obtain ⟨h₁, hh₁, hu_eq⟩ := hS₂_decomp (u⁻¹) hu₂
      have hu_val : u = v⁻¹ * h₁⁻¹ := by
        have := congr_arg (·⁻¹) hu_eq
        simp only [inv_inv, mul_inv_rev] at this; exact this
      rw [← huw, hu_val]
      exact Set.mem_mul.mpr ⟨v⁻¹, Set.mem_singleton_iff.mpr rfl,
        h₁⁻¹ * w, H.mul_mem (H.inv_mem hh₁) (hS₁ hw₁), by group⟩
    · refine Set.mem_union_right _ ?_
      obtain ⟨h₁, hh₁, hu_eq⟩ := hS₂_decomp (u⁻¹) hu₂
      obtain ⟨h₂, hh₂, hw_eq⟩ := hS₂_decomp w hw₂
      have hu_val : u = v⁻¹ * h₁⁻¹ := by
        have := congr_arg (·⁻¹) hu_eq
        simp only [inv_inv, mul_inv_rev] at this; exact this
      rw [← huw, hu_val, hw_eq]
      refine Set.mem_mul.mpr ⟨v⁻¹ * (h₁⁻¹ * h₂), Set.mem_mul.mpr ⟨v⁻¹,
        Set.mem_singleton_iff.mpr rfl, h₁⁻¹ * h₂, H.mul_mem (H.inv_mem hh₁) hh₂, rfl⟩,
        v, Set.mem_singleton_iff.mpr rfl, by group⟩
  · intro hz
    have hS₁inv_left : ∀ x ∈ S₁⁻¹, (1 : G)⁻¹ * x ∈ (H : Set G) := by
      intro x hx; rw [inv_one, one_mul]
      obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
      exact H.inv_mem (hS₁ (Finset.mem_coe.mpr hy))
    have hS₂inv_left : ∀ x ∈ S₂⁻¹, (v⁻¹)⁻¹ * x ∈ (H : Set G) := by
      intro x hx; rw [inv_inv]
      obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
      obtain ⟨h, hh, heq⟩ := hS₂_decomp y (Finset.mem_coe.mpr hy)
      have : v * y⁻¹ = h⁻¹ := by subst heq; group
      rw [this]; exact H.inv_mem hh
    have hS₁_right : ∀ y ∈ S₁, y * (1 : G)⁻¹ ∈ (H : Set G) := by
      intro y hy; rw [inv_one, mul_one]; exact hS₁ (Finset.mem_coe.mpr hy)
    have hS₂_right : ∀ y ∈ S₂, y * v⁻¹ ∈ (H : Set G) := by
      intro y hy
      obtain ⟨h, hh, heq⟩ := hS₂_decomp y (Finset.mem_coe.mpr hy)
      have : y * v⁻¹ = h := by subst heq; group
      rw [this]; exact hh
    have hS₁inv_lift : ∀ x ∈ S₁⁻¹, x⁻¹ ∈ (↑S₁ : Set G) ∪ (↑S₂ : Set G) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
      simp only [inv_inv]
      exact Set.mem_union_left _ (Finset.mem_coe.mpr hy)
    have hS₂inv_lift : ∀ x ∈ S₂⁻¹, x⁻¹ ∈ (↑S₁ : Set G) ∪ (↑S₂ : Set G) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
      simp only [inv_inv]
      exact Set.mem_union_right _ (Finset.mem_coe.mpr hy)
    rcases hz with ((hz₁ | hz₂) | hz₃) | hz₄
    · have hfolk := mul_mul_mem_mul_of_card_lt H 1 1 S₁⁻¹ S₁ hS₁inv_left hS₁_right
        (by rw [Finset.card_inv]; omega) z hz₁
      simp only [one_mul, mul_one] at hfolk
      exact lift_product S₁ S₂ S₁⁻¹ S₁ hS₁inv_lift Set.subset_union_left hfolk
    · obtain ⟨h₀, hh₀, v', hv', heq⟩ := Set.mem_mul.mp hz₂
      simp only [Set.mem_singleton_iff] at hv'; rw [hv'] at heq
      have hfolk := mul_mul_mem_mul_of_card_lt H 1 v S₁⁻¹ S₂ hS₁inv_left hS₂_right
        (by rw [Finset.card_inv]; omega) h₀ hh₀
      simp only [one_mul] at hfolk
      rw [heq] at hfolk
      exact lift_product S₁ S₂ S₁⁻¹ S₂ hS₁inv_lift Set.subset_union_right hfolk
    · obtain ⟨a', ha', h₀, hh₀, heq⟩ := Set.mem_mul.mp hz₃
      simp only [Set.mem_singleton_iff] at ha'; rw [ha'] at heq
      have hfolk := mul_mul_mem_mul_of_card_lt H v⁻¹ 1 S₂⁻¹ S₁ hS₂inv_left hS₁_right
        (by rw [Finset.card_inv]; omega) h₀ hh₀
      simp only [mul_one] at hfolk
      rw [heq] at hfolk
      exact lift_product S₁ S₂ S₂⁻¹ S₁ hS₂inv_lift Set.subset_union_left hfolk
    · obtain ⟨a', ha', b', hb', heq_outer⟩ := Set.mem_mul.mp hz₄
      simp only [Set.mem_singleton_iff] at hb'; rw [hb'] at heq_outer
      obtain ⟨c', hc', h₀, hh₀, heq_inner⟩ := Set.mem_mul.mp ha'
      simp only [Set.mem_singleton_iff] at hc'; rw [hc'] at heq_inner
      have hfolk := mul_mul_mem_mul_of_card_lt H v⁻¹ v S₂⁻¹ S₂ hS₂inv_left hS₂_right
        (by rw [Finset.card_inv]; omega) h₀ hh₀
      have hz_eq : v⁻¹ * h₀ * v = z := by rw [heq_inner]; exact heq_outer
      rw [hz_eq] at hfolk
      exact lift_product S₁ S₂ S₂⁻¹ S₂ hS₂inv_lift Set.subset_union_right hfolk
