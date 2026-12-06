/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Ulam's stationary splitting theorem

A stationary subset of the successor of an infinite cardinal has a partition into
stationary sets indexed by that successor. An Ulam matrix provides disjoint stationary
subsets in one row; putting the uncovered points into one part gives a partition.

## References

* J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 23, Theorem 23.12(i) (p. 420).
  Its proof uses the Ulam matrix argument of Theorem 23.11 (pp. 419–420).
  <https://euclid.colorado.edu/~monkd/full.pdf>.
-/

public section

namespace Ordinal

open Cardinal Set

universe u

private theorem exists_stationary_cover {α ι : Type u} [LinearOrder α] [Nonempty ι]
    {S : Set α} {p : ι → Set α} (hp : ∀ i, IsStationary (p i))
    (hsub : ∀ i, p i ⊆ S) (hd : Pairwise fun i j => Disjoint (p i) (p j)) :
    ∃ t : ι → Set α, (∀ i, IsStationary (t i)) ∧
      (Pairwise fun i j => Disjoint (t i) (t j)) ∧ (⋃ i, t i) = S := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let rem : Set α := S \ ⋃ i, p i
  let extra (i : ι) : Set α := if i = i₀ then rem else ∅
  have hExtra {i : ι} {x : α} (hx : x ∈ extra i) : i = i₀ ∧ x ∈ rem := by
    by_cases h : i = i₀
    · exact ⟨h, by simpa [extra, h] using hx⟩
    · simp [extra, h] at hx
  refine ⟨fun i => p i ∪ extra i, fun i => (hp i).mono Set.subset_union_left, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    change x ∈ p i ∨ x ∈ extra i at hx
    change x ∈ p j ∨ x ∈ extra j at hy
    rcases hx with hxi | hxi <;> rcases hy with hxj | hxj
    · exact Set.disjoint_left.mp (hd hij) hxi hxj
    · exact (hExtra hxj).2.2 (Set.mem_iUnion.mpr ⟨i, hxi⟩)
    · exact (hExtra hxi).2.2 (Set.mem_iUnion.mpr ⟨j, hxj⟩)
    · exact hij ((hExtra hxi).1.trans (hExtra hxj).1.symm)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact hsub i hi
      · exact (hExtra hi).2.1
    · intro hx
      by_cases h : x ∈ ⋃ i, p i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        exact ⟨i, Or.inl hi⟩
      · exact ⟨i₀, Or.inr (by simpa [extra] using (show x ∈ rem from ⟨hx, h⟩))⟩

/-- **Ulam's stationary splitting theorem.** Any stationary subset of the successor of an
infinite cardinal `κ` is the union of `κ⁺` pairwise disjoint stationary subsets. Both the ambient
well-order and the indexing type are `(Order.succ κ).ord.ToType`. -/
theorem exists_isStationary_partition_of_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {S : Set (Order.succ κ).ord.ToType} (hS : IsStationary S) :
    ∃ t : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType,
      (∀ i, IsStationary (t i)) ∧ (Pairwise fun i j => Disjoint (t i) (t j)) ∧ (⋃ i, t i) = S := by
  classical
  let α : Type u := (Order.succ κ).ord.ToType
  let β : Type u := κ.ord.ToType
  have hα : #α = Order.succ κ := Cardinal.mk_ord_toType _
  have hβ : #β = κ := Cardinal.mk_ord_toType _
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  have hcof : Order.cof α = Order.succ κ := (Ordinal.cof_toType _).trans hreg.cof_ord
  have hlt : κ < Order.succ κ := Order.lt_succ _
  have : Nonempty α := Ordinal.nonempty_toType_iff.mpr hreg.ord_pos.ne'
  have : NoMaxOrder α := Cardinal.noMaxOrder hreg.aleph0_le
  have hinj (ρ : α) : Nonempty (Set.Iio ρ ↪ β) := by
    apply (Cardinal.le_def _ _).mp
    rw [hβ]
    have hρ : #(Set.Iio ρ) < #α := Cardinal.mk_Iio_lt ρ (by rw [hα, Ordinal.type_toType])
    exact Order.le_of_lt_succ (hρ.trans_eq hα)
  let f (ρ : α) : Set.Iio ρ ↪ β := Classical.choice (hinj ρ)
  let A (ξ : β) (a : α) : Set α := {ρ | ∃ h : a < ρ, ρ ∈ S ∧ f ρ ⟨a, h⟩ = ξ}
  have hrow (ξ : β) : Pairwise fun a b => Disjoint (A ξ a) (A ξ b) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro ρ ⟨ha, _, hfa⟩ ⟨hb, _, hfb⟩
    exact hab (congrArg Subtype.val ((f ρ).injective (hfa.trans hfb.symm)))
  have hcolumn (a : α) : ∃ ξ : β, IsStationary (A ξ a) := by
    have hUnion : (⋃ ξ, A ξ a) = S ∩ Set.Ioi a := by
      ext ρ
      constructor
      · intro hx
        obtain ⟨_, h, hmem, _⟩ := Set.mem_iUnion.mp hx
        exact ⟨hmem, h⟩
      · rintro ⟨hmem, hlt⟩
        exact Set.mem_iUnion.mpr ⟨f ρ ⟨a, hlt⟩, hlt, hmem, rfl⟩
    have htail : IsStationary (S ∩ Set.Ioi a) := by
      intro C hC
      obtain ⟨x, hxs, hxc, hax⟩ := hS (hC.inter_Ioi a)
      exact ⟨x, ⟨hxs, hax⟩, hxc⟩
    have hnoncountable : Order.cof α ≠ ℵ₀ := by
      rw [hcof]
      exact (hκ.trans_lt hlt).ne'
    have hrows : Cardinal.lift.{u} #β < Cardinal.lift.{u} (Order.cof α) := by
      simpa only [Cardinal.lift_id, hβ, hcof] using hlt
    apply (isStationary_iUnion_iff (f := fun ξ : β => A ξ a) hnoncountable hrows).mp
    rwa [hUnion]
  choose c hc using hcolumn
  have hsmall : #β < (#α).ord.cof := by rwa [hβ, hα, hreg.cof_ord]
  obtain ⟨ξ, hF⟩ := Cardinal.infinite_pigeonhole c (hα ▸ hreg.aleph0_le) hsmall
  let F : Set α := c ⁻¹' {ξ}
  let e : α ≃ F := Classical.choice (Cardinal.eq.mp hF.symm)
  let p (i : α) := A ξ (e i : α)
  have hc' (i : α) : c (e i : α) = ξ := Set.mem_singleton_iff.mp (e i).property
  have hp (i : α) : IsStationary (p i) := by
    change IsStationary (A ξ (e i : α))
    rw [← hc' i]
    exact hc _
  have hsub (i : α) : p i ⊆ S := fun _ h => h.choose_spec.1
  have hd : Pairwise fun i j => Disjoint (p i) (p j) := by
    intro i j hij
    exact hrow ξ (fun h => hij (e.injective (Subtype.ext h)))
  exact exists_stationary_cover hp hsub hd

end Ordinal

end
