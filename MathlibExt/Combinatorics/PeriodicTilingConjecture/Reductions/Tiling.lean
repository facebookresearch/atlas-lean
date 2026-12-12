/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs

/-!
# Elementary facts about tilings of abelian groups

An existence-and-uniqueness description of `IsTiling`, transport of tilings along additive
isomorphisms, and images of periodic tiling sets under surjective homomorphisms. These are used in
the reductions of Sections 3 and 4 of R. Greenfeld and T. Tao, *A counterexample to the periodic
tiling conjecture*, Ann. of Math. 200 (2024).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Reductions

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

open scoped Pointwise

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- `F` tiles `G` with tiling set `A` if and only if every `g ∈ G` is `a + f` with `a ∈ A` and
`f ∈ F`, and `a + f = a' + f'` with `a, a' ∈ A`, `f, f' ∈ F` forces `a = a'`. -/
theorem isTiling_iff {F A : Set G} : IsTiling F A ↔
    (∀ g, ∃ a ∈ A, ∃ f ∈ F, a + f = g) ∧
      ∀ a ∈ A, ∀ f ∈ F, ∀ a' ∈ A, ∀ f' ∈ F, a + f = a' + f' → a = a' := by
  unfold IsTiling
  rw [AddSubgroup.isComplement_iff_existsUnique]
  constructor
  · intro h
    refine ⟨fun g => ?_, fun a ha f hf a' ha' f' hf' he => ?_⟩
    · obtain ⟨⟨⟨a, ha⟩, ⟨f, hf⟩⟩, e, -⟩ := h g
      exact ⟨a, ha, f, hf, e⟩
    · obtain ⟨x, -, hx⟩ := h (a + f)
      have h1 := hx ⟨⟨a, ha⟩, ⟨f, hf⟩⟩ rfl
      have h2 := hx ⟨⟨a', ha'⟩, ⟨f', hf'⟩⟩ he.symm
      have := congrArg (fun p : A × F => (p.1 : G)) (h1.trans h2.symm)
      exact this
  · rintro ⟨hex, huniq⟩ g
    obtain ⟨a, ha, f, hf, e⟩ := hex g
    refine ⟨⟨⟨a, ha⟩, ⟨f, hf⟩⟩, e, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨f', hf'⟩⟩ e'
    have h1 : a' = a := huniq a' ha' f' hf' a ha f hf (e'.trans e.symm)
    subst h1
    have h2 : f' = f := add_left_cancel (e'.trans e.symm)
    subst h2
    rfl

/-- A tiling is transported along an additive isomorphism. -/
theorem IsTiling.image_addEquiv (e : G ≃+ G') {F A : Set G} (h : IsTiling F A) :
    IsTiling (e '' F) (e '' A) := by
  rw [isTiling_iff] at h ⊢
  obtain ⟨hex, huniq⟩ := h
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨a, ha, f, hf, hg⟩ := hex (e.symm g)
    exact ⟨e a, ⟨a, ha, rfl⟩, e f, ⟨f, hf, rfl⟩, by rw [← map_add, hg, e.apply_symm_apply]⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨f, hf, rfl⟩ _ ⟨a', ha', rfl⟩ _ ⟨f', hf', rfl⟩ he
    rw [← map_add, ← map_add] at he
    rw [huniq a ha f hf a' ha' f' hf' (e.injective he)]

/-- The image of a periodic tiling set under a surjective homomorphism is periodic. -/
theorem IsPeriodicTilingSet.image_of_surjective (φ : G →+ G') (hφ : Function.Surjective φ)
    {A : Set G} (h : IsPeriodicTilingSet A) : IsPeriodicTilingSet (φ '' A) := by
  classical
  obtain ⟨H, hH, s, rfl⟩ := h
  refine ⟨H.map φ, AddSubgroup.FiniteIndex.map_of_surjective H hφ, s.image φ, ?_⟩
  rw [Set.image_add, Finset.coe_image, AddSubgroup.coe_map]

end MathlibExt.Combinatorics.PeriodicTiling.Reductions
