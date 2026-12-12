/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs

/-!
# Elementary facts about tilings and periodic tiling sets

Characterizations of `IsTiling` by existence and uniqueness of decompositions and of
`IsPeriodicTilingSet` by invariance under a subgroup of finite index, and the stability of
aperiodic tiling equations under translation, additive isomorphism and the passage from `G` to
`G × G'`. These are used in the reduction of T. Meyerovitch, S. Sanadhya and Y. Solomon,
*A note on reduction of tiling problems* (arXiv:2211.07140).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.LatticeLib

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-- `F` tiles `G` with tiling set `A` if and only if every element of `G` is a sum `a + f` with
`a ∈ A` and `f ∈ F`, and such a decomposition is unique. -/
theorem isTiling_iff {F A : Set G} :
    IsTiling F A ↔ (∀ z, ∃ a ∈ A, ∃ f ∈ F, a + f = z) ∧
      ∀ a ∈ A, ∀ a' ∈ A, ∀ f ∈ F, ∀ f' ∈ F, a + f = a' + f' → a = a' ∧ f = f' := by
  constructor
  · intro h
    refine ⟨fun z => ?_, fun a ha a' ha' f hf f' hf' he => ?_⟩
    · obtain ⟨⟨⟨a, ha⟩, ⟨f, hf⟩⟩, rfl⟩ := h.2 z
      exact ⟨a, ha, f, hf, rfl⟩
    · have := h.1 (a₁ := (⟨a, ha⟩, ⟨f, hf⟩)) (a₂ := (⟨a', ha'⟩, ⟨f', hf'⟩)) he
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
      exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨e1, e2⟩ := h2 _ x.1.2 _ y.1.2 _ x.2.2 _ y.2.2 hxy
      exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
    · obtain ⟨a, ha, f, hf, rfl⟩ := h1 z
      exact ⟨(⟨a, ha⟩, ⟨f, hf⟩), rfl⟩

/-- A set invariant under translation by a subgroup `H` of finite index is a finite union of
cosets of `H`. -/
theorem exists_finset_eq_add_of_invariant {A : Set G} (H : AddSubgroup G) [H.FiniteIndex]
    (hA : ∀ h ∈ H, ∀ a ∈ A, a + h ∈ A) : ∃ s : Finset G, A = s + H := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  refine ⟨(Finset.univ.filter fun q : G ⧸ H => ∃ a ∈ A, (a : G ⧸ H) = q).image
    Quotient.out, ?_⟩
  ext x
  simp only [Set.mem_add, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    refine ⟨Quotient.out (x : G ⧸ H), ⟨_, ⟨x, hx, rfl⟩, rfl⟩, -Quotient.out (x : G ⧸ H) + x,
      ?_, by abel⟩
    have := QuotientAddGroup.mk_out_eq_add H x
    obtain ⟨h, hh⟩ := this
    rw [hh]
    simp
  · rintro ⟨_, ⟨q, ⟨a, ha, rfl⟩, rfl⟩, h, hh, rfl⟩
    have h1 : -a + Quotient.out (a : G ⧸ H) ∈ H :=
      (QuotientAddGroup.eq).mp (QuotientAddGroup.out_eq' (a : G ⧸ H)).symm
    have := hA _ (H.add_mem h1 hh) a ha
    convert this using 1
    abel

/-- A set is a periodic tiling set if and only if it is invariant under translation by some
subgroup of finite index. -/
theorem isPeriodicTilingSet_iff {A : Set G} :
    IsPeriodicTilingSet A ↔ ∃ H : AddSubgroup G, H.FiniteIndex ∧ ∀ h ∈ H, ∀ a ∈ A, a + h ∈ A := by
  constructor
  · rintro ⟨H, hH, s, rfl⟩
    refine ⟨H, hH, fun h hh a ha => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    exact ⟨x, hx, y + h, H.add_mem hy hh, by beta_reduce; abel⟩
  · rintro ⟨H, hH, hA⟩
    exact ⟨H, hH, exists_finset_eq_add_of_invariant H hA⟩

variable {G' : Type*} [AddCommGroup G']

/-- Tilings are transported by additive isomorphisms. -/
theorem isTiling_image {F A : Set G} (e : G ≃+ G') (h : IsTiling F A) :
    IsTiling (e '' F) (e '' A) := by
  rw [isTiling_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨a, ha, f, hf, he⟩ := h1 (e.symm z)
    exact ⟨e a, ⟨a, ha, rfl⟩, e f, ⟨f, hf, rfl⟩, by rw [← map_add, he]; simp⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ he
    rw [← map_add, ← map_add] at he
    obtain ⟨r1, r2⟩ := h2 a ha a' ha' f hf f' hf' (e.injective he)
    exact ⟨by rw [r1], by rw [r2]⟩

/-- Periodic tiling sets are transported by additive isomorphisms. -/
theorem isPeriodicTilingSet_image {A : Set G} (e : G ≃+ G') (h : IsPeriodicTilingSet A) :
    IsPeriodicTilingSet (e '' A) := by
  rw [isPeriodicTilingSet_iff] at h ⊢
  obtain ⟨H, hH, hA⟩ := h
  refine ⟨H.comap e.symm.toAddMonoidHom, inferInstance, fun h hh a ha => ?_⟩
  obtain ⟨a, ha, rfl⟩ := ha
  refine ⟨a + e.symm h, hA _ hh a ha, ?_⟩
  simp

/-- Aperiodic tiling equations are transported by additive isomorphisms. -/
theorem IsAperiodicTilingEquation.image {F : Set G} (e : G ≃+ G')
    (h : IsAperiodicTilingEquation F) : IsAperiodicTilingEquation (e '' F) := by
  obtain ⟨⟨A, hA⟩, hap⟩ := h
  refine ⟨⟨e '' A, isTiling_image e hA⟩, fun A' hA' hper => ?_⟩
  have h1 := isTiling_image e.symm hA'
  have h2 := isPeriodicTilingSet_image e.symm hper
  rw [← Set.image_comp] at h1
  simp only [AddEquiv.symm_comp_self, Set.image_id] at h1
  exact hap _ h1 h2

/-- Aperiodic tiling equations are invariant under translation of the tile. -/
theorem IsAperiodicTilingEquation.translate {F : Set G} (t : G)
    (h : IsAperiodicTilingEquation F) : IsAperiodicTilingEquation ((· + t) '' F) := by
  obtain ⟨⟨A, hA⟩, hap⟩ := h
  have key : ∀ (F A : Set G) (t : G), IsTiling F A →
      IsTiling ((· + t) '' F) ((· + -t) '' A) := by
    intro F A t hA
    rw [isTiling_iff] at hA ⊢
    obtain ⟨h1, h2⟩ := hA
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨a, ha, f, hf, he⟩ := h1 z
      exact ⟨a + -t, ⟨a, ha, rfl⟩, f + t, ⟨f, hf, rfl⟩, by rw [← he]; abel⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ he
      obtain ⟨r1, r2⟩ := h2 a ha a' ha' f hf f' hf' (by
        have : a + -t + (f + t) = a + f := by abel
        have h' : a' + -t + (f' + t) = a' + f' := by abel
        rw [← this, ← h']; exact he)
      exact ⟨by rw [r1], by rw [r2]⟩
  refine ⟨⟨_, key F A t hA⟩, fun A' hA' hper => ?_⟩
  have h1 := key _ A' (-t) hA'
  rw [← Set.image_comp] at h1
  have e1 : ((· + -t) ∘ (· + t)) = (id : G → G) := by funext x; simp
  have e2 : (· + - -t) '' A' = (· + t) '' A' := by simp
  rw [e1, Set.image_id, e2] at h1
  refine hap _ h1 ?_
  rw [isPeriodicTilingSet_iff] at hper ⊢
  obtain ⟨H, hH, hA⟩ := hper
  refine ⟨H, hH, fun h hh a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨b + h, hA h hh b hb, by beta_reduce; abel⟩

/-- An aperiodic tile `F ⊆ G` gives the aperiodic tile `F × {0} ⊆ G × G'`: a periodic tiling of
`G × G'` restricts to a periodic tiling of the slice `G × {0}`. -/
theorem IsAperiodicTilingEquation.prod_zero {F : Set G} (h : IsAperiodicTilingEquation F) :
    IsAperiodicTilingEquation ((fun f => ((f, 0) : G × G')) '' F) := by
  obtain ⟨⟨A, hA⟩, hap⟩ := h
  rw [isTiling_iff] at hA
  obtain ⟨h1, h2⟩ := hA
  refine ⟨⟨A ×ˢ Set.univ, ?_⟩, fun A' hA' hper => ?_⟩
  · rw [isTiling_iff]
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨a, ha, f, hf, he⟩ := h1 z.1
      exact ⟨(a, z.2), ⟨ha, trivial⟩, (f, 0), ⟨f, hf, rfl⟩, by ext <;> simp [← he]⟩
    · rintro a ⟨ha, -⟩ a' ⟨ha', -⟩ _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ he
      have e1 : a.1 + f = a'.1 + f' := congrArg Prod.fst he
      have e2 : a.2 = a'.2 := by simpa using congrArg Prod.snd he
      obtain ⟨r1, r2⟩ := h2 _ ha _ ha' _ hf _ hf' e1
      exact ⟨Prod.ext r1 e2, by rw [r2]⟩
  · rw [isTiling_iff] at hA'
    obtain ⟨k1, k2⟩ := hA'
    have slice : IsTiling F {x | (x, (0 : G')) ∈ A'} := by
      rw [isTiling_iff]
      refine ⟨fun z => ?_, ?_⟩
      · obtain ⟨a, ha, _, ⟨f, hf, rfl⟩, he⟩ := k1 (z, 0)
        have ea : a.2 = 0 := by simpa using congrArg Prod.snd he
        refine ⟨a.1, ?_, f, hf, by simpa using congrArg Prod.fst he⟩
        change (a.1, (0 : G')) ∈ A'
        rw [← ea]; exact ha
      · intro a ha a' ha' f hf f' hf' he
        obtain ⟨r1, r2⟩ := k2 _ ha _ ha' (f, 0) ⟨f, hf, rfl⟩ (f', 0) ⟨f', hf', rfl⟩
          (by ext <;> simp [he])
        exact ⟨by simpa using congrArg Prod.fst r1, by simpa using congrArg Prod.fst r2⟩
    refine hap _ slice ?_
    rw [isPeriodicTilingSet_iff] at hper ⊢
    obtain ⟨H, hH, hA⟩ := hper
    refine ⟨H.comap (AddMonoidHom.inl G G'), inferInstance, fun h hh a ha => ?_⟩
    have := hA _ hh _ ha
    simpa using this

end MathlibExt.Combinatorics.PeriodicTiling.LatticeLib
