/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.EpiMono
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMittagLeffler

/-!
# Images and Mittag-Leffler in actual inverse systems of exact rows

A commuting map into an exact short complex has middle image equal to
the image of its target first map when its left component is epimorphic
and its right component is zero. Only target exactness is needed.

For an actual inverse functor of exact short complexes, epimorphic left
transitions and eventually-zero right transitions therefore earn stable
middle images. The existing native range-stabilization criterion gives
Mittag-Leffler of the actual middle projection. Constant left objects
with their identity transitions are a special case. No middle ML,
Milnor vanishing or desired isomorphism is supplied as an input.
The carrier universe of the abelian groups remains arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

namespace CategoryTheory.ShortComplex

namespace Hom

variable {S T : ShortComplex AddCommGrpCat.{w}}

/-- Actual commuting components, exactness at the target middle object,
an epimorphic left component and a zero right component earn the equality
of the two actual middle images. -/
theorem ab_range_τ₂_eq_range_f_of_epi_left_of_zero_right (φ : S ⟶ T)
    (hT : T.Exact) [Epi φ.τ₁] (hzero : φ.τ₃ = 0) :
    Set.range φ.τ₂ = Set.range T.f := by
  have hcomp : φ.τ₂ ≫ T.g = 0 := by
    rw [φ.comm₂₃, hzero, comp_zero]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : T.g (φ.τ₂ x) = 0 := by
      change (φ.τ₂ ≫ T.g) x = 0
      rw [hcomp]
      rfl
    exact (T.ab_exact_iff).1 hT _ hx
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective φ.τ₁).1 inferInstance x
    refine ⟨S.f y, ?_⟩
    simpa only [ConcreteCategory.comp_apply, hy] using
      (ConcreteCategory.congr_hom φ.comm₁₂ y).symm

end Hom

/-- In an actual inverse diagram of exact rows, epimorphic left maps
and eventually-zero right maps earn native ML of the middle diagram.
The common image is the image of the original first map at each target. -/
theorem ab_middle_isSequentialMittagLeffler_of_epi_left_of_eventually_zero_right
    (S : ℕᵒᵖ ⥤ ShortComplex AddCommGrpCat.{w})
    (hexact : ∀ j : ℕ, (S.obj (Opposite.op j)).Exact)
    (hleft : ∀ j k : ℕ, ∀ hjk : j ≤ k,
      Epi ((S.map (homOfLE hjk).op).τ₁))
    (hright : ∀ j : ℕ, ∃ N : ℕ, ∃ hjN : j ≤ N, ∀ k : ℕ, ∀ hNk : N ≤ k,
      (S.map (homOfLE (hjN.trans hNk)).op).τ₃ = 0) :
    (S ⋙ (ShortComplex.π₂ : ShortComplex AddCommGrpCat.{w} ⥤
      AddCommGrpCat.{w})).IsSequentialMittagLeffler := by
  apply (Functor.isSequentialMittagLeffler_iff_range_stabilizes _).2
  intro j
  obtain ⟨N, hjN, hN⟩ := hright j
  refine ⟨N, hjN, ?_⟩
  intro k hNk
  letI := hleft j k (hjN.trans hNk)
  letI := hleft j N hjN
  change Set.range ((S.map (homOfLE (hjN.trans hNk)).op).τ₂) =
    Set.range ((S.map (homOfLE hjN).op).τ₂)
  rw [Hom.ab_range_τ₂_eq_range_f_of_epi_left_of_zero_right
      (S.map (homOfLE (hjN.trans hNk)).op) (hexact j) (hN k hNk),
    Hom.ab_range_τ₂_eq_range_f_of_epi_left_of_zero_right
      (S.map (homOfLE hjN).op) (hexact j) (hN N le_rfl)]

end CategoryTheory.ShortComplex
