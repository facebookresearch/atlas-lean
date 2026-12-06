/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedHomSnakeNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Exact coefficient quotient windows for a projective source

For an actual projective source object, every positive source Ext group is
zero. Its coefficient image is therefore zero in positive degrees, and the
mixed quotient has canonical target-Ext coordinates. Native Ext exactness
then proves both boundary exactness statements. The degree-zero middle
statement uses the earned native snake input.

Together these give exact five-arrow windows in every degree. They do not
assert that the initial degree-zero quotient map is monic, and do not make
the quotient into an unconditional delta functor. Neither `F X` nor the
target coefficient objects are assumed projective or injective.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian ComposableArrows

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G) (X : C) [Projective X]

/-- Source projectivity, rather than any target-projectivity assumption, kills the actual positive coefficient image. -/
theorem mixedImage_positive_eq_bot (Y : C) (n : ℕ) : mixedImage α X Y (n + 1) = ⊥ := by
  apply le_antisymm
  · rintro z ⟨a, rfl⟩
    rw [Ext.eq_zero_of_projective a, Ext.mapExactFunctor_zero, Ext.zero_comp]
    exact zero_mem _
  · exact bot_le

/-- The canonical positive-degree quotient reader is earned because the actual source group vanishes. -/
def mixedPositiveRead (Y : C) (n : ℕ) :
    MixedCokernel α X Y (n + 1) →+ Ext.{eD} (F.obj X) (G.obj Y) (n + 1) :=
  mixedDesc α X Y (n + 1) (AddMonoidHom.id _) (by
    intro a
    rw [Ext.eq_zero_of_projective a, Ext.mapExactFunctor_zero, Ext.zero_comp]
    rfl)

@[simp]
theorem mixedPositiveRead_mk (Y : C) (n : ℕ)
    (z : Ext.{eD} (F.obj X) (G.obj Y) (n + 1)) :
    mixedPositiveRead α X Y n (z : MixedCokernel α X Y (n + 1)) = z := rfl

/-- Positive mixed quotients have actual target-Ext coordinates, derived from the zero source image. -/
def mixedPositiveEquiv (Y : C) (n : ℕ) :
    MixedCokernel α X Y (n + 1) ≃+ Ext.{eD} (F.obj X) (G.obj Y) (n + 1) where
  toFun := mixedPositiveRead α X Y n
  invFun z := z
  left_inv q := by
    refine QuotientAddGroup.induction_on q (fun z => ?_)
    rfl
  right_inv z := rfl
  map_add' x y := (mixedPositiveRead α X Y n).map_add x y

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- Exactness at the homogeneous middle in positive degrees is native target Ext exactness in the earned quotient coordinates. -/
theorem covariantMixedMiddle_positive_exact (n : ℕ) :
    (covariantMixedMiddle α X S (n + 1)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  intro hq
  change postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero (n + 1))
    (z : MixedCokernel α X S.X₂ (n + 1)) = 0 at hq
  have hz := congrArg (mixedPositiveRead α X S.X₃ n) hq
  rw [postFromSourceMixed_mk, mixedPositiveRead_mk, map_zero,
    Ext.mapExactFunctor_mk₀] at hz
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₂ (hS.map_of_exact G) z hz
  refine ⟨(a : MixedCokernel α X S.X₁ (n + 1)), ?_⟩
  change postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero (n + 1)) _ = _
  rw [postFromSourceMixed_mk, Ext.mapExactFunctor_mk₀, ha]

/-- The middle statement in every degree uses the snake result at zero and the actual zero source image in positive degrees. -/
theorem covariantMixedMiddle_projective_exact (n : ℕ) :
    (covariantMixedMiddle α X S n).Exact := by
  cases n with
  | zero => exact covariantMixedMiddle_zero_exact hS X α
  | succ n => exact covariantMixedMiddle_positive_exact α X hS n

/-- Exactness entering the boundary is earned from native target Ext exactness and the vanishing positive source image. -/
theorem covariantMixedBeforeBoundary_projective_exact (n : ℕ) :
    (covariantMixedBeforeBoundary α X hS n (n + 1) rfl).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  intro hq
  change postFromSourceMixed α (X := X) hS.extClass rfl
    (z : MixedCokernel α X S.X₃ n) = 0 at hq
  have hz := congrArg (mixedPositiveRead α X S.X₁ n) hq
  rw [covariantMixedBoundary_mk hS X α n (n + 1) rfl,
    mixedPositiveRead_mk, map_zero] at hz
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ (hS.map_of_exact G) z rfl hz
  refine ⟨(a : MixedCokernel α X S.X₂ n), ?_⟩
  change postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero n) _ = _
  rw [postFromSourceMixed_mk, Ext.mapExactFunctor_mk₀, ha]

/-- Exactness leaving the boundary is the native target statement, with its positive term faithfully read in the canonical quotient coordinates. -/
theorem covariantMixedAfterBoundary_projective_exact (n : ℕ) :
    (covariantMixedAfterBoundary α X hS n (n + 1) rfl).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  intro hq
  change postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero (n + 1))
    (z : MixedCokernel α X S.X₁ (n + 1)) = 0 at hq
  have hz := congrArg (mixedPositiveRead α X S.X₂ n) hq
  rw [postFromSourceMixed_mk, mixedPositiveRead_mk, map_zero,
    Ext.mapExactFunctor_mk₀] at hz
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ (hS.map_of_exact G) z hz rfl
  refine ⟨(a : MixedCokernel α X S.X₃ n), ?_⟩
  change postFromSourceMixed α (X := X) hS.extClass rfl _ = _
  rw [covariantMixedBoundary_mk hS X α n (n + 1) rfl, ha]

/-- Every five-arrow quotient window is exact for the actual projective source object. This result does not add an initial zero or assert a globally exact quotient delta functor. -/
theorem covariantMixedWindow_projective_exact (n : ℕ) :
    (covariantMixedWindow hS X α n (n + 1) rfl).Exact :=
  exact_of_δ₀ (covariantMixedMiddle_projective_exact α X hS n).exact_toComposableArrows
    (exact_of_δ₀ (covariantMixedBeforeBoundary_projective_exact α X hS n).exact_toComposableArrows
      (exact_of_δ₀ (covariantMixedAfterBoundary_projective_exact α X hS n).exact_toComposableArrows
        (covariantMixedMiddle_positive_exact α X hS n).exact_toComposableArrows))

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
