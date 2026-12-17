/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckEdgeExactSequence
import Mathlib.Tactic

/-!
# Edge sequences on mapped injective resolutions

The original mapped resolution `F(Iₓ)` is nonnegative. If `F` takes injective
objects to `G`-acyclic objects, its truncation edge sequence has terms

`RⁿG(R⁰F X) ⟶ Rⁿ(F ⋙ G) X ⟶ Hⁿ(RG τ≥1 F(Iₓ)) ⟶
  Rⁿ⁺¹G(R⁰F X) ⟶ Rⁿ⁺¹(F ⋙ G) X`.

The total terms use the mapped-resolution hyperderived comparison. The middle
term remains the hyperderived homology of the higher truncation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.InjectiveResolution

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- Localization of the original zero-extended mapped resolution is nonnegative. -/
instance mappedCochainPlus_Q_isGE_zero {X : C} (I : InjectiveResolution X) :
    ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)).IsGE 0 := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  haveI : (K.extend ComplexShape.embeddingUpNat).IsStrictlyGE 0 := by
    change (K.extend ComplexShape.embeddingUpNat).IsStrictlySupported
      (ComplexShape.embeddingUpIntGE 0)
    refine ⟨fun i hi => ?_⟩
    exact K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n => by
      simpa [ComplexShape.embeddingUpNat, ComplexShape.embeddingUpIntGE] using hi n)
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  change (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)).IsGE 0
  infer_instance

/-- The truncation edge sequence with its total terms read as `Rⁿ(F ⋙ G) X`. -/
def originalGrothendieckEdgeSequence
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) : ComposableArrows E 4 :=
  let A := (DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)
  let e₀ := (G.rightDerived n).mapIso (mappedCochainPlusHomologyIso F I 0)
  let e₁ := (G.rightDerived (n + 1)).mapIso (mappedCochainPlusHomologyIso F I 0)
  let eT₀ := originalHyperderivedCompositeIso F G hA I n
  let eT₁ := originalHyperderivedCompositeIso F G hA I (n + 1)
  mk₄ (e₀.inv ≫ G.grothendieckEdge A n ≫ eT₀.hom)
    (eT₀.inv ≫ G.grothendieckTailProjection A n)
    (G.grothendieckTransgression A n ≫ e₁.hom)
    (e₁.inv ≫ G.grothendieckEdge A (n + 1) ≫ eT₁.hom)

/-- The ordinary cohomology and composite readers identify the two edge sequences. -/
def originalGrothendieckEdgeSequenceIso
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    G.grothendieckEdgeSequence
        ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) n ≅
      originalGrothendieckEdgeSequence F G hA I n :=
  isoMk₄ ((G.rightDerived n).mapIso (mappedCochainPlusHomologyIso F I 0))
    (originalHyperderivedCompositeIso F G hA I n) (Iso.refl _)
    ((G.rightDerived (n + 1)).mapIso (mappedCochainPlusHomologyIso F I 0))
    (originalHyperderivedCompositeIso F G hA I (n + 1))
    (by simp [Functor.grothendieckEdgeSequence, originalGrothendieckEdgeSequence,
      Category.assoc])
    (by simp [Functor.grothendieckEdgeSequence, originalGrothendieckEdgeSequence,
      Category.assoc])
    (by simp [Functor.grothendieckEdgeSequence, originalGrothendieckEdgeSequence,
      Category.assoc])
    (by simp [Functor.grothendieckEdgeSequence, originalGrothendieckEdgeSequence,
      Category.assoc])

/-- The mapped-resolution edge sequence is exact under the source-injective acyclicity
condition. -/
theorem originalGrothendieckEdgeSequence_exact
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (originalGrothendieckEdgeSequence F G hA I n).Exact :=
  ComposableArrows.exact_of_iso (originalGrothendieckEdgeSequenceIso F G hA I n)
    (G.grothendieckEdgeSequence_exact
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) n)

end CategoryTheory.InjectiveResolution
