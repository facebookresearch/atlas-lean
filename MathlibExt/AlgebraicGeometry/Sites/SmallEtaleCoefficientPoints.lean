/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean
https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2026 Joël Riou. Authors: Christian Merten, Joël Riou.
Released under Apache 2.0 license as described in that repository's LICENSE.
Modifications: the geometric fiber is lifted to the coefficient universe;
the affine-neighborhood smallness proof is retained at that universe.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Elements

/-!
# Geometric étale points at an independent coefficient universe

A geometric point of a scheme in universe `u` gives a point with fiber in
`Type (max u w)`. Its neighborhood category is initially small at that same
universe: every neighborhood admits an affine refinement, and affine étale
objects have an essentially small model in universe `u`.

Only the fiber values are lifted. The scheme, separably closed field and
geometric-point morphism retain their original universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- The geometric fiber, lifted to the independent coefficient universe. -/
def smallEtaleCoefficientFiber.{w} {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    S.Etale ⥤ Type (max u w) :=
  (pointSmallEtale s).fiber ⋙ uliftFunctor.{w, u}

/-- The geometric point with fiber in the common coefficient universe.
Affine refinements prove the required initial smallness. -/
def coefficientPointSmallEtale.{w} {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    (smallEtaleTopology S).Point.{max u w} := by
  have : EssentiallySmall.{max u w} S.AffineEtale := by
    let e := equivSmallModel.{u} S.AffineEtale
    exact EssentiallySmall.mk'
      (e.trans (AsSmall.equiv : SmallModel.{u} S.AffineEtale ≌
        AsSmall.{w} (SmallModel.{u} S.AffineEtale)))
  have : PreservesFiniteLimits (smallEtaleCoefficientFiber.{u, w} s) := by
    dsimp only [smallEtaleCoefficientFiber]
    infer_instance
  have : HasFiniteLimits (smallEtaleCoefficientFiber.{u, w} s).Elements :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have : IsCofiltered (smallEtaleCoefficientFiber.{u, w} s).Elements :=
    IsCofiltered.of_hasFiniteLimits _
  exact
    { fiber := smallEtaleCoefficientFiber.{u, w} s
      isCofiltered := inferInstance
      initiallySmall := by
        let affineElements := Functor.Elements.precomp (AffineEtale.Spec S)
          (smallEtaleCoefficientFiber.{u, w} s)
        have : EssentiallySmall.{max u w}
            ((AffineEtale.Spec S) ⋙ (smallEtaleCoefficientFiber.{u, w} s)).Elements :=
          inferInstance
        have : ObjectProperty.EssentiallySmall.{max u w} affineElements.essImage :=
          inferInstance
        have : LocallySmall.{max u w}
            (smallEtaleCoefficientFiber.{u, w} s).Elements := locallySmall_max
        have : EssentiallySmall.{max u w} affineElements.essImage.FullSubcategory :=
          inferInstance
        have hP : ∀ x, ∃ y, affineElements.essImage y ∧ Nonempty (y ⟶ x) := by
          intro x
          induction x with
          | @mk X x =>
            cases X with
            | _ Y f =>
              rcases x with ⟨x⟩
              obtain ⟨y, hy, rfl⟩ := Over.homMk_surjective x
              dsimp at y hy
              obtain ⟨R, j, _, y', rfl⟩ : ∃ (R : CommRingCat) (j : Spec (.of R) ⟶ Y)
                  (_ : IsOpenImmersion j) (y' : _ ⟶ _), y' ≫ j = y := by
                obtain ⟨R, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
                  (x := y.base default) (U := ⊤) (by simp)
                refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j y ?_⟩
                rintro _ ⟨a, rfl⟩
                rwa [Subsingleton.elim a default]
              exact ⟨_,
                ⟨Functor.elementsMk _ (AffineEtale.mk (j ≫ f))
                    (ULift.up (Over.homMk y')), ⟨Iso.refl _⟩⟩,
                ⟨⟨MorphismProperty.Over.homMk j rfl (by trivial), by
                  apply ULift.ext
                  cat_disch⟩⟩⟩
        have : Functor.Initial affineElements.essImage.ι := by
          apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
          intro x
          obtain ⟨y, hy, h⟩ := hP x
          exact ⟨⟨y, hy⟩, h⟩
        exact initiallySmall_of_initial_of_essentiallySmall affineElements.essImage.ι
      jointly_surjective R hR x := by
        obtain ⟨Y, f, hf, y, hy⟩ :=
          (pointSmallEtale s).jointly_surjective R hR x.down
        refine ⟨Y, f, hf, ULift.up y, ?_⟩
        apply ULift.ext
        exact hy }

/-- At an étale object `V`, the coefficient-point fiber is the `ULift`
of `(pointSmallEtale s).fiber.obj V`. -/
theorem coefficientPointSmallEtale_fiber_obj.{w} {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (V : S.Etale) :
    (coefficientPointSmallEtale.{u, w} s).fiber.obj V =
      ULift.{w} ((pointSmallEtale s).fiber.obj V) := rfl

/-- A lifted fiber element `t` at `V` maps to a point of `V` above `s₀`,
by applying `pointSmallEtaleFiberObjToPreimage` to `t.down`. -/
def coefficientPointSmallEtaleFiberToPreimage.{w} {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {s₀ : S} (hs₀ : s default = s₀) {V : S.Etale}
    (t : (coefficientPointSmallEtale.{u, w} s).fiber.obj V) :
    V.hom ⁻¹' {s₀} :=
  pointSmallEtaleFiberObjToPreimage s hs₀ t.down

/-- Every point in a geometric fiber has a representative in the lifted
étale fiber functor. -/
theorem coefficientPointSmallEtaleFiberToPreimage_surjective.{w}
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {s₀ : S} (hs₀ : s default = s₀) (V : S.Etale) :
    Function.Surjective (coefficientPointSmallEtaleFiberToPreimage.{u, w} s hs₀ (V := V)) := by
  intro x
  obtain ⟨t, ht⟩ := pointSmallEtaleFiberObjToPreimage_surjective s hs₀ V x
  exact ⟨ULift.up t, ht⟩

private instance coefficientPoints_typeSheafify.{w} (S : Scheme.{u}) :
    HasSheafify S.smallEtaleTopology (Type (max u w)) := by
  have : EssentiallySmall.{max u w} S.AffineEtale := by
    let e := equivSmallModel.{u} S.AffineEtale
    exact EssentiallySmall.mk'
      (e.trans (AsSmall.equiv : SmallModel.{u} S.AffineEtale ≌
        AsSmall.{w} (SmallModel.{u} S.AffineEtale)))
  have : HasSheafify (AffineEtale.topology S) (Type (max u w)) :=
    hasSheafifyEssentiallySmallSite.{u, max u w, u + 1, (max u w) + 1, max u w} _ _
  have : ((AffineEtale.Spec S).sheafPushforwardContinuous (Type (max u w))
      (AffineEtale.topology S) S.smallEtaleTopology).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{u}
      (AffineEtale.Spec S) (AffineEtale.topology S) S.smallEtaleTopology (Type (max u w))
  exact Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (AffineEtale.topology S) S.smallEtaleTopology (AffineEtale.Spec S)

/-- A family of geometric points covering the scheme remains conservative
when its fiber values are lifted to the coefficient universe. -/
theorem isConservative_coefficientPointSmallEtale.{w}
    {ι : Type*} {S : Scheme.{u}} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ S) (hs : ⋃ i, Set.range (s i) = .univ) :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj (fun i ↦ coefficientPointSmallEtale.{u, w} (s i))) := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro X R hR
  obtain ⟨α, T, f, rfl⟩ := R.exists_eq_ofArrows
  rw [ofArrows_mem_smallEtaleTopology_iff]
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ : ∃ i, s i default = X.hom x := by
    have h := Set.mem_univ (X.hom x)
    simp only [← hs, Functor.id_obj, Set.mem_iUnion, Set.mem_range] at h
    obtain ⟨i, y, hy⟩ := h
    obtain rfl := Subsingleton.elim y default
    exact ⟨i, hy⟩
  obtain ⟨x', hx'⟩ :=
    coefficientPointSmallEtaleFiberToPreimage_surjective.{u, w} (s i) hi X ⟨x, by simp⟩
  rw [Subtype.ext_iff] at hx'
  dsimp only [coefficientPointSmallEtaleFiberToPreimage] at hx'
  simp only [Functor.id_obj, pointSmallEtaleFiberObjToPreimage_coe,
    Etale.forget_obj_left] at hx'
  subst hx'
  obtain ⟨W, g, ⟨Z, p, _, ⟨a⟩, rfl⟩, y, rfl⟩ := hR ⟨_, ⟨i⟩⟩ x'
  exact ⟨a, (pointSmallEtaleFiberObjToPreimage (s i) hi (y.down ≫ p.hom)).1, rfl⟩

/-- The lifted geometric points indexed by the points of the scheme form
a conservative family at the independent coefficient universe. -/
theorem coefficientPointSmallEtale_family_conservative.{w} (S : Scheme.{u}) :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj (fun (x : S) ↦ coefficientPointSmallEtale.{u, w}
      ((SpecToEquivOfField (SeparableClosure (S.residueField x)) _).2
        ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩))) :=
  isConservative_coefficientPointSmallEtale.{u, w} _ (by
    ext x
    simp only [Equiv.invFun_as_coe, Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, by simp [SpecToEquivOfField]⟩)

/-- The geometric point associated to the separable closure of the residue
field at a point of a scheme. -/
def smallEtaleGeometricPointAt (S : Scheme.{u}) (x : S) :
    Spec (.of (SeparableClosure (S.residueField x))) ⟶ S :=
  (SpecToEquivOfField (SeparableClosure (S.residueField x)) _).2
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩

/-- The geometric point at `x`, with fiber in the coefficient universe. -/
def smallEtaleCoefficientPointAt.{w} (S : Scheme.{u}) (x : S) :
    S.smallEtaleTopology.Point.{max u w} :=
  coefficientPointSmallEtale.{u, w} (smallEtaleGeometricPointAt S x)

end AlgebraicGeometry.Scheme
