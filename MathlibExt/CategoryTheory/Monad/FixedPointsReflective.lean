/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.IdempotentMonadFixedPoints
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# The reflection onto the fixed objects of an idempotent monad

For a monad `T` on `C`, an object `Y` is fixed when `T.η.app Y` is invertible
(`Monad.fixedPointProperty`). Every fixed object is local for the morphisms that `T` inverts, and
the fixed objects are closed under isomorphisms; neither statement needs idempotence.

Now let `T.μ` be invertible. Then `T.η.app (T.obj X)` is invertible, so `T` lifts to a functor
`T.toFixedPoints : C ⥤ T.FixedPoints`, with carrier `T.obj X` and maps `T.map f`. It is left
adjoint to the inclusion `T.fixedPointInclusion`: the unit is `T.η`, and the counit at a fixed
object `Y` has carrier `inv (T.η.app Y.obj)`. This makes the inclusion `Reflective`.

The fixed objects of an idempotent monad are closed under limits of every shape that exist in `C`;
no limits are assumed to exist. Hence, when `C` is Cartesian monoidal, `T.FixedPoints` carries the
Cartesian monoidal structure `CartesianMonoidalCategory.fullSubcategory` of `C`, with the products
and projections of `C`. The functor `T.toFixedPoints` preserves the limits of each shape that
`T.toFunctor` preserves, and finite products when `T.toFunctor` preserves them.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Monad

universe w w' v u

variable {C : Type u} [Category.{v} C] (T : Monad C)

/-- If `T.η.app Y` is invertible, then `Y` is local for the morphisms inverted by `T`: for every
`h : Z' ⟶ Z` such that `T.map h` is invertible, precomposition `g ↦ h ≫ g` is a bijection from
`Z ⟶ Y` to `Z' ⟶ Y`. -/
theorem fixedPointProperty_le_isLocal :
    T.fixedPointProperty ≤
      ((MorphismProperty.isomorphisms C).inverseImage T.toFunctor).isLocal := by
  intro Y hY Z' Z h hh
  have : IsIso (T.η.app Y) := hY
  have : IsIso (T.map h) := hh
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun k ↦
    ⟨T.η.app Z ≫ inv (T.map h) ≫ T.map k ≫ inv (T.η.app Y), ?_⟩⟩
  · have hT : T.map g₁ = T.map g₂ := by
      rw [← cancel_epi (T.map h), ← T.map_comp, ← T.map_comp]
      exact congrArg T.map hg
    rw [← cancel_mono (T.η.app Y)]
    have h₁ := T.η.naturality g₁
    have h₂ := T.η.naturality g₂
    dsimp at h₁ h₂
    rw [h₁, h₂, hT]
  · dsimp only
    have hn := T.η.naturality h
    have hk := T.η.naturality k
    dsimp at hn hk
    rw [reassoc_of% hn, IsIso.hom_inv_id_assoc, reassoc_of% hk.symm, IsIso.hom_inv_id,
      Category.comp_id]

/-- The fixed objects of a monad are closed under isomorphisms. -/
instance fixedPointProperty_isClosedUnderIsomorphisms :
    T.fixedPointProperty.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : IsIso (T.η.app X) := hX
    have h : T.η.app Y = e.inv ≫ T.η.app X ≫ T.map e.hom := by
      have hn := T.η.naturality e.hom
      dsimp at hn
      rw [← hn, Iso.inv_hom_id_assoc]
    change IsIso (T.η.app Y)
    rw [h]
    infer_instance

section Idempotent

variable [IsIso T.μ]

/-- For a monad `T` with invertible multiplication, the functor `C ⥤ T.FixedPoints` sending `X` to
the fixed object with carrier `T.obj X` and `f` to the morphism with carrier `T.map f`. -/
@[simps! obj_obj map_hom]
def toFixedPoints : C ⥤ T.FixedPoints :=
  T.fixedPointProperty.lift T.toFunctor fun X ↦
    isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)

/-- For a monad `T` with invertible multiplication, the adjunction
`T.toFixedPoints ⊣ T.fixedPointInclusion`. Its unit is `T.η`, and its counit at a fixed object
`Y` has carrier `inv (T.η.app Y.obj)`. -/
def fixedPointsAdjunction : T.toFixedPoints ⊣ T.fixedPointInclusion where
  unit := T.η
  counit :=
    { app Y := ObjectProperty.homMk (asIso (T.η.app Y.obj)).inv
      naturality {Y Y'} f := by
        apply ObjectProperty.hom_ext
        change T.map f.hom ≫ inv (T.η.app Y'.obj) = inv (T.η.app Y.obj) ≫ f.hom
        rw [← cancel_epi (T.η.app Y.obj)]
        have hn := T.η.naturality f.hom
        dsimp at hn
        rw [reassoc_of% hn.symm, IsIso.hom_inv_id, IsIso.hom_inv_id_assoc, Category.comp_id] }
  left_triangle_components X := by
    have : IsIso (T.η.app (T.obj X)) := isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)
    apply ObjectProperty.hom_ext
    change T.map (T.η.app X) ≫ inv (T.η.app (T.obj X)) = 𝟙 (T.obj X)
    rw [T.map_unit_app]
    exact IsIso.hom_inv_id _
  right_triangle_components Y := by
    change T.η.app Y.obj ≫ inv (T.η.app Y.obj) = 𝟙 Y.obj
    exact IsIso.hom_inv_id _

/-- The unit of `T.fixedPointsAdjunction` at `X` is `T.η.app X`. -/
@[simp]
theorem fixedPointsAdjunction_unit_app (X : C) :
    T.fixedPointsAdjunction.unit.app X = T.η.app X :=
  rfl

/-- The counit of `T.fixedPointsAdjunction` at a fixed object `Y` has carrier
`inv (T.η.app Y.obj)`. -/
@[simp]
theorem fixedPointsAdjunction_counit_app_hom (Y : T.FixedPoints) :
    (T.fixedPointsAdjunction.counit.app Y).hom = inv (T.η.app Y.obj) :=
  rfl

/-- The Hom equivalence of `T.fixedPointsAdjunction` sends `f : T.toFixedPoints.obj X ⟶ Y` to
`T.η.app X ≫ f.hom`. -/
theorem fixedPointsAdjunction_homEquiv_apply {X : C} {Y : T.FixedPoints}
    (f : T.toFixedPoints.obj X ⟶ Y) :
    T.fixedPointsAdjunction.homEquiv X Y f = T.η.app X ≫ f.hom := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- The inverse Hom equivalence of `T.fixedPointsAdjunction` sends `g : X ⟶ Y.obj` to the
morphism with carrier `T.map g ≫ inv (T.η.app Y.obj)`. -/
theorem fixedPointsAdjunction_homEquiv_symm_apply_hom {X : C} {Y : T.FixedPoints}
    (g : X ⟶ Y.obj) :
    ((T.fixedPointsAdjunction.homEquiv X Y).symm g).hom = T.map g ≫ inv (T.η.app Y.obj) := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- For a monad `T` with invertible multiplication, the inclusion `T.fixedPointInclusion` is
reflective, with reflector `T.toFixedPoints` and adjunction `T.fixedPointsAdjunction`. -/
instance fixedPointInclusion_reflective : Reflective T.fixedPointInclusion where
  L := T.toFixedPoints
  adj := T.fixedPointsAdjunction

/-- For a monad `T` with invertible multiplication, the fixed objects are closed under limits of
shape `J`: the point of a limit cone over a diagram of fixed objects is fixed. -/
@[instance]
theorem fixedPointProperty_isClosedUnderLimitsOfShape (J : Type w) [Category.{w'} J] :
    T.fixedPointProperty.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have : ∀ j, IsIso (T.η.app (p.diag.obj j)) := p.prop_diag_obj
    let r : T.obj X ⟶ X := p.isLimit.lift
      { pt := T.obj X
        π :=
          { app j := T.map (p.π.app j) ≫ inv (T.η.app (p.diag.obj j))
            naturality {j j'} f := by
              have hπ := p.π.naturality f
              have hη := T.η.naturality (p.diag.map f)
              dsimp at hπ hη ⊢
              rw [Category.id_comp] at hπ
              rw [Category.id_comp, ← cancel_mono (T.η.app (p.diag.obj j'))]
              simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hη,
                IsIso.inv_hom_id_assoc, ← T.map_comp, hπ] } }
    have hr : T.η.app X ≫ r = 𝟙 X := by
      refine p.isLimit.hom_ext fun j ↦ ?_
      have hn := T.η.naturality (p.π.app j)
      dsimp at hn ⊢
      rw [Category.assoc, p.isLimit.fac, Category.id_comp]
      dsimp
      rw [reassoc_of% hn.symm, IsIso.hom_inv_id, Category.comp_id]
    have : IsSplitMono (T.η.app X) := IsSplitMono.mk' ⟨r, hr⟩
    exact (T.isSplitMono_iff_isIso_unit X).1 this

/-- For a monad `T` with invertible multiplication, `T.toFixedPoints` preserves limits of shape `J`
whenever `T.toFunctor` does. -/
@[instance]
theorem toFixedPoints_preservesLimitsOfShape (J : Type w) [Category.{w'} J]
    [PreservesLimitsOfShape J T.toFunctor] : PreservesLimitsOfShape J T.toFixedPoints :=
  have : PreservesLimitsOfShape J (T.toFixedPoints ⋙ T.fixedPointInclusion) :=
    inferInstanceAs (PreservesLimitsOfShape J T.toFunctor)
  preservesLimitsOfShape_of_reflects_of_preserves T.toFixedPoints T.fixedPointInclusion

/-- For a monad `T` with invertible multiplication, `T.toFixedPoints` preserves finite products
whenever `T.toFunctor` does. -/
instance toFixedPoints_preservesFiniteProducts [PreservesFiniteProducts T.toFunctor] :
    PreservesFiniteProducts T.toFixedPoints where
  preserves _ := inferInstance

end Idempotent

end CategoryTheory.Monad
