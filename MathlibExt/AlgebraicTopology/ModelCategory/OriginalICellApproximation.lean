/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedFunctorialReplacements

/-!
# Cofibrant replacement of arrows by relative I-cell complexes

Let `d` be cofibrant generation data for a model category `C` at a regular
cardinal `κ`, and let `Q` and `q` be the functor and counit of
`CofibrantReplacementData.fromGeneration d`. The construction sends a map
`f : X ⟶ Y` to the first factor `Q X ⟶ Z` of the `d.I` small-object
factorization of `Q.map f`.

The natural comparison to `f` has components `q.app X` and the second
factor followed by `q.app Y`; both are trivial fibrations. The first factor
is a cofibration between cofibrant objects and carries a relative
`d.I`-cell complex indexed by `κ.ord.ToType`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.OriginalICellApproximation

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

/-- For cofibrant generation data `d`, a functor `Arrow C ⥤ Arrow C` sending
`f : X ⟶ Y` to the first factor `Q X ⟶ Z` of the `d.I` factorization of
`Q.map f`, where `Q = (CofibrantReplacementData.fromGeneration d).Q`.

Source: adapted from P. S. Hirschhorn, *Model Categories and Their Localizations*
(American Mathematical Society, 2003), Proposition 8.1.23(1). Here `Q.map f`
is factored, then the second factor is composed with the replacement counit at `Y`. -/
def cellApproximation : Arrow C ⥤ Arrow C where
  obj p := Arrow.mk (d.cofibrantFactorizationData.i.app ((CofibrantReplacementData.fromGeneration
    d).Q.mapArrow.obj p))
  map φ := Arrow.homMk ((CofibrantReplacementData.fromGeneration d).Q.map φ.left)
    (d.cofibrantFactorizationData.Z.map ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.map
      φ))
    (d.cofibrantFactorizationData.i.naturality ((CofibrantReplacementData.fromGeneration
      d).Q.mapArrow.map φ))
  map_id p := by
    apply Arrow.hom_ext
    · change (CofibrantReplacementData.fromGeneration d).Q.map (𝟙 p.left) = 𝟙 _
      exact (CofibrantReplacementData.fromGeneration d).Q.map_id p.left
    · change d.cofibrantFactorizationData.Z.map ((CofibrantReplacementData.fromGeneration
      d).Q.mapArrow.map (𝟙 p)) = 𝟙 _
      rw [(CofibrantReplacementData.fromGeneration d).Q.mapArrow.map_id p,
        d.cofibrantFactorizationData.Z.map_id]
  map_comp φ ψ := by
    apply Arrow.hom_ext
    · change (CofibrantReplacementData.fromGeneration d).Q.map (φ.left ≫ ψ.left) =
        (CofibrantReplacementData.fromGeneration d).Q.map φ.left ≫
          (CofibrantReplacementData.fromGeneration d).Q.map ψ.left
      exact (CofibrantReplacementData.fromGeneration d).Q.map_comp φ.left ψ.left
    · change d.cofibrantFactorizationData.Z.map ((CofibrantReplacementData.fromGeneration
      d).Q.mapArrow.map (φ ≫ ψ)) =
        d.cofibrantFactorizationData.Z.map ((CofibrantReplacementData.fromGeneration
          d).Q.mapArrow.map φ) ≫
          d.cofibrantFactorizationData.Z.map ((CofibrantReplacementData.fromGeneration
            d).Q.mapArrow.map ψ)
      rw [Functor.map_comp, Functor.map_comp]

/-- The source of `(cellApproximation d).obj p` is the cofibrant replacement
`(CofibrantReplacementData.fromGeneration d).Q.obj p.left`. -/
@[simp]
theorem cellApproximation_left (p : Arrow C) :
    ((cellApproximation d).obj p).left = (CofibrantReplacementData.fromGeneration d).Q.obj p.left :=
      rfl

/-- The target of `(cellApproximation d).obj p` is the middle object of
`d.cofibrantFactorizationData` at `Q.mapArrow.obj p`, where
`Q = (CofibrantReplacementData.fromGeneration d).Q`. -/
@[simp]
theorem cellApproximation_right_factorization (p : Arrow C) :
    ((cellApproximation d).obj p).right = d.cofibrantFactorizationData.Z.obj
      ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj p) := rfl

/-- The target of `(cellApproximation d).obj p` is `SmallObject.obj d.I κ (Q.map p.hom)`,
using the small-object hypothesis `d.I_smallObject : d.I.IsCardinalForSmallObjectArgument κ`
and `Q = (CofibrantReplacementData.fromGeneration d).Q`. -/
theorem cellApproximation_right (p : Arrow C) :
    let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).obj p).right = SmallObject.obj d.I κ
      ((CofibrantReplacementData.fromGeneration d).Q.map p.hom) := rfl

/-- The map of `(cellApproximation d).obj p` is the first factor of
`d.cofibrantFactorizationData` at `Q.mapArrow.obj p`, where
`Q = (CofibrantReplacementData.fromGeneration d).Q`. -/
@[simp]
theorem cellApproximation_hom_factorization (p : Arrow C) :
    ((cellApproximation d).obj p).hom = d.cofibrantFactorizationData.i.app
      ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj p) := rfl

/-- The map of `(cellApproximation d).obj p` is the relative `d.I`-cell inclusion
`SmallObject.ιObj d.I κ (Q.map p.hom)`, using the small-object hypothesis
`d.I_smallObject : d.I.IsCardinalForSmallObjectArgument κ` and
`Q = (CofibrantReplacementData.fromGeneration d).Q`. -/
theorem cellApproximation_hom (p : Arrow C) :
    let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).obj p).hom = SmallObject.ιObj d.I κ
      ((CofibrantReplacementData.fromGeneration d).Q.map p.hom) := rfl

/-- The source component of the image of a square `φ` under
`cellApproximation d` is `(CofibrantReplacementData.fromGeneration d).Q.map φ.left`. -/
@[simp]
theorem cellApproximation_map_left {p q : Arrow C} (φ : p ⟶ q) :
    ((cellApproximation d).map φ).left = (CofibrantReplacementData.fromGeneration d).Q.map φ.left :=
      rfl

/-- The target component of the image of a square `φ` under `cellApproximation d`
is the middle functor of `d.cofibrantFactorizationData` applied to `Q.mapArrow.map φ`,
where `Q = (CofibrantReplacementData.fromGeneration d).Q`. -/
@[simp]
theorem cellApproximation_map_right_factorization {p q : Arrow C} (φ : p ⟶ q) :
    ((cellApproximation d).map φ).right = d.cofibrantFactorizationData.Z.map
      ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.map φ) := rfl

/-- The target component of the image of a square `φ` under `cellApproximation d`
is `SmallObject.objMap d.I κ (Q.mapArrow.map φ)`, using the small-object hypothesis
`d.I_smallObject : d.I.IsCardinalForSmallObjectArgument κ` and
`Q = (CofibrantReplacementData.fromGeneration d).Q`. -/
theorem cellApproximation_map_right {p q : Arrow C} (φ : p ⟶ q) :
    let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).map φ).right =
      SmallObject.objMap d.I κ ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.map φ) := rfl

/-- The natural map `cellApproximation d ⟶ 𝟭 (Arrow C)`. At `f : X ⟶ Y`,
its source component is `q.app X`; its target component is the projection
of the factorization of `Q.map f` followed by `q.app Y`, where `Q` and `q`
come from `CofibrantReplacementData.fromGeneration d`. -/
def toOriginal : cellApproximation d ⟶ 𝟭 (Arrow C) where
  app p := Arrow.homMk ((CofibrantReplacementData.fromGeneration d).q.app p.left)
    (d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj
      p) ≫ (CofibrantReplacementData.fromGeneration d).q.app p.right) (by
      change (CofibrantReplacementData.fromGeneration d).q.app p.left ≫ p.hom =
        d.cofibrantFactorizationData.i.app ((CofibrantReplacementData.fromGeneration
          d).Q.mapArrow.obj p) ≫
          (d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration
            d).Q.mapArrow.obj p) ≫ (CofibrantReplacementData.fromGeneration d).q.app p.right)
      rw [← Category.assoc, d.cofibrantFactorizationData.fac_app]
      exact ((CofibrantReplacementData.fromGeneration d).q.naturality p.hom).symm)
  naturality p q φ := by
    apply Arrow.hom_ext
    · exact (CofibrantReplacementData.fromGeneration d).q.naturality φ.left
    · change d.cofibrantFactorizationData.Z.map ((CofibrantReplacementData.fromGeneration
      d).Q.mapArrow.map φ) ≫
          (d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration
            d).Q.mapArrow.obj q) ≫ (CofibrantReplacementData.fromGeneration d).q.app q.right) =
        (d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration
          d).Q.mapArrow.obj p) ≫ (CofibrantReplacementData.fromGeneration d).q.app p.right) ≫
          φ.right
      rw [← Category.assoc, d.cofibrantFactorizationData.p.naturality, Category.assoc]
      change d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration
        d).Q.mapArrow.obj p) ≫
          ((CofibrantReplacementData.fromGeneration d).Q.map φ.right ≫
            (CofibrantReplacementData.fromGeneration d).q.app q.right) =
        (d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration
          d).Q.mapArrow.obj p) ≫ (CofibrantReplacementData.fromGeneration d).q.app p.right) ≫
          φ.right
      rw [(CofibrantReplacementData.fromGeneration d).q.naturality φ.right, ← Category.assoc]
      rfl

/-- The source component of `(toOriginal d).app p` is the counit
`(CofibrantReplacementData.fromGeneration d).q.app p.left`. -/
@[simp]
theorem toOriginal_left (p : Arrow C) :
    ((toOriginal d).app p).left = (CofibrantReplacementData.fromGeneration d).q.app p.left := rfl

/-- The target component of `(toOriginal d).app p` is the projection of
`d.cofibrantFactorizationData` at `Q.mapArrow.obj p`, followed by `q.app p.right`,
where `Q` and `q` come from `CofibrantReplacementData.fromGeneration d`. -/
@[simp]
theorem toOriginal_right (p : Arrow C) :
    ((toOriginal d).app p).right =
      d.cofibrantFactorizationData.p.app ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj
        p) ≫ (CofibrantReplacementData.fromGeneration d).q.app p.right := rfl

/-- For an arrow `p`, the map of `(cellApproximation d).obj p` carries a
relative `d.I`-cell complex indexed by `κ.ord.ToType`. -/
def cellComplex (p : Arrow C) :
    RelativeCellComplex.{w} (fun _ : κ.ord.ToType => d.I.homFamily)
      ((cellApproximation d).obj p).hom := by
  let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  exact SmallObject.relativeCellComplexιObj d.I κ ((CofibrantReplacementData.fromGeneration d).Q.map
    p.hom)

/-- For every arrow `p`, the map of `(cellApproximation d).obj p` is a
cofibration in the model category `C`. -/
theorem cellApproximation_cofibration (p : Arrow C) :
    cofibrations C ((cellApproximation d).obj p).hom :=
  d.cofibrantFactorizationData.hi ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj p)

/-- The source of `(cellApproximation d).obj p` is cofibrant, since it is
`(CofibrantReplacementData.fromGeneration d).Q.obj p.left`. -/
theorem cellApproximation_source_cofibrant (p : Arrow C) :
    IsCofibrant ((cellApproximation d).obj p).left := (CofibrantReplacementData.fromGeneration
      d).q_cofibrant p.left

/-- The target of `(cellApproximation d).obj p` is cofibrant: its source is
cofibrant and its map is a relative `d.I`-cell inclusion, hence a cofibration. -/
theorem cellApproximation_target_cofibrant (p : Arrow C) :
    IsCofibrant ((cellApproximation d).obj p).right := by
  let _ : IsCofibrant ((cellApproximation d).obj p).left :=
    cellApproximation_source_cofibrant d p
  let _ : Cofibration ((cellApproximation d).obj p).hom :=
    (cofibration_iff _).mpr (cellApproximation_cofibration d p)
  exact isCofibrant_of_cofibration ((cellApproximation d).obj p).hom

/-- The source component of `(toOriginal d).app p` is a trivial fibration
in `C`, by the counit property of `CofibrantReplacementData.fromGeneration d`. -/
theorem toOriginal_left_trivialFibration (p : Arrow C) :
    trivialFibrations C ((toOriginal d).app p).left :=
  (CofibrantReplacementData.fromGeneration d).q_trivialFibration p.left

/-- The target component of `(toOriginal d).app p` is a trivial fibration
in `C`: it composes the second factor of `Q.map p.hom` with the replacement
counit at `p.right`, and both maps are trivial fibrations. -/
theorem toOriginal_right_trivialFibration (p : Arrow C) :
    trivialFibrations C ((toOriginal d).app p).right :=
  (trivialFibrations C).comp_mem _ _
    (d.cofibrantFactorizationData.hp ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj p))
    ((CofibrantReplacementData.fromGeneration d).q_trivialFibration p.right)

end HomotopicalAlgebra.OriginalICellApproximation
