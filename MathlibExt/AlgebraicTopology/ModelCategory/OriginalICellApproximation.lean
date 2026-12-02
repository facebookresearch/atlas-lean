/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedFunctorialReplacements
public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

/-!
# The original fixed-cardinal Q/I arrow approximation

The construction first applies the caller's original Q and then the original
I factor at the same cardinal and bottom. Its complete Arrow functor, both
original comparison maps and every natural square retain the source
algorithm. The full relative I-cell history has the original ordinal.
No localized model, locality test, recognition, compactness or final
approximation is supplied as an input.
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

noncomputable abbrev originalReplacement (d : CofibrantGenerationData C κ) :
    CofibrantReplacementData (C := C) := CofibrantReplacementData.fromGeneration d

noncomputable abbrev originalQ (d : CofibrantGenerationData C κ) : C ⥤ C :=
  (CofibrantReplacementData.fromGeneration d).Q

noncomputable abbrev originalq (d : CofibrantGenerationData C κ) : originalQ d ⟶ 𝟭 C :=
  (CofibrantReplacementData.fromGeneration d).q

noncomputable abbrev IFactor (d : CofibrantGenerationData C κ) :
    FunctorialFactorizationData (cofibrations C) (trivialFibrations C) :=
  d.cofibrantFactorizationData

/-- The auxiliary Arrow is constructed by the actual original Q and I factories. -/
def cellApproximation : Arrow C ⥤ Arrow C where
  obj p := Arrow.mk ((IFactor d).i.app ((originalQ d).mapArrow.obj p))
  map φ := Arrow.homMk ((originalQ d).map φ.left)
    ((IFactor d).Z.map ((originalQ d).mapArrow.map φ))
    ((IFactor d).i.naturality ((originalQ d).mapArrow.map φ))
  map_id p := by
    apply Arrow.hom_ext
    · change (originalQ d).map (𝟙 p.left) = 𝟙 _
      exact (originalQ d).map_id p.left
    · change (IFactor d).Z.map ((originalQ d).mapArrow.map (𝟙 p)) = 𝟙 _
      rw [(originalQ d).mapArrow.map_id p, (IFactor d).Z.map_id]
  map_comp φ ψ := by
    apply Arrow.hom_ext
    · change (originalQ d).map (φ.left ≫ ψ.left) =
        (originalQ d).map φ.left ≫ (originalQ d).map ψ.left
      exact (originalQ d).map_comp φ.left ψ.left
    · change (IFactor d).Z.map ((originalQ d).mapArrow.map (φ ≫ ψ)) =
        (IFactor d).Z.map ((originalQ d).mapArrow.map φ) ≫
          (IFactor d).Z.map ((originalQ d).mapArrow.map ψ)
      rw [Functor.map_comp, Functor.map_comp]

/-- Each original source is the original generated-Q source. -/
theorem cellApproximation_left (p : Arrow C) :
    ((cellApproximation d).obj p).left = (originalQ d).obj p.left := rfl

/-- Each actual middle object uses the same original small-object factory. -/
theorem cellApproximation_right (p : Arrow C) :
    let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).obj p).right = SmallObject.obj d.I κ ((originalQ d).map p.hom) := rfl

/-- Every actual attaching inclusion is the same original I factor. -/
theorem cellApproximation_hom (p : Arrow C) :
    let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).obj p).hom = SmallObject.ιObj d.I κ ((originalQ d).map p.hom) := rfl

/-- Every source square map remains the image under the same original Q functor. -/
theorem cellApproximation_map_left {p q : Arrow C} (φ : p ⟶ q) :
    ((cellApproximation d).map φ).left = (originalQ d).map φ.left := rfl

/-- Every target square map remains the original I middle-functor square map. -/
theorem cellApproximation_map_right {p q : Arrow C} (φ : p ⟶ q) :
    let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).map φ).right =
      SmallObject.objMap d.I κ ((originalQ d).mapArrow.map φ) := rfl

/-- The actual whole original Arrow comparison retains both original Q counits. -/
def toOriginal : cellApproximation d ⟶ 𝟭 (Arrow C) where
  app p := Arrow.homMk ((originalq d).app p.left)
    ((IFactor d).p.app ((originalQ d).mapArrow.obj p) ≫ (originalq d).app p.right) (by
      change (originalq d).app p.left ≫ p.hom =
        (IFactor d).i.app ((originalQ d).mapArrow.obj p) ≫
          ((IFactor d).p.app ((originalQ d).mapArrow.obj p) ≫ (originalq d).app p.right)
      rw [← Category.assoc, (IFactor d).fac_app]
      exact ((originalq d).naturality p.hom).symm)
  naturality p q φ := by
    apply Arrow.hom_ext
    · exact (originalq d).naturality φ.left
    · change (IFactor d).Z.map ((originalQ d).mapArrow.map φ) ≫
          ((IFactor d).p.app ((originalQ d).mapArrow.obj q) ≫ (originalq d).app q.right) =
        ((IFactor d).p.app ((originalQ d).mapArrow.obj p) ≫ (originalq d).app p.right) ≫ φ.right
      rw [← Category.assoc, (IFactor d).p.naturality, Category.assoc]
      change (IFactor d).p.app ((originalQ d).mapArrow.obj p) ≫
          ((originalQ d).map φ.right ≫ (originalq d).app q.right) =
        ((IFactor d).p.app ((originalQ d).mapArrow.obj p) ≫ (originalq d).app p.right) ≫ φ.right
      rw [(originalq d).naturality φ.right, ← Category.assoc]
      rfl

/-- The entire original source comparison is precisely the original Q counit. -/
theorem toOriginal_left (p : Arrow C) :
    ((toOriginal d).app p).left = (originalq d).app p.left := rfl

/-- The entire original target comparison retains the actual I projection and Q counit. -/
theorem toOriginal_right (p : Arrow C) :
    ((toOriginal d).app p).right =
      (IFactor d).p.app ((originalQ d).mapArrow.obj p) ≫ (originalq d).app p.right := rfl

/-- The same original natural square recovers every original localizing map. -/
@[reassoc]
theorem toOriginal_square (p : Arrow C) :
    ((toOriginal d).app p).left ≫ p.hom =
      ((cellApproximation d).obj p).hom ≫ ((toOriginal d).app p).right :=
  ((toOriginal d).app p).w

/-- The original fixed-cardinal I-cell chain presents each same actual auxiliary map. -/
def cellComplex (p : Arrow C) :
    RelativeCellComplex.{w} (fun _ : κ.ord.ToType => d.I.homFamily)
      ((cellApproximation d).obj p).hom := by
  let : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  exact SmallObject.relativeCellComplexιObj d.I κ ((originalQ d).map p.hom)

/-- Every actual auxiliary arrow is an original base cofibration. -/
theorem cellApproximation_cofibration (p : Arrow C) :
    cofibrations C ((cellApproximation d).obj p).hom :=
  (IFactor d).hi ((originalQ d).mapArrow.obj p)

/-- The actual original generated-Q source is cofibrant. -/
theorem cellApproximation_source_cofibrant (p : Arrow C) :
    IsCofibrant ((cellApproximation d).obj p).left := (originalReplacement d).q_cofibrant p.left

/-- The actual target is cofibrant by the same original I attaching inclusion. -/
theorem cellApproximation_target_cofibrant (p : Arrow C) :
    IsCofibrant ((cellApproximation d).obj p).right := by
  let _ : IsCofibrant ((cellApproximation d).obj p).left :=
    cellApproximation_source_cofibrant d p
  let _ : Cofibration ((cellApproximation d).obj p).hom :=
    (cofibration_iff _).mpr (cellApproximation_cofibration d p)
  exact isCofibrant_of_cofibration ((cellApproximation d).obj p).hom

/-- The original source comparison is a base trivial fibration. -/
theorem toOriginal_left_trivialFibration (p : Arrow C) :
    trivialFibrations C ((toOriginal d).app p).left :=
  (originalReplacement d).q_trivialFibration p.left

/-- The original target comparison is a base trivial fibration. -/
theorem toOriginal_right_trivialFibration (p : Arrow C) :
    trivialFibrations C ((toOriginal d).app p).right :=
  (trivialFibrations C).comp_mem _ _
    ((IFactor d).hp ((originalQ d).mapArrow.obj p))
    ((originalReplacement d).q_trivialFibration p.right)

end HomotopicalAlgebra.OriginalICellApproximation
