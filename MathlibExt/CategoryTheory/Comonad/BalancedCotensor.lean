/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import MathlibExt.CategoryTheory.Comonad.CobarCoaugmentation

/-!
# Balanced cotensor and the coaugmentation of the two-sided cobar

The balanced cotensor is the native equalizer of the two degree-one cobar
cofaces. Its inclusion supplies a cobalanced copairing and a canonical
coaugmentation of the cobar. Compatible comodule maps act through the
equalizer universal property and induce maps of the coaugmented objects.

The original code-author credits to @toskua and Avocado are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace CategoryTheory.Comonad

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]
variable {G : Comonad C} {R : RightComodule G D} {L : LeftComodule A G}

/-- First degree-one Cobar coface, the left leg of cobalancing. -/
noncomputable abbrev cobalanceFst (G : Comonad C) (R : RightComodule G D)
    (L : LeftComodule A G) : cobarObj G R L 0 ⟶ cobarObj G R L 1 :=
  cobarCoface (G := G) (R := R) (L := L) 0 0

/-- Second degree-one Cobar coface, the right leg of cobalancing. -/
noncomputable abbrev cobalanceSnd (G : Comonad C) (R : RightComodule G D)
    (L : LeftComodule A G) : cobarObj G R L 0 ⟶ cobarObj G R L 1 :=
  cobarCoface (G := G) (R := R) (L := L) 0 1

variable [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)]

/-- Ordinary balanced cotensor: equalizer of the degree-one Cobar cofaces. -/
noncomputable abbrev balancedCotensor (G : Comonad C) (R : RightComodule G D)
    (L : LeftComodule A G)
    [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)] : A ⥤ D :=
  Limits.equalizer (f := cobalanceFst G R L) (g := cobalanceSnd G R L)

/-- Canonical inclusion of the balanced cotensor into Cobar degree zero. -/
noncomputable abbrev balancedCotensorι (G : Comonad C) (R : RightComodule G D)
    (L : LeftComodule A G)
    [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)] :
    balancedCotensor G R L ⟶ cobarObj G R L 0 :=
  Limits.equalizer.ι (f := cobalanceFst G R L) (g := cobalanceSnd G R L)

/-- The canonical inclusion equalizes the two cobalancing cofaces. -/
theorem balancedCotensor_condition :
    balancedCotensorι G R L ≫ cobalanceFst G R L =
      balancedCotensorι G R L ≫ cobalanceSnd G R L :=
  Limits.equalizer.condition (f := cobalanceFst G R L) (g := cobalanceSnd G R L)

/-- Universal map into the balanced cotensor. -/
noncomputable def balancedCotensorLift {Q : A ⥤ D} (k : Q ⟶ cobarObj G R L 0)
    (h : k ≫ cobalanceFst G R L = k ≫ cobalanceSnd G R L) :
    Q ⟶ balancedCotensor G R L :=
  Limits.equalizer.lift (f := cobalanceFst G R L) (g := cobalanceSnd G R L) k h

/-- The induced map followed by the inclusion recovers the input. -/
@[simp]
theorem balancedCotensorLift_ι {Q : A ⥤ D} (k : Q ⟶ cobarObj G R L 0)
    (h : k ≫ cobalanceFst G R L = k ≫ cobalanceSnd G R L) :
    balancedCotensorLift k h ≫ balancedCotensorι G R L = k :=
  Limits.equalizer.lift_ι k h

/-- Maps into the cotensor are fixed by postcomposition with the inclusion. -/
@[ext]
theorem balancedCotensor_hom_ext {Q : A ⥤ D}
    {u v : Q ⟶ balancedCotensor G R L}
    (h : u ≫ balancedCotensorι G R L = v ≫ balancedCotensorι G R L) : u = v :=
  Limits.equalizer.hom_ext h

/-- The equalizer inclusion is a canonical cobalanced copairing. -/
theorem balancedCotensorι_cobalanced :
    IsCobalanced (G := G) (R := R) (L := L) (balancedCotensorι G R L) :=
  (isCobalanced_iff_coface_eq (G := G) (R := R) (L := L)).mpr
    balancedCotensor_condition

/-- Pointwise coaction equation satisfied by the cotensor inclusion. -/
theorem balancedCotensorι_coaction_eq (a : A) :
    (balancedCotensorι G R L).app a ≫ R.coaction.app (L.functor.obj a) =
      (balancedCotensorι G R L).app a ≫ R.functor.map (L.coaction.app a) :=
  (isCobalanced_iff_coaction_eq (G := G) (R := R) (L := L)).mp
    balancedCotensorι_cobalanced a

/-- Bundled cobalanced copairing sourced at the ordinary cotensor. -/
noncomputable def balancedCotensorCopairing (G : Comonad C)
    (R : RightComodule G D) (L : LeftComodule A G)
    [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)] :
    CobalancedCopairing G R L where
  source := balancedCotensor G R L
  copairing := balancedCotensorι G R L
  cobalanced := balancedCotensorι_cobalanced

/-- Canonical coaugmented Cobar over the balanced cotensor. -/
noncomputable def balancedCotensorCoaugmented (G : Comonad C)
    (R : RightComodule G D) (L : LeftComodule A G)
    [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)] :
    CosimplicialObject.Augmented (A ⥤ D) :=
  (balancedCotensorCopairing G R L).toCosimplicialAugmented

@[simp]
theorem balancedCotensorCoaugmented_point (G : Comonad C)
    (R : RightComodule G D) (L : LeftComodule A G)
    [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)] :
    CosimplicialObject.Augmented.point.obj (balancedCotensorCoaugmented G R L) =
      balancedCotensor G R L :=
  rfl

@[simp]
theorem balancedCotensorCoaugmented_drop (G : Comonad C)
    (R : RightComodule G D) (L : LeftComodule A G)
    [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)] :
    CosimplicialObject.Augmented.drop.obj (balancedCotensorCoaugmented G R L) =
      twoSidedCobar G R L :=
  rfl

section Functoriality

variable {R' : RightComodule G D} {L' : LeftComodule A G}
variable [Limits.HasEqualizer (cobalanceFst G R' L') (cobalanceSnd G R' L')]
variable {R'' : RightComodule G D} {L'' : LeftComodule A G}
variable [Limits.HasEqualizer (cobalanceFst G R'' L'') (cobalanceSnd G R'' L'')]

omit [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)]
  [Limits.HasEqualizer (cobalanceFst G R' L') (cobalanceSnd G R' L')] in
/-- Cobar maps commute with the first cobalancing coface. -/
theorem cobalanceFst_cobarMap (fR : R ⟶ R') (fL : L ⟶ L') :
    cobalanceFst G R L ≫ cobarMap fR fL 1 =
      cobarMap fR fL 0 ≫ cobalanceFst G R' L' :=
  cobarCoface_cobarMap fR fL 0 0

omit [Limits.HasEqualizer (cobalanceFst G R L) (cobalanceSnd G R L)]
  [Limits.HasEqualizer (cobalanceFst G R' L') (cobalanceSnd G R' L')] in
/-- Cobar maps commute with the second cobalancing coface. -/
theorem cobalanceSnd_cobarMap (fR : R ⟶ R') (fL : L ⟶ L') :
    cobalanceSnd G R L ≫ cobarMap fR fL 1 =
      cobarMap fR fL 0 ≫ cobalanceSnd G R' L' :=
  cobarCoface_cobarMap fR fL 0 1

omit [Limits.HasEqualizer (cobalanceFst G R' L') (cobalanceSnd G R' L')] in
/-- The source inclusion followed by the degree-zero Cobar map equalizes the
target cobalancing cofaces. -/
theorem balancedCotensorMap_condition (fR : R ⟶ R') (fL : L ⟶ L') :
    (balancedCotensorι G R L ≫ cobarMap fR fL 0) ≫ cobalanceFst G R' L' =
      (balancedCotensorι G R L ≫ cobarMap fR fL 0) ≫ cobalanceSnd G R' L' := by
  rw [Category.assoc, ← cobalanceFst_cobarMap,
    ← Category.assoc, balancedCotensor_condition,
    Category.assoc, cobalanceSnd_cobarMap]
  exact (Category.assoc _ _ _).symm

/-- Induced map on cotensors from compatible comodule morphisms. -/
noncomputable def balancedCotensorMap (fR : R ⟶ R') (fL : L ⟶ L') :
    balancedCotensor G R L ⟶ balancedCotensor G R' L' :=
  balancedCotensorLift (balancedCotensorι G R L ≫ cobarMap fR fL 0)
    (balancedCotensorMap_condition fR fL)

/-- The induced map is computed after the target inclusion by degree-zero
`cobarMap`. -/
@[simp]
theorem balancedCotensorMap_ι (fR : R ⟶ R') (fL : L ⟶ L') :
    balancedCotensorMap fR fL ≫ balancedCotensorι G R' L' =
      balancedCotensorι G R L ≫ cobarMap fR fL 0 :=
  balancedCotensorLift_ι _ _

/-- Identity on cotensors. -/
@[simp]
theorem balancedCotensorMap_id :
    balancedCotensorMap (𝟙 R) (𝟙 L) = 𝟙 (balancedCotensor G R L) := by
  apply balancedCotensor_hom_ext
  rw [balancedCotensorMap_ι, cobarMap_id, Category.comp_id, Category.id_comp]

/-- Composition on cotensors. -/
@[simp]
theorem balancedCotensorMap_comp (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') :
    balancedCotensorMap fR fL ≫ balancedCotensorMap gR gL =
      balancedCotensorMap (fR ≫ gR) (fL ≫ gL) := by
  apply balancedCotensor_hom_ext
  rw [Category.assoc, balancedCotensorMap_ι,
    ← Category.assoc, balancedCotensorMap_ι,
    Category.assoc, cobarMap_comp, balancedCotensorMap_ι]

/-- Induced map of canonically coaugmented Cobars. -/
noncomputable def balancedCotensorCoaugmentedMap
    (fR : R ⟶ R') (fL : L ⟶ L') :
    balancedCotensorCoaugmented G R L ⟶ balancedCotensorCoaugmented G R' L' :=
  CobalancedCopairing.toCosimplicialAugmentedMap
    (balancedCotensorCopairing G R L) (balancedCotensorCopairing G R' L')
    fR fL (balancedCotensorMap fR fL) (balancedCotensorMap_ι fR fL).symm

@[simp]
theorem balancedCotensorCoaugmentedMap_left
    (fR : R ⟶ R') (fL : L ⟶ L') :
    (balancedCotensorCoaugmentedMap fR fL).left = balancedCotensorMap fR fL :=
  rfl

@[simp]
theorem balancedCotensorCoaugmentedMap_right
    (fR : R ⟶ R') (fL : L ⟶ L') :
    (balancedCotensorCoaugmentedMap fR fL).right = twoSidedCobarHom fR fL :=
  rfl

@[simp]
theorem balancedCotensorCoaugmentedMap_id :
    balancedCotensorCoaugmentedMap (𝟙 R) (𝟙 L) =
      𝟙 (balancedCotensorCoaugmented G R L) := by
  apply CosimplicialObject.Augmented.hom_ext
  · exact balancedCotensorMap_id
  · exact twoSidedCobarHom_id R L

@[simp]
theorem balancedCotensorCoaugmentedMap_comp
    (fR : R ⟶ R') (gR : R' ⟶ R'')
    (fL : L ⟶ L') (gL : L' ⟶ L'') :
    balancedCotensorCoaugmentedMap fR fL ≫
        balancedCotensorCoaugmentedMap gR gL =
      balancedCotensorCoaugmentedMap (fR ≫ gR) (fL ≫ gL) := by
  apply CosimplicialObject.Augmented.hom_ext
  · exact balancedCotensorMap_comp fR gR fL gL
  · exact twoSidedCobarHom_comp fR gR fL gL

end Functoriality

variable [Limits.HasEqualizers (A ⥤ D)] in
/-- Balanced cotensor as a functor of both comodule endpoints. -/
noncomputable def balancedCotensorFunctor (G : Comonad C) :
    RightComodule G D × LeftComodule A G ⥤ A ⥤ D where
  obj P := balancedCotensor G P.1 P.2
  map f := balancedCotensorMap f.1 f.2
  map_id _ := balancedCotensorMap_id
  map_comp f g := (balancedCotensorMap_comp f.1 g.1 f.2 g.2).symm

variable [Limits.HasEqualizers (A ⥤ D)] in
/-- Canonically coaugmented Cobar as a functor of both endpoints. -/
noncomputable def balancedCotensorCoaugmentedFunctor (G : Comonad C) :
    RightComodule G D × LeftComodule A G ⥤
      CosimplicialObject.Augmented (A ⥤ D) where
  obj P := balancedCotensorCoaugmented G P.1 P.2
  map f := balancedCotensorCoaugmentedMap f.1 f.2
  map_id _ := balancedCotensorCoaugmentedMap_id
  map_comp f g := (balancedCotensorCoaugmentedMap_comp f.1 g.1 f.2 g.2).symm

end CategoryTheory.Comonad
