/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowSkewKernel
public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitiveQuotient
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# The actual normalized arrow class

The finite-arrow skew kernel has the vertex-difference and arrow
coordinates. Native cokernel descent removes precisely the first
coordinate. The remaining arrow coordinate gives an actual isomorphism
of the normalized quotient with the tensor unit. Its inverse is the
original arrow class. The native point-difference sequence is split.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.ComonObj
open scoped ComonObj

universe u

namespace ModuleCat.ArrowCoalgebra

variable (R : Type u) [CommRing R]

/-- The actual normalized quotient of the original two-point skew kernel. -/
abbrev normalized : ModuleCat.{u} R := SkewPrimitives.normalized (leftPoint R) (rightPoint R)

/-- The original vertex coordinate on the actual skew kernel. -/
def vertexCoordinate : skewKernel R ⟶ 𝟙_ (ModuleCat.{u} R) :=
  skewι R ≫ ModuleCat.ofHom (LinearMap.proj 0)

/-- The original arrow coordinate on the actual skew kernel. -/
def arrowCoordinate : skewKernel R ⟶ 𝟙_ (ModuleCat.{u} R) :=
  skewι R ≫ ModuleCat.ofHom (LinearMap.proj 2)

/-- The original arrow point has zero counit and satisfies the skew equation. -/
def arrowPoint : 𝟙_ (ModuleCat.{u} R) ⟶ carrier R :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (e R 2))

/-- The actual arrow descends by native kernel universality. -/
def arrowLift : 𝟙_ (ModuleCat.{u} R) ⟶ skewKernel R :=
  kernel.lift _ (arrowPoint R) (by
    have hz : arrowPoint R ≫ ModuleCat.ofHom (counitLinear R) = 0 := by
      ext r
      simp [arrowPoint, counitLinear, e]
    rw [equation_factor, ← Category.assoc, hz, zero_comp])

@[reassoc (attr := simp)]
theorem arrowLift_ι : arrowLift R ≫ skewι R = arrowPoint R := kernel.lift_ι _ _ _

/-- The original arrow lift has arrow coordinate one. -/
@[simp]
theorem arrowLift_coordinate : arrowLift R ≫ arrowCoordinate R = 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [arrowCoordinate, ← Category.assoc, arrowLift_ι]
  ext r
  simp [arrowPoint, e]

/-- The actual point difference has vertex coordinate one. -/
@[simp]
theorem difference_vertexCoordinate :
    SkewPrimitives.difference (leftPoint R) (rightPoint R) ≫ vertexCoordinate R =
      𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [vertexCoordinate, ← Category.assoc, SkewPrimitives.difference_ι]
  ext r
  simp [leftPoint, rightPoint, e]

/-- The actual point difference has zero arrow coordinate. -/
@[simp]
theorem difference_arrowCoordinate :
    SkewPrimitives.difference (leftPoint R) (rightPoint R) ≫ arrowCoordinate R = 0 := by
  rw [arrowCoordinate, ← Category.assoc, SkewPrimitives.difference_ι]
  ext r
  simp [leftPoint, rightPoint, e]

/-- These two actual coordinates decompose every original skew-kernel element. -/
theorem skew_decomposition :
    vertexCoordinate R ≫ SkewPrimitives.difference (leftPoint R) (rightPoint R) +
      arrowCoordinate R ≫ arrowLift R = 𝟙 (skewKernel R) := by
  apply SkewPrimitives.hom_ext (leftPoint R) (rightPoint R)
  rw [Preadditive.add_comp, Category.assoc, SkewPrimitives.difference_ι,
    Category.assoc, arrowLift_ι, Category.id_comp]
  ext x
  change (skewι R x) 0 • e R 0 - (skewι R x) 0 • e R 1 +
      (skewι R x) 2 • e R 2 = skewι R x
  simpa only [smul_sub] using (skew_coordinates R x).symm

/-- Native cokernel descent of the original arrow coordinate. -/
def normalizedCoordinate : normalized R ⟶ 𝟙_ (ModuleCat.{u} R) :=
  SkewPrimitives.desc (leftPoint R) (rightPoint R) (arrowCoordinate R)
    (difference_arrowCoordinate R)

/-- The original arrow coordinate is retained after quotient projection. -/
@[reassoc (attr := simp)]
theorem π_normalizedCoordinate :
    SkewPrimitives.π (leftPoint R) (rightPoint R) ≫ normalizedCoordinate R =
      arrowCoordinate R := SkewPrimitives.π_desc _ _ _ _

/-- The actual normalized class of the original skew arrow. -/
def arrowClass : 𝟙_ (ModuleCat.{u} R) ⟶ normalized R :=
  arrowLift R ≫ SkewPrimitives.π (leftPoint R) (rightPoint R)

/-- The normalized arrow class has its actual original scalar coordinate. -/
@[simp]
theorem arrowClass_coordinate : arrowClass R ≫ normalizedCoordinate R =
    𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [arrowClass, Category.assoc, π_normalizedCoordinate, arrowLift_coordinate]

/-- The native point-difference quotient retains precisely the original arrow coordinate. -/
@[simp]
theorem normalizedCoordinate_arrowClass : normalizedCoordinate R ≫ arrowClass R =
    𝟙 (normalized R) := by
  apply SkewPrimitives.normalized_hom_ext (leftPoint R) (rightPoint R)
  rw [← Category.assoc, π_normalizedCoordinate, arrowClass]
  have h := congrArg (fun k : skewKernel R ⟶ skewKernel R =>
    k ≫ SkewPrimitives.π (leftPoint R) (rightPoint R)) (skew_decomposition R)
  simpa only [Preadditive.add_comp, Category.assoc, SkewPrimitives.difference_π,
    comp_zero, zero_add, Category.id_comp] using h

/-- The actual normalized quotient is the tensor unit through its original arrow coordinate. -/
def normalizedIso : normalized R ≅ 𝟙_ (ModuleCat.{u} R) where
  hom := normalizedCoordinate R
  inv := arrowClass R
  hom_inv_id := normalizedCoordinate_arrowClass R
  inv_hom_id := arrowClass_coordinate R

instance normalizedCoordinate_isIso : IsIso (normalizedCoordinate R) := by
  change IsIso (normalizedIso R).hom
  infer_instance

/-- The native point-difference sequence of the actual skew kernel. -/
def differenceSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (SkewPrimitives.difference (leftPoint R) (rightPoint R))
    (SkewPrimitives.π (leftPoint R) (rightPoint R)) (SkewPrimitives.difference_π _ _)

/-- Actual finite coordinates earn the native splitting of this point-difference sequence. -/
def differenceSplitting : (differenceSequence R).Splitting where
  r := vertexCoordinate R
  s := normalizedCoordinate R ≫ arrowLift R
  f_r := difference_vertexCoordinate R
  s_g := by
    change (normalizedCoordinate R ≫ arrowLift R) ≫ SkewPrimitives.π _ _ = _
    rw [Category.assoc]
    exact normalizedCoordinate_arrowClass R
  id := by
    change vertexCoordinate R ≫ SkewPrimitives.difference _ _ +
      SkewPrimitives.π _ _ ≫ normalizedCoordinate R ≫ arrowLift R = _
    rw [← Category.assoc, π_normalizedCoordinate]
    exact skew_decomposition R

/-- Nonzero original scalar coordinates give nonzero actual normalized arrow classes. -/
theorem arrowClass_ne_zero {r : R} (hr : r ≠ 0) : arrowClass R r ≠ 0 := by
  intro h
  have q := congrArg (fun x : normalized R => normalizedCoordinate R x) h
  have hcoord := congrArg (fun f : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) => f r)
    (arrowClass_coordinate R)
  apply hr
  simpa only [map_zero] using hcoord.symm.trans q

end ModuleCat.ArrowCoalgebra
