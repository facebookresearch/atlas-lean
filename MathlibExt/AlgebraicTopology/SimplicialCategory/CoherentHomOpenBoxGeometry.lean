/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
The geometric definitions are from
MathlibExt/AlgebraicTopology/SimplicialCategory/CoherentHomOpenBox.lean at revision
https://github.com/facebookresearch/atlas-lean/tree/73d538abe769683f30cd004b2f85f6b3b1d9297c.
-/
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentCubeBoundary

/-!
# The inclusion of a path open box

For i ≤ j in a linear order, the interval-cube isomorphism transports the distinguished upper
cube box to the path nerve. This monic map is anodyne, and its range defines the path-open-box
subcomplex. Anodyne monomorphisms also have anodyne range inclusions.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomOpenBox
open MappingCube CubeBoxes CubeBoundary

/-- If f is both monic and anodyne, the inclusion of its simplicial range is anodyne. -/
theorem range_anodyne {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (hf : SSet.anodyneExtensions f) :
    SSet.anodyneExtensions (SSet.Subcomplex.range f).ι := by
  have e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (SSet.Subcomplex.range f).ι :=
    CategoryTheory.Arrow.isoMk (asIso (SSet.Subcomplex.toRange f)) (Iso.refl _) (by simp)
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff e).mp hf

private instance {I : Type u} (k : I) : Mono (boxι k (boundary (Remaining k))) := by
  change Mono ((OpenBox.upper (boundary (Remaining k))).ι ≫ (splitIso k).inv)
  infer_instance

/-- For any coordinate set and distinguished coordinate, the upper-box range inclusion is anodyne.
-/
theorem upperBox_anodyne {I : Type u} (k : I) : SSet.anodyneExtensions (upperBox k).ι :=
  range_anodyne _ (boxι_anodyne k (boundary (Remaining k)))

variable {J : Type u} [LinearOrder J] {i j : J}

/-- The upper cube-box domain indexed by the distinguished interior vertex k. -/
abbrev domain (k : IntervalHom.Interior i j) : SSet.{u} :=
  boxDomain k (boundary (Remaining k))

/-- For i ≤ j, transport the upper cube-box inclusion to the interval path nerve. -/
def ι (hij : i ≤ j) (k : IntervalHom.Interior i j) : domain k ⟶ nerve
  (SimplicialThickening.Path i j) :=
  boxι k (boundary (Remaining k)) ≫ (intervalCubeIso hij).inv

private instance (hij : i ≤ j) (k : IntervalHom.Interior i j) : Mono (ι hij k) := by
  change Mono (boxι k (boundary (Remaining k)) ≫ (intervalCubeIso hij).inv)
  infer_instance

/-- For i ≤ j, the transported upper-box inclusion in the path nerve is anodyne. -/
theorem ι_anodyne (hij : i ≤ j) (k : IntervalHom.Interior i j) : SSet.anodyneExtensions (ι hij k) :=
  MorphismProperty.comp_mem SSet.anodyneExtensions _ _ (boxι_anodyne k (boundary (Remaining k)))
    (SSet.anodyneExtensions.of_isIso _)

/-- For i ≤ j, the range of the distinguished upper-box inclusion in the path nerve. -/
def subcomplex (hij : i ≤ j) (k : IntervalHom.Interior i j) :
    (nerve (SimplicialThickening.Path i j)).Subcomplex := SSet.Subcomplex.range (ι hij k)

end CategoryTheory.CoherentRealization.HomOpenBox
