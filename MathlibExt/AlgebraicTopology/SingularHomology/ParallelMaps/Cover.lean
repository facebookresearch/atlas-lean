/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Products
public import MathlibExt.Topology.Homotopy.ParallelMaps.Overlap
public import MathlibExt.Topology.Category.TopCat.OrderedTwoSetCover
import Mathlib.Tactic

/-!
# The four slice maps of the ordered cover
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.OrderedTwoSetCover Topology Set
open scoped unitInterval
namespace HomotopyCoequalizer
universe u
variable {X Y : TopCat.{u}} (f g : X ⟶ Y)

/-- **The attached cylinder has a two-set cover adapted to both end maps.** The first open
contains the target and the two end collars; the second is the full open cylinder. Their
interiors cover the entire homotopy coequalizer, with the two ends ordered from zero to one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151. The ordered open cover used
for the Mayer–Vietoris computation is derived here. -/
def cover : OrderedTwoSetCover.{u} where
  X := TopCat.of (Space f.hom g.hom)
  left := U f.hom g.hom
  right := V f.hom g.hom
  interior_cover := by
    rw [(open_U ..).interior_eq,(inside_open f.hom g.hom).isOpen_range.interior_eq]
    exact fun z _ => covers ..

abbrev sumX (X : TopCat.{u}) := TopCat.of (X ⊕ X)
abbrev in₀ (X : TopCat.{u}) : X ⟶ sumX X := (TopCat.binaryCofan X X).inl
abbrev in₁ (X : TopCat.{u}) : X ⟶ sumX X := (TopCat.binaryCofan X X).inr
abbrev j : Y ⟶ (cover f g).X := TopCat.ofHom (incl f.hom g.hom)
abbrev yFrom := TopCat.ofHom (collarEquiv f.hom g.hom).toFun
abbrev yInto := TopCat.ofHom (collarEquiv f.hom g.hom).invFun
abbrev xFrom := TopCat.ofHom (tubeEquiv f.hom g.hom).toFun
abbrev xInto := TopCat.ofHom (tubeEquiv f.hom g.hom).invFun
abbrev wInto := TopCat.ofHom (overlapEquiv f.hom g.hom).invFun

lemma left_join : yInto f g ≫ leftToSpace.app (cover f g) = j f g :=
  TopCat.ext fun y => congrArg Subtype.val (collar_inv _ _ y)

lemma left_zero : in₀ X ≫ wInto f g ≫ interToLeft.app (cover f g) ≫ yFrom f g = f := by
  ext x; change (collarEquiv _ _).toFun ⟨((overlapEquiv _ _).invFun (Sum.inl x)).val,_⟩ = f x
  simp only [overlap_inv_low]; erw [collar_middle]; norm_num [early]

lemma left_one : in₁ X ≫ wInto f g ≫ interToLeft.app (cover f g) ≫ yFrom f g = g := by
  ext x; change (collarEquiv _ _).toFun ⟨((overlapEquiv _ _).invFun (Sum.inr x)).val,_⟩ = g x
  simp only [overlap_inv_high]; erw [collar_middle]; norm_num [late]

lemma right_zero : in₀ X ≫ wInto f g ≫ interToRight.app (cover f g) ≫ xFrom f g = 𝟙 X := by
  apply TopCat.ext; intro x
  change (tubeEquiv _ _).toFun ⟨((overlapEquiv _ _).invFun (Sum.inl x)).val,_⟩ = x
  rw [tube_read]; exact congrArg Prod.snd ((congrArg (coords f.hom g.hom)
    (overlap_inv_low _ _ x)).trans (coords_low _ _ x))

lemma right_one : in₁ X ≫ wInto f g ≫ interToRight.app (cover f g) ≫ xFrom f g = 𝟙 X := by
  apply TopCat.ext; intro x
  change (tubeEquiv _ _).toFun ⟨((overlapEquiv _ _).invFun (Sum.inr x)).val,_⟩ = x
  rw [tube_read]; exact congrArg Prod.snd ((congrArg (coords f.hom g.hom)
    (overlap_inv_high _ _ x)).trans (coords_high _ _ x))

end HomotopyCoequalizer
