/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveComparison

/-!
# Naturality of the local skew-primitive comparison

Point-preserving maps of the actual supported bimonoids induce maps of the
source and image skew kernels. The native comparison commutes with these
maps without a kernel-preservation premise. The earned comparison
isomorphisms retain that same naturality square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]
  [HasKernels C] [HasKernels D] {A B : Supported F}

/-- The actual supported native bimonoid map yields the comparison naturality square. -/
@[reassoc]
theorem skewComparison_naturality
    (g h : 𝟙_ C ⟶ A.obj.X.X) (g' h' : 𝟙_ C ⟶ B.obj.X.X) (f : A ⟶ B)
    (hg : g ≫ f.hom.hom.hom = g') (hh : h ≫ f.hom.hom.hom = h') :
    F.map (ComonObj.SkewPrimitives.map g h g' h' f.hom.hom.hom hg hh) ≫
        skewComparison F B.obj g' h' =
      skewComparison F A.obj g h ≫
        ComonObj.SkewPrimitives.map
          (show 𝟙_ D ⟶ (object F A.obj).X.X from skewPoint F g)
          (show 𝟙_ D ⟶ (object F A.obj).X.X from skewPoint F h)
          (show 𝟙_ D ⟶ (object F B.obj).X.X from skewPoint F g')
          (show 𝟙_ D ⟶ (object F B.obj).X.X from skewPoint F h') (map F f).hom.hom
          (skewPoint_naturality F g g' f.hom.hom.hom hg)
          (skewPoint_naturality F h h' f.hom.hom.hom hh) := by
  apply ComonObj.SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (object F B.obj).X.X from skewPoint F g')
    (show 𝟙_ D ⟶ (object F B.obj).X.X from skewPoint F h')
  rw [Category.assoc, skewComparison_ι, ← F.map_comp,
    ComonObj.SkewPrimitives.map_ι, F.map_comp, Category.assoc,
    ComonObj.SkewPrimitives.map_ι, ← Category.assoc, skewComparison_ι]
  rfl

/-- Selected-kernel preservation upgrades the same native square to the earned isomorphisms. -/
@[reassoc]
theorem skewIso_naturality
    (g h : 𝟙_ C ⟶ A.obj.X.X) (g' h' : 𝟙_ C ⟶ B.obj.X.X) (f : A ⟶ B)
    (hg : g ≫ f.hom.hom.hom = g') (hh : h ≫ f.hom.hom.hom = h')
    [PreservesLimit (parallelPair (ComonObj.SkewPrimitives.equation g h) 0) F]
    [PreservesLimit (parallelPair (ComonObj.SkewPrimitives.equation g' h') 0) F] :
    F.map (ComonObj.SkewPrimitives.map g h g' h' f.hom.hom.hom hg hh) ≫
        (skewIso F B.obj g' h').hom =
      (skewIso F A.obj g h).hom ≫
        ComonObj.SkewPrimitives.map
          (show 𝟙_ D ⟶ (object F A.obj).X.X from skewPoint F g)
          (show 𝟙_ D ⟶ (object F A.obj).X.X from skewPoint F h)
          (show 𝟙_ D ⟶ (object F B.obj).X.X from skewPoint F g')
          (show 𝟙_ D ⟶ (object F B.obj).X.X from skewPoint F h') (map F f).hom.hom
          (skewPoint_naturality F g g' f.hom.hom.hom hg)
          (skewPoint_naturality F h h' f.hom.hom.hom hh) := by
  simpa only [skewIso_hom] using skewComparison_naturality F g h g' h' f hg hh

end CategoryTheory.Bimon.LocalImage
