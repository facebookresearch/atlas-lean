/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.NormalizedSkewComparison

/-!
# Naturality of normalized local comparisons

Native supported comonoid maps preserve the actual pairs of chosen points.
Skew comparison is natural without preservation hypotheses. Preservation
of the two selected source cokernels gives the forward normalized square.
The selected source kernels are needed only when this square is stated
with the earned comparison isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [IsIso (ε F)]
  [HasKernels C] [HasKernels D] [HasCokernels C] [HasCokernels D]
  {A B : Supported F}

/-- The actual native image maps give the unconditional skew-comparison square. -/
@[reassoc]
theorem skewComparison_naturality
    (g h : 𝟙_ C ⟶ A.obj.X) (g' h' : 𝟙_ C ⟶ B.obj.X) (f : A ⟶ B)
    (hg : g ≫ f.hom.hom = g') (hh : h ≫ f.hom.hom = h') :
    F.map (SkewPrimitives.map g h g' h' f.hom.hom hg hh) ≫
        skewComparison F B.obj.X g' h' =
      skewComparison F A.obj.X g h ≫
        SkewPrimitives.map
          (show 𝟙_ D ⟶ (coalgebra F A.obj.X).X from Bimon.LocalImage.skewPoint F g)
          (show 𝟙_ D ⟶ (coalgebra F A.obj.X).X from Bimon.LocalImage.skewPoint F h)
          (show 𝟙_ D ⟶ (coalgebra F B.obj.X).X from Bimon.LocalImage.skewPoint F g')
          (show 𝟙_ D ⟶ (coalgebra F B.obj.X).X from Bimon.LocalImage.skewPoint F h')
          (coalgebraMap F f).hom
          (Bimon.LocalImage.skewPoint_naturality F g g' f.hom.hom hg)
          (Bimon.LocalImage.skewPoint_naturality F h h' f.hom.hom hh) := by
  apply SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (coalgebra F B.obj.X).X from Bimon.LocalImage.skewPoint F g')
    (show 𝟙_ D ⟶ (coalgebra F B.obj.X).X from Bimon.LocalImage.skewPoint F h')
  rw [Category.assoc, skewComparison_ι, ← F.map_comp,
    SkewPrimitives.map_ι, F.map_comp, Category.assoc,
    SkewPrimitives.map_ι, ← Category.assoc, skewComparison_ι]
  rfl

attribute [local instance] ComonObj.instTensorUnit

variable (g h : 𝟙_ C ⟶ A.obj.X) (g' h' : 𝟙_ C ⟶ B.obj.X)
  [IsComonHom g] [IsComonHom h] [IsComonHom g'] [IsComonHom h']
  [PreservesColimit (parallelPair (SkewPrimitives.difference g h) 0) F]
  [PreservesColimit (parallelPair (SkewPrimitives.difference g' h') 0) F]

/-- Selected cokernel preservation makes the mapped quotient projection epimorphic. -/
private instance mapped_π_epi : Epi (F.map (SkewPrimitives.π g h)) := by
  rw [← π_comp_cokernelComparison (SkewPrimitives.difference g h) F]
  infer_instance

/-- The forward normalized comparison is natural for actual point-preserving comonoid maps. -/
@[reassoc]
theorem normalizedComparison_naturality (f : A ⟶ B)
    (hg : g ≫ f.hom.hom = g') (hh : h ≫ f.hom.hom = h') :
    F.map (SkewPrimitives.normalizedMap g h g' h' f.hom.hom hg hh) ≫
        normalizedComparison F B.obj.X g' h' =
      normalizedComparison F A.obj.X g h ≫
        SkewPrimitives.normalizedMap
          (show 𝟙_ D ⟶ (coalgebra F A.obj.X).X from Bimon.LocalImage.skewPoint F g)
          (show 𝟙_ D ⟶ (coalgebra F A.obj.X).X from Bimon.LocalImage.skewPoint F h)
          (show 𝟙_ D ⟶ (coalgebra F B.obj.X).X from Bimon.LocalImage.skewPoint F g')
          (show 𝟙_ D ⟶ (coalgebra F B.obj.X).X from Bimon.LocalImage.skewPoint F h')
          (coalgebraMap F f).hom
          (Bimon.LocalImage.skewPoint_naturality F g g' f.hom.hom hg)
          (Bimon.LocalImage.skewPoint_naturality F h h' f.hom.hom hh) := by
  apply (cancel_epi (F.map (SkewPrimitives.π g h))).mp
  rw [← F.map_comp_assoc, SkewPrimitives.π_normalizedMap, F.map_comp,
    Category.assoc, map_π_normalizedComparison, ← Category.assoc,
    skewComparison_naturality, Category.assoc, map_π_normalizedComparison,
    SkewPrimitives.π_normalizedMap]

end CategoryTheory.ComonObj.LaxImage
