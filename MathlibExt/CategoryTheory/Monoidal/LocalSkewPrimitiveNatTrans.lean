/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveComparison
public import MathlibExt.CategoryTheory.Monoidal.LocalBimonNatTrans

/-!
# Natural transformations on local skew-primitive kernels

The published native bimonoid component carries both actual transported
points. It therefore induces a skew-primitive map and a commuting square
with the two native kernel comparisons. This construction permits a
noninvertible monoidal natural transformation. Invertibility of its one
carrier component is enough for the induced skew map to be invertible.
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
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [F.LaxMonoidal] [G.LaxMonoidal] [F.LaxBraided] [G.LaxBraided]
  [IsIso (ε F)] [IsIso (ε G)] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- Monoidality at the unit and naturality at the point prove point transport. -/
theorem skewPoint_component {M : C} (g : 𝟙_ C ⟶ M) :
    skewPoint F g ≫ τ.app M = skewPoint G g := by
  rw [skewPoint, skewPoint, Category.assoc, τ.naturality,
    ← Category.assoc, NatTrans.IsMonoidal.unit (τ := τ)]

variable [HasKernels C] [HasKernels D] (A : Bimon C)
  [IsIso (μ F A.X.X A.X.X)] [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]
  [IsIso (μ G A.X.X A.X.X)] [IsIso (μ G A.X.X (A.X.X ⊗ A.X.X))]

/-- The native bimonoid component induces the skew-kernel component. -/
def skewComponent (g h : 𝟙_ C ⟶ A.X.X) :
    ComonObj.SkewPrimitives.object
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) ⟶
    ComonObj.SkewPrimitives.object
      (show 𝟙_ D ⟶ (object G A).X.X from skewPoint G g)
      (show 𝟙_ D ⟶ (object G A).X.X from skewPoint G h) :=
  ComonObj.SkewPrimitives.map _ _ _ _ (component F G τ A).hom.hom
    (skewPoint_component F G τ g) (skewPoint_component F G τ h)

/-- Its inclusion is the actual native carrier component after source inclusion. -/
@[reassoc (attr := simp)]
theorem skewComponent_ι (g h : 𝟙_ C ⟶ A.X.X) :
    skewComponent F G τ A g h ≫
      ComonObj.SkewPrimitives.ι
        (show 𝟙_ D ⟶ (object G A).X.X from skewPoint G g)
        (show 𝟙_ D ⟶ (object G A).X.X from skewPoint G h) =
    ComonObj.SkewPrimitives.ι
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) ≫ τ.app A.X.X :=
  ComonObj.SkewPrimitives.map_ι _ _ _ _ _ _ _

/-- The comparison square commutes without preserving either selected kernel. -/
@[reassoc]
theorem skewComparison_component (g h : 𝟙_ C ⟶ A.X.X) :
    τ.app (ComonObj.SkewPrimitives.object g h) ≫ skewComparison G A g h =
      skewComparison F A g h ≫ skewComponent F G τ A g h := by
  apply ComonObj.SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (object G A).X.X from skewPoint G g)
    (show 𝟙_ D ⟶ (object G A).X.X from skewPoint G h)
  rw [Category.assoc, skewComparison_ι, Category.assoc,
    skewComponent_ι, ← Category.assoc, skewComparison_ι]
  exact (τ.naturality (ComonObj.SkewPrimitives.ι g h)).symm

/-- Invertibility at the actual carrier suffices for the induced skew component. -/
theorem skewComponent_isIso (g h : 𝟙_ C ⟶ A.X.X) [IsIso (τ.app A.X.X)] :
    IsIso (skewComponent F G τ A g h) := by
  letI : IsIso ((component F G τ A).hom.hom) := by
    change IsIso (τ.app A.X.X)
    infer_instance
  unfold skewComponent ComonObj.SkewPrimitives.map
  infer_instance

end CategoryTheory.Bimon.LocalImage
