/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonArrowNaturality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ZeroNaturality
public import MathlibExt.Algebra.Category.ModuleCat.TorKernelComparison

/-!
# Coefficient naturality of the original derived obstruction

An arbitrary transformation of additive coefficient functors maps the
same canonical horseshoe. The native homology-sequence square therefore
gives connecting-map naturality in every degree. In degree zero, the
original augmentation law computes its map on the kernel-comparison
obstruction and on the preceding derived cokernel.

Coefficient maps respect identity and composition, and commute with maps
of the original epimorphisms. No coefficient map is required to be an
isomorphism. Native first Tor inherits the same coefficient square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Mapping the same horseshoe proves coefficient naturality of the actual boundary. -/
@[reassoc]
theorem LDdelta_naturality_coefficient (α : F ⟶ G) (n : ℕ)
    (S : ShortComplex C) (hS : S.ShortExact) :
    (α.leftDerived (n + 1)).app S.X₃ ≫ LDdelta G n S hS =
      LDdelta F n S hS ≫ (α.leftDerived n).app S.X₁ := by
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := LDhorseshoe S hS
  let τ := NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)
  let φ : LDhorseshoeF F S hS ⟶ LDhorseshoeF G S hS :=
    { τ₁ := τ.app P₁.complex
      τ₂ := τ.app H.middle.complex
      τ₃ := τ.app P₃.complex
      comm₁₂ := (τ.naturality H.i).symm
      comm₂₃ := (τ.naturality H.p).symm }
  have hδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (H.mapped_shortExact F) (H.mapped_shortExact G) (n + 1) n
    (ComplexShape.down_mk _ _ rfl)
  rw [LDdelta_eq G n S hS (H.mapped_shortExact G),
    LDdelta_eq F n S hS (H.mapped_shortExact F),
    ProjectiveResolution.leftDerived_app_eq α P₃ (n + 1),
    ProjectiveResolution.leftDerived_app_eq α P₁ n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [φ, τ, Category.assoc] using
    congrArg (fun t => (P₃.isoLeftDerivedObj F (n + 1)).hom ≫ t ≫
      (P₁.isoLeftDerivedObj G n).inv) hδ.symm

section Obstruction

variable [PreservesFiniteColimits F] [PreservesFiniteColimits G]
  (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) [Epi f]

/-- The original kernel comparisons commute with arbitrary coefficient transformations. -/
@[reassoc]
theorem kernelComparisonCoefficient_comm :
    kernelComparison f F ≫
        kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) =
      α.app (kernel f) ≫ kernelComparison f G := by
  apply (cancel_mono (kernel.ι (G.map f))).1
  simpa only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    kernelComparison_comp_ι, kernelComparison_comp_ι_assoc] using
    α.naturality (kernel.ι f)

/-- The native map of the actual second kernels, computed through the original inclusion. -/
def kernelComparisonCoefficientMap :
    kernel (kernelComparison f F) ⟶ kernel (kernelComparison f G) :=
  kernel.map (kernelComparison f F) (kernelComparison f G) (α.app (kernel f))
    (kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f))
    (kernelComparisonCoefficient_comm α f)

@[reassoc (attr := simp)]
theorem kernelComparisonCoefficientMap_ι :
    kernelComparisonCoefficientMap α f ≫ kernel.ι (kernelComparison f G) =
      kernel.ι (kernelComparison f F) ≫ α.app (kernel f) :=
  kernel.lift_ι _ _ _

/-- The actual derived boundary and original-unit map compute coefficient transport. -/
@[reassoc]
theorem kernelComparisonBoundary_coefficient :
    (α.leftDerived 1).app Y ≫ kernelComparisonBoundary G f =
      kernelComparisonBoundary F f ≫ kernelComparisonCoefficientMap α f := by
  let hS : (ShortComplex.kernelSequence f).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
      (by infer_instance) (by infer_instance)
  have hd := LDdelta_naturality_coefficient α 0 (ShortComplex.kernelSequence f) hS
  have hu := NatTrans.congr_app
    (NatTrans.fromLeftDerivedZero_naturality_functor (F := F) (G := G) α) (kernel f)
  change (α.leftDerived 0).app (kernel f) ≫ G.fromLeftDerivedZero.app (kernel f) =
    F.fromLeftDerivedZero.app (kernel f) ≫ α.app (kernel f) at hu
  apply (cancel_mono (kernel.ι (kernelComparison f G))).1
  simp only [Category.assoc, kernelComparisonBoundary_ι,
    kernelComparisonCoefficientMap_ι, kernelComparisonBoundary_ι_assoc]
  dsimp only [kernelComparisonDelta]
  calc
    _ = LDdelta F 0 (ShortComplex.kernelSequence f) hS ≫
        (α.leftDerived 0).app (kernel f) ≫ G.fromLeftDerivedZero.app (kernel f) := by
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ G.fromLeftDerivedZero.app (kernel f)) hd
    _ = LDdelta F 0 (ShortComplex.kernelSequence f) hS ≫
        F.fromLeftDerivedZero.app (kernel f) ≫ α.app (kernel f) :=
      congrArg (fun t => LDdelta F 0 (ShortComplex.kernelSequence f) hS ≫ t) hu
    _ = _ := (Category.assoc _ _ _).symm

/-- Coefficients map the original relation cokernel by the native derived transformation. -/
def kernelComparisonDerivedCokernelCoefficientMap :
    cokernel ((F.leftDerived 1).map f) ⟶ cokernel ((G.leftDerived 1).map f) :=
  cokernel.map ((F.leftDerived 1).map f) ((G.leftDerived 1).map f)
    ((α.leftDerived 1).app X) ((α.leftDerived 1).app Y)
    ((α.leftDerived 1).naturality f)

@[reassoc (attr := simp)]
theorem kernelComparisonDerivedCokernelCoefficientMap_π :
    cokernel.π ((F.leftDerived 1).map f) ≫
        kernelComparisonDerivedCokernelCoefficientMap α f =
      (α.leftDerived 1).app Y ≫ cokernel.π ((G.leftDerived 1).map f) :=
  cokernel.π_desc _ _ _

/-- Both actual coefficient routes through the quotient have the same boundary reader. -/
@[reassoc]
theorem kernelComparisonDerivedCokernelIso_coefficient :
    kernelComparisonDerivedCokernelCoefficientMap α f ≫
        (kernelComparisonDerivedCokernelIso G f).hom =
      (kernelComparisonDerivedCokernelIso F f).hom ≫ kernelComparisonCoefficientMap α f := by
  apply (cancel_epi (cokernel.π ((F.leftDerived 1).map f))).1
  simpa only [Category.assoc, kernelComparisonDerivedCokernelCoefficientMap_π_assoc,
    cokernel_π_kernelComparisonDerivedCokernelIso_hom,
    cokernel_π_kernelComparisonDerivedCokernelIso_hom_assoc] using
    kernelComparisonBoundary_coefficient α f

@[simp]
theorem kernelComparisonCoefficientMap_id :
    kernelComparisonCoefficientMap (𝟙 F) f = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (kernelComparison f F))).1
  simp only [kernelComparisonCoefficientMap_ι, NatTrans.id_app, id_comp, comp_id]

@[simp]
theorem kernelComparisonDerivedCokernelCoefficientMap_id :
    kernelComparisonDerivedCokernelCoefficientMap (𝟙 F) f = 𝟙 _ := by
  apply (cancel_epi (cokernel.π ((F.leftDerived 1).map f))).1
  simp only [kernelComparisonDerivedCokernelCoefficientMap_π,
    NatTrans.leftDerived_id, NatTrans.id_app, id_comp, comp_id]

section Composition

variable {J : C ⥤ D} [J.Additive] [PreservesFiniteColimits J] (β : G ⟶ J)

theorem kernelComparisonCoefficientMap_comp :
    kernelComparisonCoefficientMap α f ≫ kernelComparisonCoefficientMap β f =
      kernelComparisonCoefficientMap (α ≫ β) f := by
  apply (cancel_mono (kernel.ι (kernelComparison f J))).1
  simp only [Category.assoc, kernelComparisonCoefficientMap_ι,
    kernelComparisonCoefficientMap_ι_assoc, NatTrans.comp_app]

theorem kernelComparisonDerivedCokernelCoefficientMap_comp :
    kernelComparisonDerivedCokernelCoefficientMap α f ≫
        kernelComparisonDerivedCokernelCoefficientMap β f =
      kernelComparisonDerivedCokernelCoefficientMap (α ≫ β) f := by
  apply (cancel_epi (cokernel.π ((F.leftDerived 1).map f))).1
  simp only [Category.assoc, kernelComparisonDerivedCokernelCoefficientMap_π,
    kernelComparisonDerivedCokernelCoefficientMap_π_assoc,
    NatTrans.leftDerived_comp, NatTrans.comp_app]

end Composition

section OriginalArrow

variable {X' Y' : C} (g : X' ⟶ Y') [Epi g]
  (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)

/-- Coefficients and original-arrow maps commute without an assumed obstruction square. -/
@[reassoc]
theorem kernelComparisonCoefficientMap_arrow :
    kernelComparisonCoefficientMap α f ≫ kernelComparisonObstructionMap G f g a b w =
      kernelComparisonObstructionMap F f g a b w ≫ kernelComparisonCoefficientMap α g := by
  apply (cancel_mono (kernel.ι (kernelComparison g G))).1
  simpa only [Category.assoc, kernelComparisonCoefficientMap_ι,
    kernelComparisonCoefficientMap_ι_assoc, kernelComparisonObstructionMap_ι,
    kernelComparisonObstructionMap_ι_assoc] using
    congrArg (fun t => kernel.ι (kernelComparison f F) ≫ t)
      (α.naturality (kernel.map f g a b w)).symm

end OriginalArrow
end Obstruction

section Tor

open CategoryTheory.MonoidalCategory

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C]
  {A B : C} (a : A ⟶ B) {X Y : C} (f : X ⟶ Y) [Epi f]

/-- Native first Tor uses the same coefficient map of the original comparison kernels. -/
@[reassoc]
theorem torKernelComparisonBoundary_coefficient :
    ((Tor C 1).map a).app Y ≫ torKernelComparisonBoundary B f =
      torKernelComparisonBoundary A f ≫
        kernelComparisonCoefficientMap ((tensoringLeft C).map a) f :=
  kernelComparisonBoundary_coefficient ((tensoringLeft C).map a) f

@[reassoc]
theorem torFirstKernelComparisonIso_coefficient [Projective X] :
    ((Tor C 1).map a).app Y ≫ (torFirstKernelComparisonIso B f).hom =
      (torFirstKernelComparisonIso A f).hom ≫
        kernelComparisonCoefficientMap ((tensoringLeft C).map a) f :=
  kernelComparisonBoundary_coefficient ((tensoringLeft C).map a) f

end Tor

end CategoryTheory.LeftDerivedDelta
