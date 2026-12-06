/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationIntervalCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexMappingCone

/-!
# Canonical gluing of smart-cut intervals

The generic composition triangle and its distinguishedness are already native.
The cokernel composition sequence and its cone comparison are already Main.
This file specializes those existing APIs to the actual integer smart-cut
transitions, normalizing their composite to the retained direct transition.

For `a ≤ b ≤ d`, the three cone objects are literally the native cones of
`τ≤a K → τ≤b K`, `τ≤a K → τ≤d K` and `τ≤b K → τ≤d K`. Their gluing triangle
is distinguished after passage to the homotopy category. Its first two maps
need not compose to zero as literal cochain maps.

In an abelian category, the actual quotient sequence is short exact. The full
existing spectral-object comparison retains connecting maps and their signs.
The ambient complex is unbounded; none of these finite-interval statements
asserts an infinite-limit, hypercohomology or convergence conclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
open scoped ZeroObject

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C] [HasBinaryBiproducts C]
  (K : CochainComplex C ℤ)

local notation "c" => ComplexShape.up ℤ

/-- The middle native composition cone is the actual direct smart-cut cone,
through the earned strict transition-composition identity. -/
def smartIntervalCompositeConeIso {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    mappingCone (K.smartTruncLETransition hab ≫ K.smartTruncLETransition hbd) ≅
      smartTruncLEIntervalCone K (le_trans hab hbd) := by
  refine eqToIso ?_
  change mappingCone (K.smartTruncLETransition hab ≫ K.smartTruncLETransition hbd) =
    mappingCone (K.smartTruncLETransition (le_trans hab hbd))
  exact congrArg (fun f : K.truncLE a ⟶ K.truncLE d => mappingCone f)
    (K.smartTruncLETransition_comp hab hbd)

/-- The native gluing triangle, with its middle cone normalized to the actual
direct transition of the smart filtration. -/
def smartIntervalGluingTriangle {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    Triangle (CochainComplex C ℤ) :=
  let T := mappingConeCompTriangle
    (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd)
  let e := K.smartIntervalCompositeConeIso hab hbd
  Triangle.mk (T.mor₁ ≫ e.hom) (e.inv ≫ T.mor₂) T.mor₃

/-- The normalization is an actual triangle isomorphism, with the native
connecting map unchanged. No output isomorphism is taken as input. -/
def smartIntervalGluingTriangleIsoNative {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    mappingConeCompTriangle (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd) ≅
      K.smartIntervalGluingTriangle hab hbd := by
  refine Triangle.isoMk _ _ (Iso.refl _) (K.smartIntervalCompositeConeIso hab hbd)
    (Iso.refl _) ?_ ?_ ?_
  · simp only [smartIntervalGluingTriangle, Category.id_comp]
  · simp only [smartIntervalGluingTriangle, Category.comp_id, Category.assoc,
      Iso.hom_inv_id_assoc]
  · simp only [smartIntervalGluingTriangle, Category.id_comp,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- The first interval object is the actual lower relative cone. -/
@[simp]
theorem smartIntervalGluingTriangle_obj₁ {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    (K.smartIntervalGluingTriangle hab hbd).obj₁ = smartTruncLEIntervalCone K hab := rfl

/-- The middle interval object is the actual direct relative cone. -/
@[simp]
theorem smartIntervalGluingTriangle_obj₂ {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    (K.smartIntervalGluingTriangle hab hbd).obj₂ =
      smartTruncLEIntervalCone K (le_trans hab hbd) := rfl

/-- The third interval object is the actual upper relative cone. -/
@[simp]
theorem smartIntervalGluingTriangle_obj₃ {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    (K.smartIntervalGluingTriangle hab hbd).obj₃ = smartTruncLEIntervalCone K hbd := rfl

/-- The connecting map is precisely the native map of the composition triangle. -/
@[simp]
theorem smartIntervalGluingTriangle_mor₃ {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    (K.smartIntervalGluingTriangle hab hbd).mor₃ =
      (mappingConeCompTriangle
        (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd)).mor₃ := rfl

/-- The normalization does not alter the literal composite of the first two
chain maps. The native composite may be nonzero before taking homotopy classes. -/
theorem smartIntervalGluingTriangle_comp_eq_native {a b d : ℤ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    (K.smartIntervalGluingTriangle hab hbd).mor₁ ≫
        (K.smartIntervalGluingTriangle hab hbd).mor₂ =
      (mappingConeCompTriangle
        (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd)).mor₁ ≫
        (mappingConeCompTriangle
          (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd)).mor₂ := by
  simp only [smartIntervalGluingTriangle, Category.assoc, Iso.hom_inv_id_assoc]

/-- The gluing triangle is distinguished in the native homotopy category,
by the native composition triangle and the constructed normalization. -/
theorem smartIntervalGluingTriangle_distinguished {a b d : ℤ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    (HomotopyCategory.quotient C c).mapTriangle.obj
      (K.smartIntervalGluingTriangle hab hbd) ∈ distTriang (HomotopyCategory C c) := by
  apply (CategoryTheory.Pretriangulated.distinguished_iff_of_iso
    ((HomotopyCategory.quotient C c).mapTriangle.mapIso
      (K.smartIntervalGluingTriangleIsoNative hab hbd))).mp
  simpa only [CochainComplex.mappingConeCompTriangleh] using
    (HomotopyCategory.mappingConeCompTriangleh_distinguished
      (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd))

/-- The first two gluing maps compose to zero in the homotopy category.
This conclusion is placed in its actual category, without weakening chain maps. -/
theorem smartIntervalGluingTriangle_quotient_comp_zero {a b d : ℤ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    (HomotopyCategory.quotient C c).map (K.smartIntervalGluingTriangle hab hbd).mor₁ ≫
        (HomotopyCategory.quotient C c).map
          (K.smartIntervalGluingTriangle hab hbd).mor₂ = 0 := by
  change ((HomotopyCategory.quotient C c).mapTriangle.obj
    (K.smartIntervalGluingTriangle hab hbd)).mor₁ ≫
      ((HomotopyCategory.quotient C c).mapTriangle.obj
        (K.smartIntervalGluingTriangle hab hbd)).mor₂ = 0
  exact CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₁₂ _
    (K.smartIntervalGluingTriangle_distinguished hab hbd)

end CochainComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- The actual three quotient objects of composable smart-cut intervals.
This uses Main's existing composition sequence, with the direct map retained. -/
def smartIntervalQuotientGluing {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    ShortComplex (CochainComplex C ℤ) :=
  CategoryTheory.Abelian.cokernelTriangleSequence
    (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd)
    (K.smartTruncLETransition (le_trans hab hbd))
    (K.smartTruncLETransition_comp hab hbd)

/-- The quotient gluing sequence is short exact because the actual second
transition is monic. No boundedness or projectivity premise is introduced. -/
theorem smartIntervalQuotientGluing_shortExact {a b d : ℤ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    (K.smartIntervalQuotientGluing hab hbd).ShortExact :=
  CategoryTheory.Abelian.cokernelTriangleSequence_shortExact
    (K.smartTruncLETransition hab) (K.smartTruncLETransition hbd)
    (K.smartTruncLETransition (le_trans hab hbd))
    (K.smartTruncLETransition_comp hab hbd)

/-- The full cone/quotient spectral-object comparison is the existing Main
comparison applied to the new actual smart filtration. Its connecting-map
coherence is retained by the spectral-object isomorphism itself. -/
def smartIntervalConeQuotientSpectralIso :
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram K.smartTruncLEFiltration
        (fun f => K.smartTruncLETransition_mono (leOfHom f)) ≅
      ((HomotopyCategory.spectralObjectMappingCone C).precomp
        K.smartTruncLEFiltration).mapHomologicalFunctor
          (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0) :=
  CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMappingConeIso
    K.smartTruncLEFiltration (fun f => K.smartTruncLETransition_mono (leOfHom f))

end CochainComplex
