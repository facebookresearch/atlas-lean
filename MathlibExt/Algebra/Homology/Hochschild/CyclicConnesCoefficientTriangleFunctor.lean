/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeConeTriangleFunctor
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesReverseSequence
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Native cyclic-Connes coefficient triangle functors

The existing coefficient short-complex functors and native cochain embedding
give genuine SBI cone-triangle functors. The actual comparison transforms these
functors. Its first two components are the original prefix/full maps; native
distinguished-triangle comparison earns the triangle isomorphism. The inverse
functor transformation therefore has the original reverse prefix/full maps
and retains native boundary coherence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "C" => ModuleCat.{max u v w} k
local notation "c" => ComplexShape.up ℤ
local notation "Q" => HomotopyCategory.quotient C c
local notation "E" => ComplexShape.embeddingDownNat.extendFunctor C
local notation "F" => CategoryTheory.ShortComplex.nativeConeTriangleFunctor C

/-- The original alternating coefficient sequences as actual cochain functors. -/
def alternatingCoefficientCochainFunctor :
    ModuleCat.{max u w} k ⥤ ShortComplex (CochainComplex C ℤ) :=
  alternatingCoefficientSequence k A ⋙ E.mapShortComplex

/-- The corresponding regular coefficient cochain functor. -/
def regularCoefficientCochainFunctor :
    ModuleCat.{max u w} k ⥤ ShortComplex (CochainComplex C ℤ) :=
  regularCoefficientSequence k A ⋙ E.mapShortComplex

/-- The actual alternating SBI triangles, functorially in ground coefficients. -/
def alternatingCoefficientTriangleFunctor :
    ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory C c) :=
  alternatingCoefficientCochainFunctor k A ⋙ F

/-- The actual regular SBI coefficient triangle functor. -/
def regularCoefficientTriangleFunctor :
    ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory C c) :=
  regularCoefficientCochainFunctor k A ⋙ F

/-- The actual forward short-complex transformation induces the native triangle transformation. -/
def coefficientTriangleTransformation :
    alternatingCoefficientTriangleFunctor k A ⟶ regularCoefficientTriangleFunctor k A :=
  whiskerRight (whiskerRight (coefficientSequenceComparison k A) E.mapShortComplex) F

/-- The first native triangle component is the actual mapped prefix projection. -/
theorem coefficientTriangleTransformation_hom₁ (M : ModuleCat.{max u w} k) :
    ((coefficientTriangleTransformation k A).app M).hom₁ =
      Q.map (E.map (((coefficientSequenceComparison k A).app M).τ₁)) := rfl

/-- The second native triangle component is the actual mapped full projection. -/
theorem coefficientTriangleTransformation_hom₂ (M : ModuleCat.{max u w} k) :
    ((coefficientTriangleTransformation k A).app M).hom₂ =
      Q.map (E.map (((coefficientSequenceComparison k A).app M).τ₂)) := rfl

/-- Extension preserves the isomorphism earned by an actual coefficient homotopy equivalence. -/
private theorem extended_quotient_isIso
    {K L : ChainComplex C ℕ} (h : HomotopyEquiv K L) :
    IsIso (Q.map (E.map h.hom)) := by
  let q := HomotopyCategory.quotient C (.down ℕ)
  let e := ComplexShape.embeddingDownNat
  letI : IsIso (q.map h.hom) := (HomotopyCategory.isoOfHomotopyEquiv h).isIso_hom
  have hj : IsIso ((e.extendHomotopyFunctor C).map (q.map h.hom)) := by infer_instance
  exact (NatIso.isIso_map_iff (e.extendHomotopyFunctorFactors C) h.hom).mp hj

/-- The original mapped homotopies earn the first two triangle components,
and native distinguished-triangle comparison earns the third. -/
instance coefficientTriangleTransformation_app_isIso (M : ModuleCat.{max u w} k) :
    IsIso ((coefficientTriangleTransformation k A).app M) := by
  let φ := (coefficientTriangleTransformation k A).app M
  have h₁ : IsIso φ.hom₁ :=
    extended_quotient_isIso k (coefficientPrefixHomotopyEquiv k A M)
  have h₂ : IsIso φ.hom₂ :=
    extended_quotient_isIso k (coefficientFullHomotopyEquiv k A M)
  have h₃ : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ
    (HomotopyCategory.mappingCone_triangleh_distinguished _)
    (HomotopyCategory.mappingCone_triangleh_distinguished _) h₁ h₂
  exact Triangle.isIso_of_isIsos φ h₁ h₂ h₃

/-- The actual SBI triangle comparison is a natural isomorphism of coefficient functors. -/
def coefficientTriangleComparison :
    alternatingCoefficientTriangleFunctor k A ≅ regularCoefficientTriangleFunctor k A :=
  NatIso.ofComponents (fun M => asIso ((coefficientTriangleTransformation k A).app M))
    (fun f => (coefficientTriangleTransformation k A).naturality f)

/-- Both directions are natural in actual ground coefficient maps. -/
@[reassoc]
theorem coefficientTriangleComparison_inverse_naturality
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) :
    (regularCoefficientTriangleFunctor k A).map f ≫
        (coefficientTriangleComparison k A).inv.app N =
      (coefficientTriangleComparison k A).inv.app M ≫
        (alternatingCoefficientTriangleFunctor k A).map f :=
  (coefficientTriangleComparison k A).inv.naturality f

/-- The inverse first component is the actual extended reverse prefix map. -/
theorem coefficientTriangleComparison_inv_hom₁ (M : ModuleCat.{max u w} k) :
    ((coefficientTriangleComparison k A).inv.app M).hom₁ =
      Q.map (E.map (coefficientPrefixHomotopyEquiv k A M).inv) := by
  apply (cancel_mono ((coefficientTriangleComparison k A).hom.app M).hom₁).1
  rw [Iso.inv_hom_id_triangle_hom₁]
  rw [← Q.map_comp, ← E.map_comp]
  have h := (coefficientPrefixHomotopyEquiv k A M).homotopyInvHomId.extend
    ComplexShape.embeddingDownNat
  simpa only [HomologicalComplex.extendMap_comp, HomologicalComplex.extendMap_id,
    Functor.map_id] using (HomotopyCategory.eq_of_homotopy _ _ h).symm

/-- The inverse second component is the actual extended reverse full map. -/
theorem coefficientTriangleComparison_inv_hom₂ (M : ModuleCat.{max u w} k) :
    ((coefficientTriangleComparison k A).inv.app M).hom₂ =
      Q.map (E.map (coefficientFullHomotopyEquiv k A M).inv) := by
  apply (cancel_mono ((coefficientTriangleComparison k A).hom.app M).hom₂).1
  rw [Iso.inv_hom_id_triangle_hom₂]
  rw [← Q.map_comp, ← E.map_comp]
  have h := (coefficientFullHomotopyEquiv k A M).homotopyInvHomId.extend
    ComplexShape.embeddingDownNat
  simpa only [HomologicalComplex.extendMap_comp, HomologicalComplex.extendMap_id,
    Functor.map_id] using (HomotopyCategory.eq_of_homotopy _ _ h).symm

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
