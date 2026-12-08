/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialTailStrictSquare
public import MathlibExt.Algebra.Homology.SequentialCofinalDerivedLimit
public import MathlibExt.Algebra.Homology.FunctorComplexReordering

/-!
# Finite-tail homotopy limits and unbounded derived limits

Let C be an abelian category with enough injectives and exact countable
products. Under the realization of an unbounded derived inverse limit
as a sequential homotopy limit, cofinal restriction to a finite tail
agrees with the map induced by product-coordinate selection.

For K-injective complexes of inverse systems, the invertible derived unit
and the augmentation square identify these maps. K-injective resolutions
and naturality extend the equality to every complex of inverse systems.
The tail homotopy-limit map is a quasi-isomorphism, also for a tower
presented directly as a functor to cochain complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialTailDerivedAgreement

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)] (k : ℕ)

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

abbrev reindexed (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  (SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).obj I
abbrev tailMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  SequentialTailNativeHolim.map k (InverseSystemInjectiveModels.tower I)

@[reassoc]
theorem model_agreement (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    (AbelianInverseSystemDerivedLimit.realization I).hom ≫ DerivedCategory.Q.map (tailMap k I) =
      SequentialCofinalDerivedLimit.reindexedMap (SequentialCofinalIndex.tail k) I ≫
        (AbelianInverseSystemDerivedLimit.realization (reindexed k I)).hom := by
  haveI := AbelianInverseSystemDerivedLimit.unit_isIso_of_isKInjective I
  apply (cancel_epi (AbelianInverseSystemDerivedLimit.unit I)).1
  simp only [Category.assoc]
  rw [AbelianInverseSystemDerivedLimit.unit_realization_assoc, ← Functor.map_comp,
    SequentialTailStrictSquare.square, Functor.map_comp,
    SequentialCofinalDerivedLimit.unit_reindexedMap_assoc,
    AbelianInverseSystemDerivedLimit.unit_realization]

theorem model_map_quasiIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    QuasiIso (tailMap k I) := by
  haveI : IsIso (DerivedCategory.Q.map (tailMap k I)) :=
    IsIso.of_isIso_fac_left (model_agreement k I)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).mp inferInstance

/-- A quasi-isomorphism of complexes of inverse systems induces an isomorphism
on their sequential homotopy limits in the derived category. -/
theorem holim_Q_map_isIso {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (f : I ⟶ J) [QuasiIso f] :
    IsIso (DerivedCategory.Q.map
      (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap f))) :=
  IsIso.of_isIso_fac_left (AbelianInverseSystemDerivedLimit.realization_naturality f).symm

/-- Restriction to a finite tail induces a quasi-isomorphism on the sequential
homotopy limit of any unbounded complex of inverse systems. -/
theorem map_quasiIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : QuasiIso (tailMap k I) := by
  let r := UnboundedInjectiveModels.rightResolution I
  haveI : QuasiIso r.w := r.hw
  haveI : r.X₁.obj.IsKInjective := r.X₁.property.1
  haveI := model_map_quasiIso k r.X₁.obj
  haveI : QuasiIso ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).map r.w) :=
    inferInstance
  haveI := holim_Q_map_isIso r.w
  haveI := holim_Q_map_isIso
    ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).map r.w)
  have hn := congrArg (fun f => DerivedCategory.Q.map f)
    (SequentialTailNativeHolim.naturality k (InverseSystemInjectiveModels.tower I)
      (InverseSystemInjectiveModels.towerMap r.w))
  simp only [Functor.map_comp] at hn
  haveI : IsIso (DerivedCategory.Q.map (tailMap k I)) := IsIso.of_isIso_fac_right hn.symm
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).mp inferInstance

/-- The realization of Rlim identifies cofinal restriction to a finite tail
with the product-selection map on sequential homotopy limits. -/
@[reassoc]
theorem agreement (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (AbelianInverseSystemDerivedLimit.realization I).hom ≫ DerivedCategory.Q.map (tailMap k I) =
      SequentialCofinalDerivedLimit.reindexedMap (SequentialCofinalIndex.tail k) I ≫
        (AbelianInverseSystemDerivedLimit.realization (reindexed k I)).hom := by
  let r := UnboundedInjectiveModels.rightResolution I
  haveI : QuasiIso r.w := r.hw
  haveI : r.X₁.obj.IsKInjective := r.X₁.property.1
  haveI : QuasiIso ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).map r.w) :=
    inferInstance
  haveI := holim_Q_map_isIso
    ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).map r.w)
  apply (cancel_mono (DerivedCategory.Q.map (sequentialHomotopyLimitMap
    (InverseSystemInjectiveModels.towerMap
      ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).map r.w))))).1
  have hn := congrArg (fun f => DerivedCategory.Q.map f)
    (SequentialTailNativeHolim.naturality k (InverseSystemInjectiveModels.tower I)
      (InverseSystemInjectiveModels.towerMap r.w))
  simp only [Functor.map_comp] at hn
  simp only [Category.assoc]
  rw [← hn, ← AbelianInverseSystemDerivedLimit.realization_naturality_assoc,
    ← AbelianInverseSystemDerivedLimit.realization_naturality,
    ← SequentialCofinalDerivedLimit.reindexedMap_naturality_assoc,
    model_agreement]

/-- For any inverse tower of cochain complexes, restriction to a finite tail
induces a quasi-isomorphism on sequential homotopy limits. -/
theorem map_quasiIso_tower (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    QuasiIso (SequentialTailNativeHolim.map k K) := by
  let I := (HomologicalComplex.FunctorComplexReordering.inverse (ComplexShape.up ℤ)).obj K
  let e := (HomologicalComplex.FunctorComplexReordering.counitIso (ComplexShape.up ℤ)).app K
  haveI := map_quasiIso k I
  have h := congrArg (fun f => DerivedCategory.Q.map f)
    (SequentialTailNativeHolim.naturality k (InverseSystemInjectiveModels.tower I) e.hom)
  simp only [Functor.map_comp] at h
  haveI : IsIso (DerivedCategory.Q.map (SequentialTailNativeHolim.map k K)) :=
    IsIso.of_isIso_fac_left h
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).mp inferInstance

end CochainComplex.SequentialTailDerivedAgreement
