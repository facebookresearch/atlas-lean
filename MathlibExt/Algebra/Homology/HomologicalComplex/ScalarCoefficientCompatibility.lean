/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionHomology
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyComposition

/-!
# Compatibility of scalar extension and arbitrary-coefficient homology

Restricted scalar extension is the actual coefficient tensor by S.
The S-linear native homology comparison and the arbitrary-coefficient
R-linear comparison agree through that actual scalar view and the
native exact restriction comparison. Their cycles comparisons agree
as well.

These identities fix the comparison used when moving between
coefficient-map calculations and actual S-linear scalar-extension
homology. They retain the original scalar and carrier universes and
do not require flatness of the scalar ring homomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "MS" => ModuleCat.{max u v w} S
local notation "ChR" => ChainComplex MR ℕ
local notation "ChS" => ChainComplex MS ℕ
local notation "E" => ModuleCat.extendScalars.{u, v, max u v w}
local notation "G" => ModuleCat.restrictScalars.{max u v w}

/-- The actual restricted extended complex is the original coefficient tensor complex. -/
def restrictedExtensionComplexIso (f : R →+* S) (K : ChR) :
    ModuleCat.originalCoefficientTensorComplex R K (ModuleCat.ScalarBaseChange.coefficient f) ≅
      (restriction f).obj ((extension f).obj K) :=
  Hom.isoOfComponents
    (fun n => (ModuleCat.ScalarBaseChange.restrictedExtensionIso f).app (K.X n))
    (fun i j _ => ((ModuleCat.ScalarBaseChange.restrictedExtensionIso f).hom.naturality
      (K.d i j)).symm)

/-- Exact scalar restriction has its native homology comparison for every actual target complex. -/
def restrictionHomologyIso (f : R →+* S) (K : ChS) (n : ℕ) :
    ((restriction f).obj K).homology n ≅ (G f).obj (K.homology n) :=
  (K.sc n).mapHomologyIso (G f)

/-- Exact scalar restriction has its native cycles comparison without a coefficient condition. -/
def restrictionCyclesIso (f : R →+* S) (K : ChS) (n : ℕ) :
    ((restriction f).obj K).cycles n ≅ (G f).obj (K.cycles n) :=
  (K.sc n).mapCyclesIso (G f)

variable (f : R →+* S) (K : ChR)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- The S-linear comparison agrees with the original arbitrary-coefficient comparison after restriction. -/
@[reassoc]
theorem scalar_coefficient_homology_comparison (n : ℕ) :
    homologyMap (restrictedExtensionComplexIso f K).hom n ≫
        (restrictionHomologyIso f ((extension f).obj K) n).hom ≫
        (G f).map (scalarExtensionHomologyIso f K hX hH n).hom =
      (flatCoefficientHomologyIso K hX hH (ModuleCat.ScalarBaseChange.coefficient f) n).hom ≫
        (ModuleCat.ScalarBaseChange.restrictedExtensionIso f).hom.app (K.homology n) := by
  letI := coefficient_leftHomology_preserved K hX hH
    (ModuleCat.ScalarBaseChange.coefficient f) n
  letI := extension_preservesLeftHomology f K hX hH n
  letI := ShortComplex.comp_preservesLeftHomology (K.sc n) (E f) (G f)
  have h := ShortComplex.mapHomologyIso_hom_mapNatTrans (K.sc n)
    (ModuleCat.ScalarBaseChange.restrictedExtensionIso f).hom
  rw [ShortComplex.mapHomologyIso_comp_hom] at h
  exact h

/-- The same actual scalar view identifies the two native cycles comparisons. -/
@[reassoc]
theorem scalar_coefficient_cycles_comparison (n : ℕ) :
    cyclesMap (restrictedExtensionComplexIso f K).hom n ≫
        (restrictionCyclesIso f ((extension f).obj K) n).hom ≫
        (G f).map (scalarExtensionCyclesIso f K hX hH n).hom =
      (flatCoefficientCyclesIso K hX hH (ModuleCat.ScalarBaseChange.coefficient f) n).hom ≫
        (ModuleCat.ScalarBaseChange.restrictedExtensionIso f).hom.app (K.cycles n) := by
  letI := coefficient_leftHomology_preserved K hX hH
    (ModuleCat.ScalarBaseChange.coefficient f) n
  letI := extension_preservesLeftHomology f K hX hH n
  letI := ShortComplex.comp_preservesLeftHomology (K.sc n) (E f) (G f)
  have h := ShortComplex.mapCyclesIso_hom_mapNatTrans (K.sc n)
    (ModuleCat.ScalarBaseChange.restrictedExtensionIso f).hom
  rw [ShortComplex.mapCyclesIso_comp_hom] at h
  exact h

end HomologicalComplex.ScalarBaseChange
