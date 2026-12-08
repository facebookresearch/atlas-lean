/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeMaps
public import MathlibExt.Algebra.Homology.AbelianInverseSystemDerivedLimit

/-!
# Cohomological bounds for derived inverse limits

For a complex I of inverse systems, its cohomological realization gives
H^q(Rlim I) ≅ H^q(holim K), where K is the associated tower of complexes.
A uniform stage upper bound a gives an upper bound a+1 for Rlim I.
The top isomorphism is R¹lim H^a(K_n) ≅ H^(a+1)(Rlim I).

The sharper upper bound a is equivalent to vanishing of this obstruction,
and the top isomorphism is natural in maps of complexes of inverse systems.
These statements concern the derived inverse-limit functor.
An identification with RΓ requires a separate comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialRlimAmplitude

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude

abbrev H (q : ℤ) := AbelianInverseSystemDerivedLimit.homologyFunctor (C := C) q
abbrev RF := AbelianInverseSystemDerivedLimit.derivedLimit (C := C)
abbrev tower (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) := InverseSystemInjectiveModels.tower I

def LE (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ) : Prop :=
  ∀ q : ℤ, a < q → IsZero ((H (C := C) q).obj ((RF (C := C)).obj (DerivedCategory.Q.obj I)))

/-- The homotopy-limit realization transfers the upper bound a+1 to Rlim I. -/
theorem one_step {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ} (hI : StageLE (tower I) a) : LE I (a + 1) := by
  intro q hq
  exact (Iso.isZero_iff (AbelianInverseSystemDerivedLimit.homologyRealization I q)).mpr
    (SequentialMilnorAmplitude.one_step hI q hq)

theorem sharp {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ} (hI : StageLE (tower I) a)
    (hTop : IsZero (topObstruction (tower I) a)) : LE I a := by
  intro q hq
  exact (Iso.isZero_iff (AbelianInverseSystemDerivedLimit.homologyRealization I q)).mpr
    (SequentialMilnorAmplitude.sharp hI hTop q hq)

def topIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ) (hI : StageLE (tower I) a) :
    topObstruction (tower I) a ≅
      (H (C := C) (a + 1)).obj ((RF (C := C)).obj (DerivedCategory.Q.obj I)) :=
  SequentialMilnorAmplitude.topIso (tower I) a hI ≪≫
    (AbelianInverseSystemDerivedLimit.homologyRealization I (a + 1)).symm

@[reassoc]
theorem topIso_realization (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ) (hI : StageLE (tower I) a) :
    (topIso I a hI).hom ≫ (AbelianInverseSystemDerivedLimit.homologyRealization I (a + 1)).hom =
      SequentialHolimDerivedMilnor.injection (tower I) a (a + 1) (by omega) := by
  simp only [topIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, SequentialMilnorAmplitude.topIso_hom]

theorem sharp_iff_top_isZero {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ} (hI : StageLE (tower I) a) :
    LE I a ↔ IsZero (topObstruction (tower I) a) := by
  constructor
  · intro h
    exact (Iso.isZero_iff (topIso I a hI)).mpr (h (a + 1) (by omega))
  · exact sharp hI

/-- The top R¹lim isomorphism is natural in maps of complexes of inverse systems. -/
@[reassoc]
theorem topIso_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} {a : ℤ}
    (hI : StageLE (tower I) a) (hJ : StageLE (tower J) a) (f : I ⟶ J) :
    SequentialCoefficient.derivedOne.map
        (sequentialHomologyTowerMap (InverseSystemInjectiveModels.towerMap f) a) ≫
        (topIso J a hJ).hom = (topIso I a hI).hom ≫
      (H (C := C) (a + 1)).map ((RF (C := C)).map (DerivedCategory.Q.map f)) := by
  apply (cancel_mono (AbelianInverseSystemDerivedLimit.homologyRealization J (a + 1)).hom).1
  simp only [Category.assoc]
  rw [topIso_realization, AbelianInverseSystemDerivedLimit.homologyRealization_naturality,
    topIso_realization_assoc]
  exact SequentialMilnorAmplitudeMaps.topIso_naturality hI hJ
    (InverseSystemInjectiveModels.towerMap f)

end CochainComplex.SequentialRlimAmplitude
