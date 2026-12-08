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
# Actual native unbounded Rlim amplitude through its earned holim realization

The published native Rlim realization identifies its cohomology with the
actual product-difference holim of the original system-complex tower.
The generic Milnor bounds therefore give one-step and sharp bounds for
this actual Rlim functor. The top obstruction is still the original
R1lim of the original top cohomology tower.

Its top isomorphism and original native map naturality retain the actual
Rlim arrows. This is an earned comparison for native Rlim of system
complexes; no identification with an unrelated derived-section functor
or actual resolution totalization is assumed.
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

/-- The actual native realization transfers the original Milnor bound. -/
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

/-- The original native Rlim map is the actual map on top obstruction
cohomology under the two earned top identifications. -/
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
