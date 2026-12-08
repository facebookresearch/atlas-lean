/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.SequentialMilnorAmplitudeUnboundedLower
public import MathlibExt.Algebra.Homology.SequentialRlimAmplitude
public import MathlibExt.Algebra.Homology.SequentialSplitRlimUnits
public import MathlibExt.Algebra.Homology.ZeroFamilyConstantModels

/-!
# A sharp actual native Rlim amplitude bound with unbounded lower degrees

The original finite-dimensional F2 zero family in all nonpositive degrees
is put in the actual constant-system complex. Its actual tower is the
same unbounded-lower cohomological family. Original identity transition
sections earn top R1lim vanishing and computation by the native Rlim unit.

The native Rlim amplitude theorem therefore gives the sharp zero upper
bound on this actual system complex. The actual native realization retains
the original holim cohomology bound. No identification with RΓ or another
total derived model is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialRlimAmplitudeUnboundedLower

open SequentialMilnorAmplitudeUnboundedLower

abbrev Sys := ℕᵒᵖ ⥤ C
abbrev I := ZeroFamilyConstantModels.complex X

local instance : HasDerivedCategory C := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard

theorem stage_bound : SequentialMilnorAmplitude.StageLE (InverseSystemInjectiveModels.tower I) 0 := by
  intro n q hq
  have e := ZeroDifferentialFamilyMaps.coefficientIso ((evaluation ℕᵒᵖ C).obj (op n))
    (ZeroFamilyConstantModels.family X)
  have hz : IsZero ((ZeroDifferentialFamily.complex X).homology q) :=
    SequentialMilnorAmplitudeUnboundedLower.stage_bound n q hq
  exact (Iso.isZero_iff ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) q).mapIso e)).mpr hz

def topSections (n : ℕ) (_ : 0 ≤ n) :
    ((InverseSystemInjectiveModels.tower I).obj (op n)).homology 0 ⟶
      ((InverseSystemInjectiveModels.tower I).obj (op (n + 1))).homology 0 := 𝟙 _

theorem topSections_id (n : ℕ) (hn : 0 ≤ n) : topSections n hn ≫
    (sequentialHomologyTower (InverseSystemInjectiveModels.tower I) 0)
      .map (homOfLE (Nat.le_succ n)).op = 𝟙 _ := by
  change 𝟙 _ ≫ homologyMap (𝟙 _) 0 = 𝟙 _
  rw [homologyMap_id, Category.id_comp]

theorem top_isZero : IsZero (SequentialMilnorAmplitude.topObstruction
    (InverseSystemInjectiveModels.tower I) 0) :=
  SequentialMilnorAmplitudeConditions.top_isZero_of_eventual_sections 0 topSections topSections_id

theorem sharp_native_Rlim : SequentialRlimAmplitude.LE I 0 :=
  SequentialRlimAmplitude.sharp stage_bound top_isZero

def sections : SequentialDegreeSections (InverseSystemInjectiveModels.tower I) := fun _ _ => 𝟙 _

theorem sections_id (q : ℤ) (n : ℕ) : sections q n ≫
    ((InverseSystemInjectiveModels.tower I).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

example : IsIso (AbelianInverseSystemDerivedLimit.unit I) :=
  SequentialSplitRlimUnits.unit_isIso I sections sections_id

example (q : ℤ) (hq : 0 < q) :
    IsZero ((SequentialRlimAmplitude.H (C := C) q).obj
      ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).obj (DerivedCategory.Q.obj I))) :=
  sharp_native_Rlim q hq

end SequentialRlimAmplitudeUnboundedLower
