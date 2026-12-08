/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeBands
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeEdge
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeMaps
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Homotopy limits of inverse systems in a single degree

Place an inverse system A in cochain degree a and let K be the resulting
tower. Its homotopy limit has cohomology only in degrees a and a+1, with
isomorphisms H^a(holim K) ≅ lim A and R¹lim A ≅ H^(a+1)(holim K).

The isomorphisms come from the Milnor edge and injection and are natural
in maps of inverse systems. The sharp upper bound a holds exactly when
R¹lim A vanishes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialSingleDegreeAmplitude

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude SequentialMilnorAmplitudeBands

def tower (A : ℕᵒᵖ ⥤ C) (a : ℤ) : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  A ⋙ single C (ComplexShape.up ℤ) a

theorem stage_upper (A : ℕᵒᵖ ⥤ C) (a : ℤ) : StageLE (tower A a) a := by
  intro n q hq
  exact isZero_single_obj_homology (ComplexShape.up ℤ) a (A.obj (op n)) q (by omega)

theorem stage_lower (A : ℕᵒᵖ ⥤ C) (a : ℤ) : StageGE (tower A a) a := by
  intro n q hq
  exact isZero_single_obj_homology (ComplexShape.up ℤ) a (A.obj (op n)) q (by omega)

theorem band (A : ℕᵒᵖ ⥤ C) (a : ℤ) : HolimBand (tower A a) a (a + 1) :=
  one_step_band ⟨stage_lower A a, stage_upper A a⟩

/-- The degree-a cohomology tower of A placed in degree a is naturally isomorphic to A. -/
def homologyTowerIso (A : ℕᵒᵖ ⥤ C) (a : ℤ) : A ≅ sequentialHomologyTower (tower A a) a :=
  NatIso.ofComponents (fun n => (singleObjHomologySelfIso (ComplexShape.up ℤ) a (A.obj n)).symm)
    (fun f => (singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) a (A.map f)).symm)

@[reassoc]
theorem homologyTowerIso_naturality {A B : ℕᵒᵖ ⥤ C} (a : ℤ) (f : A ⟶ B) :
    f ≫ (homologyTowerIso B a).hom = (homologyTowerIso A a).hom ≫
      sequentialHomologyTowerMap (Functor.whiskerRight f (single C (ComplexShape.up ℤ) a)) a := by
  ext n
  exact (singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) a (f.app n)).symm

def topIso (A : ℕᵒᵖ ⥤ C) (a : ℤ) :
    SequentialCoefficient.derivedOne.obj A ≅ (sequentialHomotopyLimit (tower A a)).homology (a + 1) :=
  SequentialCoefficient.derivedOne.mapIso (homologyTowerIso A a) ≪≫
    SequentialMilnorAmplitude.topIso (tower A a) a (stage_upper A a)

@[reassoc]
theorem topIso_value (A : ℕᵒᵖ ⥤ C) (a : ℤ) :
    (topIso A a).hom = SequentialCoefficient.derivedOne.map (homologyTowerIso A a).hom ≫
      SequentialHolimDerivedMilnor.injection (tower A a) a (a + 1) (by omega) := by
  simp only [topIso, Iso.trans_hom, Functor.mapIso_hom, SequentialMilnorAmplitude.topIso_hom]

theorem preceding_isZero (A : ℕᵒᵖ ⥤ C) (a : ℤ) :
    IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower (tower A a) (a - 1))) :=
  SequentialMilnorZeroEndpoints.derivedOne_isZero _ (fun n =>
    isZero_single_obj_homology (ComplexShape.up ℤ) a (A.obj (op n)) (a - 1) (by omega))

def edgeIso (A : ℕᵒᵖ ⥤ C) (a : ℤ) :
    (sequentialHomotopyLimit (tower A a)).homology a ≅ limit A :=
  SequentialMilnorAmplitudeEdge.iso (tower A a) (a - 1) a (by omega) (preceding_isZero A a) ≪≫
    HasLimit.isoOfNatIso (homologyTowerIso A a).symm

@[reassoc]
theorem edgeIso_value (A : ℕᵒᵖ ⥤ C) (a : ℤ) :
    (edgeIso A a).hom = SequentialHolimDerivedMilnor.edge (tower A a) (a - 1) a (by omega) ≫
      limMap (homologyTowerIso A a).inv := by
  simp only [edgeIso, Iso.trans_hom, SequentialMilnorAmplitudeEdge.iso_hom]
  congr 1
  apply limit.hom_ext
  intro n
  rw [HasLimit.isoOfNatIso_hom_π, limMap_π]
  rfl

theorem sharp_iff (A : ℕᵒᵖ ⥤ C) (a : ℤ) :
    HolimLE (tower A a) a ↔ IsZero (SequentialCoefficient.derivedOne.obj A) := by
  rw [SequentialMilnorAmplitude.sharp_iff_top_isZero (stage_upper A a)]
  exact (Iso.isZero_iff (SequentialCoefficient.derivedOne.mapIso (homologyTowerIso A a))).symm

@[reassoc]
theorem topIso_naturality {A B : ℕᵒᵖ ⥤ C} (a : ℤ) (f : A ⟶ B) :
    SequentialCoefficient.derivedOne.map f ≫ (topIso B a).hom =
      (topIso A a).hom ≫ homologyMap (sequentialHomotopyLimitMap
        (Functor.whiskerRight f (single C (ComplexShape.up ℤ) a))) (a + 1) := by
  rw [topIso_value, topIso_value]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, homologyTowerIso_naturality, Functor.map_comp,
    SequentialHolimDerivedMilnor.injection_naturality]

@[reassoc]
theorem edgeIso_naturality {A B : ℕᵒᵖ ⥤ C} (a : ℤ) (f : A ⟶ B) :
    homologyMap (sequentialHomotopyLimitMap
        (Functor.whiskerRight f (single C (ComplexShape.up ℤ) a))) a ≫ (edgeIso B a).hom =
      (edgeIso A a).hom ≫ limMap f := by
  rw [edgeIso_value, edgeIso_value]
  simp only [Category.assoc]
  rw [SequentialHolimDerivedMilnor.edge_naturality_assoc]
  have hi : sequentialHomologyTowerMap (Functor.whiskerRight f (single C (ComplexShape.up ℤ) a)) a ≫
      (homologyTowerIso B a).inv = (homologyTowerIso A a).inv ≫ f := by
    apply (cancel_epi (homologyTowerIso A a).hom).1
    rw [← Category.assoc, ← homologyTowerIso_naturality]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
  rw [← limMap_comp, hi, limMap_comp]
  simp only [Category.assoc]

end CochainComplex.SequentialSingleDegreeAmplitude
