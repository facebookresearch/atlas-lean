/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.SequentialMilnorAmplitudeFinsuppData
public import MathlibExtTest.Algebra.Homology.SequentialHolimFinsuppPhantoms
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeMaps
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeBands

/-!
# A nonzero top obstruction for the finite-support shift tower

Place the prepend-zero shift tower on ℕ →₀ F₂ in cochain degree zero.
Every stage has cohomology only in degree zero, while a nonzero R¹lim
class maps under the Milnor injection to a nonzero H¹(holim K) class.
Its projection to every stage and its Milnor edge value are zero.

Thus the homotopy limit has upper bound one but not upper bound zero.
The top-cohomology tower is not Mittag–Leffler.
This is a homotopy-limit computation; an RΓ interpretation requires
a separate comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialMilnorAmplitudeFinsupp

open SequentialMilnorAmplitudeFinsuppData

abbrev K := degreeZeroTower A

theorem stage_bound : SequentialMilnorAmplitude.StageLE K 0 := by
  intro n q hq
  exact isZero_single_obj_homology (ComplexShape.up ℤ) 0 (A.obj (op n)) q (by omega)

theorem stage_lower_bound : SequentialMilnorAmplitudeBands.StageGE K 0 := by
  intro n q hq
  exact isZero_single_obj_homology (ComplexShape.up ℤ) 0 (A.obj (op n)) q (by omega)

abbrev hZeroIso := SequentialHolimFinsuppPhantoms.hZeroIso A

def topClass : SequentialMilnorAmplitude.topObstruction K 0 :=
  (SequentialCoefficient.derivedOne.map hZeroIso.hom).hom basis

theorem topClass_ne_zero : topClass ≠ 0 :=
  SequentialHolimFinsuppPhantoms.transferred_ne_zero A basis basis_ne_zero

theorem topTower_not_MittagLeffler : ¬ (sequentialHomologyTower K 0).IsSequentialMittagLeffler := by
  intro h
  change (sequentialHomologyTower K 0 ⋙ forget (ModuleCat k)).IsMittagLeffler at h
  have hA := h.of_iso (isoWhiskerRight hZeroIso.symm (forget (ModuleCat k)))
  exact not_MittagLeffler hA

def holimClass : (sequentialHomotopyLimit K).homology 1 :=
  (SequentialMilnorAmplitude.topIso K 0 stage_bound).hom.hom topClass

theorem holimClass_read :
    (SequentialMilnorAmplitude.topIso K 0 stage_bound).inv.hom holimClass = topClass :=
  ModuleCat.inv_hom_apply _ _

theorem holimClass_ne_zero : holimClass ≠ 0 := by
  intro h
  exact topClass_ne_zero (by rw [← holimClass_read, h, map_zero])

/-- The Milnor injection sends topClass to holimClass. -/
theorem native_injection_value :
    (SequentialHolimDerivedMilnor.injection K 0 1 (by rfl)).hom topClass = holimClass := rfl

theorem holim_above_one_zero (q : ℤ) (hq : 1 < q) : IsZero ((sequentialHomotopyLimit K).homology q) :=
  SequentialMilnorAmplitude.one_step stage_bound q hq

theorem holim_one_not_isZero : ¬ IsZero ((sequentialHomotopyLimit K).homology 1) := by
  intro h
  have hid := h.eq_of_src (𝟙 _) 0
  exact holimClass_ne_zero (congrArg (fun f => f.hom holimClass) hid)

theorem holim_not_sharp : ¬ SequentialMilnorAmplitude.HolimLE K 0 := by
  intro h
  exact holim_one_not_isZero (h 1 (by decide))

theorem stage_invisible (n : ℕ) :
    (homologyMap (SequentialHolimTriangles.stage K n) 1).hom holimClass = 0 := by
  rw [SequentialMilnorAmplitudeMaps.top_stage_zero stage_bound]
  rfl

theorem edge_invisible : (SequentialHolimDerivedMilnor.edge K 0 1 (by rfl)).hom holimClass = 0 := by
  rw [SequentialMilnorAmplitudeMaps.top_edge_zero stage_bound]
  rfl

example : SequentialMilnorAmplitudeBands.HolimBand K 0 1 :=
  SequentialMilnorAmplitudeBands.one_step_band ⟨stage_lower_bound, stage_bound⟩

end SequentialMilnorAmplitudeFinsupp
