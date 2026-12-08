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
# The actual non-ML top-degree loss in native holim amplitude

The original F2 prepend-zero tower is put in native degree-zero single
complexes. Every actual stage has cohomology only in degree zero, while
the actual top R1lim class is nonzero. Its image under the earned top
Milnor isomorphism is nonzero H1 of the original native holim and has
zero value at every native stage.

Thus the one-step amplitude bound holds and the sharp zero upper bound
fails for this actual non-ML top tower. The original diagonal and W
inclusion maps retain their previously earned nonzero/zero readouts.
This is a native holim client, without an identification with RΓ or an
assertion about a sharp finite-amplitude theorem for another functor.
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

/-- The actual native Milnor injection is the same original map as the
top amplitude isomorphism in this importing coefficient world. -/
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
