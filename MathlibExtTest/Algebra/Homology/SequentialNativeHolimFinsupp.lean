/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialResolutionNativeHolim
public import MathlibExtTest.Algebra.Homology.SequentialDerivedConnectingFinsupp

/-!
# Native holim map values on the original finite-support connecting class

The coefficient world is ModuleCat over 𝔽₂. The original finite-support
extension, shift kernel, constant scalar quotient, diagonal coefficient map,
and nonzero connecting classes are all reused from the existing client.

The actual native shifted-cone holim map of the diagonal sends the original
class to its previously constructed nonzero diagonal class. The actual native
holim map of the kernel inclusion sends the same original class to zero in W.
The actual native descent on injective-resolution limit H¹ gives the same
diagonal value under the earned resolution/holim comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace SequentialNativeHolimFinsupp

abbrev k := SequentialDerivedConnectingFinsupp.k

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{0} k) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev A := SequentialDerivedConnectingFinsupp.kernelTower
abbrev B := SequentialDerivedConnectingFinsupp.pairKernelTower

/-- The map is native homology of the actual shifted-cone diagonal tower map. -/
def diagonalMap : (CochainComplex.NativeSequentialHolimOne.object A).homology 1 ⟶
    (CochainComplex.NativeSequentialHolimOne.object B).homology 1 :=
  homologyMap (CochainComplex.NativeSequentialHolimOne.map
    SequentialDerivedConnectingFinsupp.diagonalTowerMap) 1

/-- Reading this actual native map gives the actual right-derived diagonal map. -/
theorem diagonalMap_read :
    (CochainComplex.SequentialNativeDerivedHolim.iso B).hom.hom
      (diagonalMap.hom SequentialDerivedConnectingFinsupp.holimClass) =
        SequentialDerivedConnectingFinsupp.diagonalClass := by
  change (diagonalMap ≫ (CochainComplex.SequentialNativeDerivedHolim.iso B).hom).hom
    SequentialDerivedConnectingFinsupp.holimClass = _
  rw [diagonalMap, CochainComplex.SequentialNativeDerivedHolim.iso_naturality,
    ModuleCat.comp_apply, SequentialDerivedConnectingFinsupp.holimClass_read]; rfl

/-- The actual native diagonal map has exactly the existing nonzero target class. -/
theorem diagonalMap_value :
    diagonalMap.hom SequentialDerivedConnectingFinsupp.holimClass =
      SequentialDerivedConnectingFinsupp.diagonalHolimClass := by
  have h : (CochainComplex.SequentialNativeDerivedHolim.iso B).hom.hom
        (diagonalMap.hom SequentialDerivedConnectingFinsupp.holimClass) =
      (CochainComplex.SequentialNativeDerivedHolim.iso B).hom.hom
        SequentialDerivedConnectingFinsupp.diagonalHolimClass := by
    rw [diagonalMap_read, SequentialDerivedConnectingFinsupp.diagonalHolimClass_read]; rfl
  have hi := congrArg (CochainComplex.SequentialNativeDerivedHolim.iso B).inv.hom h
  simpa only [ModuleCat.inv_hom_apply] using hi

/-- Native holim functoriality preserves this genuinely nonzero diagonal obstruction. -/
theorem diagonalMap_value_ne_zero :
    diagonalMap.hom SequentialDerivedConnectingFinsupp.holimClass ≠ 0 := by
  rw [diagonalMap_value]
  exact SequentialDerivedConnectingFinsupp.diagonalHolimClass_ne_zero

/-- The actual native holim image in the original W extension is zero. -/
theorem inclusionMap_value_zero :
    (homologyMap (CochainComplex.NativeSequentialHolimOne.map FinsuppShiftConnecting.inclusion) 1).hom
      SequentialDerivedConnectingFinsupp.holimClass = 0 := by
  change (CochainComplex.SequentialHolimRightDerived.connecting
    FinsuppShiftConnecting.system FinsuppShiftConnecting.system_shortExact ≫
      homologyMap (CochainComplex.NativeSequentialHolimOne.map FinsuppShiftConnecting.system.f) 1).hom
        FinsuppShiftConnecting.scalarUnit = 0
  rw [CochainComplex.SequentialNativeDerivedHolim.connecting_middle_zero]; rfl

/-- The actual limit-resolution H¹ class has exactly the original native holim class. -/
theorem resolutionClass_holim_value (I : InjectiveResolution A) :
    (CochainComplex.SequentialResolutionNativeHolim.iso I).hom.hom
      (SequentialDerivedConnectingFinsupp.resolutionClass I) =
        SequentialDerivedConnectingFinsupp.holimClass := by
  change (SequentialResolutionConnecting.connecting FinsuppShiftConnecting.system
    FinsuppShiftConnecting.system_shortExact I ≫
      (CochainComplex.SequentialResolutionNativeHolim.iso I).hom).hom
        FinsuppShiftConnecting.scalarUnit = _
  rw [CochainComplex.SequentialResolutionNativeHolim.connecting_agreement]; rfl

/-- The actual homology map of native descent between chosen resolutions
has the same diagonal value as the actual native holim map. -/
theorem chosenDescent_diagonal_value :
    (CochainComplex.SequentialResolutionNativeHolim.iso (injectiveResolution B)).hom.hom
      ((SequentialResolutionConnecting.chosenMap
        SequentialDerivedConnectingFinsupp.diagonalTowerMap).hom
          (SequentialDerivedConnectingFinsupp.resolutionClass (injectiveResolution A))) =
      SequentialDerivedConnectingFinsupp.diagonalHolimClass := by
  change (SequentialResolutionConnecting.chosenMap
    SequentialDerivedConnectingFinsupp.diagonalTowerMap ≫
      (CochainComplex.SequentialResolutionNativeHolim.iso (injectiveResolution B)).hom).hom
        (SequentialDerivedConnectingFinsupp.resolutionClass (injectiveResolution A)) = _
  rw [CochainComplex.SequentialResolutionNativeHolim.chosenMap_naturality,
    ModuleCat.comp_apply, resolutionClass_holim_value]
  simpa only [diagonalMap] using diagonalMap_value

/-- The actual native descent therefore retains a nonzero class in the
actual inverse-resolution limit, not only in a selected presentation. -/
theorem chosenDescent_diagonal_ne_zero :
    (SequentialResolutionConnecting.chosenMap SequentialDerivedConnectingFinsupp.diagonalTowerMap).hom
      (SequentialDerivedConnectingFinsupp.resolutionClass (injectiveResolution A)) ≠ 0 := by
  intro hz
  apply SequentialDerivedConnectingFinsupp.diagonalHolimClass_ne_zero
  rw [← chosenDescent_diagonal_value, hz, map_zero]

end SequentialNativeHolimFinsupp
