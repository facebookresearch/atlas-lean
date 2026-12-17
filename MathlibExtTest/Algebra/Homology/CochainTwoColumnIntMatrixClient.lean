/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnHomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# A nonzero integer matrix client for the two-column APIs

In every degree the complex is `ℤ³`, with differential
`D = !![0, 1, 0; 0, 0, 0; 0, 0, 0]`. The commuting map is
`F = !![2, 1, 0; 0, 2, 0; 0, 0, 3]`.

The third coordinate vanishes on boundaries and therefore descends through
the native homology cokernel. On the third-axis class in degree `1`, this
coordinate reads the native two-column connecting map as `-3`. This detects
a nonzero homology class, a nonzero connecting map, and its odd-degree sign.
The same matrices exercise the native mapping-cocone projection and inverse.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.TwoColumnIntMatrixClient

abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (Fin 3 → ℤ)
abbrev I : ModuleCat ℤ := ModuleCat.of ℤ ℤ

def differentialMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 0, 0, 0; 0, 0, 0]

def mapMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 1, 0; 0, 2, 0; 0, 0, 3]

def differential : V ⟶ V := ModuleCat.ofHom differentialMatrix.mulVecLin
def mapComponent : V ⟶ V := ModuleCat.ofHom mapMatrix.mulVecLin

theorem differential_apply (x : Fin 3 → ℤ) : differential x = ![x 1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [differential, differentialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem mapComponent_apply (x : Fin 3 → ℤ) :
    mapComponent x = ![2 * x 0 + x 1, 2 * x 1, 3 * x 2] := by
  ext i
  fin_cases i <;>
    simp [mapComponent, mapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem differential_sq : differential ≫ differential = 0 := by
  ext x i
  change differential (differential x) i = 0
  fin_cases i <;> simp [differential_apply]

theorem mapComponent_comm : mapComponent ≫ differential = differential ≫ mapComponent := by
  ext x i
  change differential (mapComponent x) i = mapComponent (differential x) i
  fin_cases i <;> simp [differential_apply, mapComponent_apply]

theorem differential_ne_zero : differential ≠ 0 := by
  intro h
  have hx := congrArg (fun g : V ⟶ V => g ![0, 1, 0] 0) h
  change differential ![0, 1, 0] 0 = 0 at hx
  norm_num [differential_apply] at hx

def matrixComplex : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => V) (fun _ => differential) (fun _ => differential_sq)

def matrixMap : matrixComplex ⟶ matrixComplex where
  f _ := mapComponent
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simpa only [matrixComplex, CochainComplex.of_d] using mapComponent_comm

def thirdAxis : I ⟶ V := ModuleCat.ofHom
  { toFun := fun z => ![0, 0, z]
    map_add' := fun x y => by ext i; fin_cases i <;> simp
    map_smul' := fun a z => by ext i; fin_cases i <;> simp }

def thirdCoordinate : V ⟶ I := ModuleCat.ofHom
  { toFun := fun x => x 2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem thirdAxis_d : thirdAxis ≫ matrixComplex.d 1 2 = 0 := by
  change thirdAxis ≫ differential = 0
  ext z i
  change differential (thirdAxis z) i = 0
  fin_cases i <;> simp [thirdAxis, differential_apply]

theorem differential_thirdCoordinate : differential ≫ thirdCoordinate = 0 := by
  ext x
  change differential x 2 = 0
  simp [differential_apply]

def upperCycle : I ⟶ matrixComplex.cycles 1 :=
  matrixComplex.liftCycles thirdAxis 2 ((ComplexShape.up ℤ).next_eq' (by rfl)) thirdAxis_d

@[reassoc]
theorem upperCycle_i : upperCycle ≫ matrixComplex.iCycles 1 = thirdAxis := by
  simp [upperCycle]

def upperClass : I ⟶ matrixComplex.homology 1 := upperCycle ≫ matrixComplex.homologyπ 1

abbrev lower : CochainComplex (ModuleCat ℤ) ℤ := twoColumnLower (L := matrixComplex)

theorem lower_d_thirdCoordinate : lower.d 1 2 ≫ thirdCoordinate = 0 := by
  simpa only [lower, twoColumnLower, matrixComplex, CochainComplex.of_d] using
    differential_thirdCoordinate

/-- The coordinate functional descends through the actual native homology cokernel. -/
def lowerHomologyRead : lower.homology 2 ⟶ I :=
  (lower.homologyIsCokernel (i := 1) (j := 2)
    ((ComplexShape.up ℤ).prev_eq' (by rfl))).desc
      (CokernelCofork.ofπ (lower.iCycles 2 ≫ thirdCoordinate) (by
        rw [← Category.assoc, HomologicalComplex.toCycles_i]
        exact lower_d_thirdCoordinate))

theorem lower_homologyπ_read :
    lower.homologyπ 2 ≫ lowerHomologyRead = lower.iCycles 2 ≫ thirdCoordinate := by
  dsimp only [lowerHomologyRead]
  exact Cofork.IsColimit.π_desc _

def connecting : matrixComplex.homology 1 ⟶ lower.homology 2 :=
  (twoColumnShortComplex_shortExact matrixMap).δ 1 2 (by rfl)

/-- The third coordinate computes the native connecting map on the chosen upper class. -/
theorem connecting_detector : upperClass ≫ connecting ≫ lowerHomologyRead =
    (-1 : ℤ) • (thirdAxis ≫ mapComponent ≫ thirdCoordinate) := by
  calc
    _ = upperCycle ≫ twoColumnBoundaryCycle matrixMap 1 ≫
        lower.homologyπ 2 ≫ lowerHomologyRead := by
      simpa only [upperClass, connecting, Category.assoc] using
        congrArg (fun g => upperCycle ≫ g ≫ lowerHomologyRead)
          (twoColumn_homologyπ_δ matrixMap 1)
    _ = upperCycle ≫ twoColumnBoundaryRepresentative matrixMap 1 ≫ thirdCoordinate := by
      rw [lower_homologyπ_read]
      simp only [twoColumnBoundaryCycle, Category.assoc,
        HomologicalComplex.liftCycles_i_assoc]
    _ = (-1 : ℤ) • (thirdAxis ≫ mapComponent ≫ thirdCoordinate) := by
      change upperCycle ≫ ((-1 : ℤ) • (matrixComplex.iCycles 1 ≫ mapComponent)) ≫
        thirdCoordinate = _
      simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
        upperCycle_i_assoc]

theorem connecting_read (z : ℤ) :
    (upperClass ≫ connecting ≫ lowerHomologyRead) z = -3 * z := by
  rw [connecting_detector]
  change (((-1 : ℤ) • (thirdAxis ≫ mapComponent ≫ thirdCoordinate)).hom) z = -3 * z
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  change (-1 : ℤ) • thirdCoordinate (mapComponent (thirdAxis z)) = -3 * z
  simp [thirdAxis, thirdCoordinate, mapComponent_apply, smul_eq_mul]

theorem connecting_read_one :
    (upperClass ≫ connecting ≫ lowerHomologyRead) (1 : ℤ) = -3 := by
  simpa using connecting_read 1

theorem connecting_read_one_ne_three :
    (upperClass ≫ connecting ≫ lowerHomologyRead) (1 : ℤ) ≠ 3 := by
  rw [connecting_read_one]
  norm_num

theorem upperClass_ne_zero : upperClass ≠ 0 := by
  intro h
  have hx := connecting_read_one
  simp only [h, Category.zero_comp] at hx
  change (0 : ℤ) = -3 at hx
  norm_num at hx

theorem connecting_ne_zero : connecting ≠ 0 := by
  intro h
  have hx := connecting_read_one
  simp only [h, Category.zero_comp, Category.comp_zero] at hx
  change (0 : ℤ) = -3 at hx
  norm_num at hx

def coneLowerAxis : I ⟶ (mappingCocone matrixMap).X 1 :=
  thirdAxis ≫ biprod.inr ≫ (twoColumnMappingCoconeIso matrixMap).hom.f 1

theorem coneLowerAxis_snd :
    coneLowerAxis ≫ (mappingCocone.snd matrixMap).v 1 0 (by omega) =
      (-1 : ℤ) • thirdAxis := by
  simp only [coneLowerAxis, twoColumnMappingCoconeIso_hom, Category.assoc,
    twoColumnToMappingCocone_snd]
  simp [twoColumnSignedSnd, Preadditive.comp_zsmul]

theorem coneLowerAxis_roundtrip :
    coneLowerAxis ≫ (twoColumnMappingCoconeIso matrixMap).inv.f 1 ≫ biprod.snd =
      thirdAxis := by
  have hi : (twoColumnMappingCoconeIso matrixMap).hom.f 1 ≫
      (twoColumnMappingCoconeIso matrixMap).inv.f 1 = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun g : twoColumnBand matrixMap ⟶ twoColumnBand matrixMap => g.f 1)
        (twoColumnMappingCoconeIso matrixMap).hom_inv_id
  have hs : (twoColumnMappingCoconeIso matrixMap).hom.f 1 ≫
      (twoColumnMappingCoconeIso matrixMap).inv.f 1 ≫
        (biprod.snd : (twoColumnBand matrixMap).X 1 ⟶ V) = biprod.snd := by
    rw [← Category.assoc, hi, Category.id_comp]
  simp only [coneLowerAxis, Category.assoc, hs, biprod.inr_snd, Category.comp_id]

end CochainComplex.TwoColumnIntMatrixClient
