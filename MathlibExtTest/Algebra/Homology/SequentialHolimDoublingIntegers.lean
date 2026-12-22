/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitSingle
public import MathlibExt.Algebra.Homology.SequentialHolimDyadicArithmetic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A genuine nonzero H¹ class in the holim of the doubling integer tower

The tower has the actual degree-zero integer complex at every level and
transition multiplication by two. Its native product difference has zero
kernel. The alternating sequence 0,1 has no preimage: the two-step
telescope forces 3x_0+2 to be divisible by every 4^N. Its native cokernel
class is therefore nonzero, and the earned shifted-cone cohomology
comparison transports it to a nonzero H¹ class of the actual holim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex CochainComplex SequentialHolimDyadicArithmetic

namespace SequentialHolimDoublingIntegers

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The actual inverse tower of integers with every successor transition equal to two. -/
def integerTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofOpSequence (X := fun _ => Z) (fun _ => (2 : ℤ) • 𝟙 Z)

@[simp]
theorem integerTower_transition (n : ℕ) :
    integerTower.map (homOfLE (Nat.le_succ n)).op = (2 : ℤ) • 𝟙 Z := by
  simpa only [integerTower] using
    Functor.ofOpSequence_map_homOfLE_succ (fun _ => (2 : ℤ) • 𝟙 Z) n

/-- The actual constant degree-zero cochain tower. -/
def cochainTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ := degreeZeroTower integerTower

/-- Its holim is the defined native shifted cone, not an input model. -/
def holim : CochainComplex (ModuleCat.{0} ℤ) ℤ := sequentialHomotopyLimit cochainTower

/-- Native module products supply the actual integer-sequence chart. -/
def productIso : sequentialProduct integerTower ≅ ModuleCat.of ℤ (ℕ → ℤ) :=
  ModuleCat.piIsoPi (fun n : ℕ => integerTower.obj (op n))

def coordinate (x : sequentialProduct integerTower) (n : ℕ) : ℤ := (productIso.hom.hom x) n

/-- The native sequence chart preserves actual integer coefficients. -/
theorem coordinate_smul (r : ℤ) (x : sequentialProduct integerTower) (n : ℕ) :
    coordinate (r • x) n = r • coordinate x n := by
  change (productIso.hom.hom (r • x)) n = r • (productIso.hom.hom x) n
  rw [map_smul, Pi.smul_apply]

theorem coordinate_projection (x : sequentialProduct integerTower) (n : ℕ) :
    coordinate x n = (Pi.π (fun n : ℕ => integerTower.obj (op n)) n).hom x := by
  have h := congrArg (fun f => f.hom x)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun n : ℕ => integerTower.obj (op n)) n)
  simpa only [ModuleCat.comp_apply, productIso, coordinate, LinearMap.proj_apply] using h

/-- The sign and coefficient of the actual native difference are exposed on raw integers. -/
theorem difference_coordinate (x : sequentialProduct integerTower) (n : ℕ) :
    coordinate ((sequentialDifference integerTower).hom x) n =
      coordinate x n - 2 * coordinate x (n + 1) := by
  have h := congrArg (fun f : sequentialProduct integerTower ⟶ Z => f.hom x)
    (sequentialDifference_π integerTower n)
  rw [integerTower_transition] at h
  simpa [coordinate_projection, ModuleCat.comp_apply] using h

/-- Actual difference-kernel inputs have the homogeneous recurrence. -/
theorem difference_zero_input (x : sequentialProduct integerTower)
    (hx : (sequentialDifference integerTower).hom x = 0) : x = 0 := by
  have h : ∀ n, coordinate x n - 2 * coordinate x (n + 1) = 0 := by
    intro n
    rw [← difference_coordinate, hx]
    simp [coordinate]
  have hc : (fun n => coordinate x n) = 0 := homogeneous_sequence_zero _ h
  have hp : productIso.hom.hom x = 0 := hc
  have hi : Function.Injective productIso.hom.hom :=
    (ModuleCat.mono_iff_injective productIso.hom).mp inferInstance
  exact hi (by simpa only [map_zero] using hp)

instance integerDifference_mono : Mono (sequentialDifference integerTower) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  have hz : (sequentialDifference integerTower).hom (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (difference_zero_input (x - y) hz)

/-- The actual native kernel is zero. -/
theorem isZero_integerDifferenceKernel : IsZero (kernel (sequentialDifference integerTower)) :=
  isZero_kernel_of_mono _

/-- H⁰ of the actual shifted-cone holim is zero. -/
theorem holim_homology_zero : IsZero (holim.homology 0) :=
  IsZero.of_iso isZero_integerDifferenceKernel (degreeZeroTowerHolimHomologyZeroIso integerTower).symm

/-- The raw alternating sequence is placed into the actual categorical product. -/
def alternatingProduct : sequentialProduct integerTower := productIso.inv.hom alternating

@[simp]
theorem coordinate_alternatingProduct (n : ℕ) : coordinate alternatingProduct n = alternating n := by
  have h := congrArg (fun f : ModuleCat.of ℤ (ℕ → ℤ) ⟶ ModuleCat.of ℤ (ℕ → ℤ) =>
    (f.hom alternating) n) productIso.inv_hom_id
  simpa only [ModuleCat.comp_apply, productIso, alternatingProduct, coordinate] using h

/-- The alternating sequence has no preimage under the actual native product difference. -/
theorem alternatingProduct_has_no_difference_preimage :
    ¬ ∃ x : sequentialProduct integerTower,
      (sequentialDifference integerTower).hom x = alternatingProduct := by
  rintro ⟨x, hx⟩
  apply alternating_has_no_preimage
  refine ⟨fun n => coordinate x n, ?_⟩
  intro n
  rw [← difference_coordinate, hx, coordinate_alternatingProduct]

/-- Its actual native difference-cokernel class. -/
def alternatingCokernelClass : sequentialLimOne integerTower :=
  (sequentialLimOneπ integerTower).hom alternatingProduct

/-- The native module cokernel/quotient comparison proves this class is nonzero. -/
theorem alternatingCokernelClass_ne_zero : alternatingCokernelClass ≠ 0 := by
  intro hz
  let d := sequentialDifference integerTower
  have h := congrArg (fun x => (ModuleCat.cokernelIsoRangeQuotient d).hom.hom x) hz
  have hq : (LinearMap.range d.hom).mkQ alternatingProduct = 0 := by
    have hπ := congrArg (fun f => f.hom alternatingProduct)
      (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom d)
    simpa only [alternatingCokernelClass, sequentialLimOneπ, ModuleCat.comp_apply, map_zero]
      using hπ.symm.trans h
  have hm : alternatingProduct ∈ LinearMap.range d.hom :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  obtain ⟨x, hx⟩ := hm
  exact alternatingProduct_has_no_difference_preimage ⟨x, hx⟩

/-- A concrete nonzero cohomology class of the actual holim. -/
def alternatingHolimClass : holim.homology 1 :=
  (degreeZeroTowerHolimHomologyOneIso integerTower).inv.hom alternatingCokernelClass

theorem alternatingHolimClass_ne_zero : alternatingHolimClass ≠ 0 := by
  intro h
  have hi : Function.Injective (degreeZeroTowerHolimHomologyOneIso integerTower).inv.hom :=
    (ModuleCat.mono_iff_injective (degreeZeroTowerHolimHomologyOneIso integerTower).inv).mp inferInstance
  exact alternatingCokernelClass_ne_zero (hi (by simpa only [alternatingHolimClass, map_zero] using h))

/-- The class reads back to the actual alternating difference-cokernel quotient. -/
theorem alternatingHolimClass_to_cokernel :
    (degreeZeroTowerHolimHomologyOneIso integerTower).hom.hom alternatingHolimClass =
      alternatingCokernelClass := by
  have h := congrArg (fun f => f.hom alternatingCokernelClass)
    (degreeZeroTowerHolimHomologyOneIso integerTower).inv_hom_id
  simpa only [alternatingHolimClass, ModuleCat.comp_apply] using h

example : IsZero (holim.homology 0) := holim_homology_zero

example : alternatingHolimClass ≠ 0 := alternatingHolimClass_ne_zero

example : coordinate alternatingProduct 0 = 0 := by rw [coordinate_alternatingProduct]; rfl

example : coordinate alternatingProduct 1 = 1 := by rw [coordinate_alternatingProduct]; rfl

example : coordinate alternatingProduct 2 = 0 := by rw [coordinate_alternatingProduct]; rfl

example : coordinate alternatingProduct 3 = 1 := by rw [coordinate_alternatingProduct]; rfl

end SequentialHolimDoublingIntegers
