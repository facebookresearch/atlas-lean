/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicPeriodicClasses

/-!
# Actual coefficient lifts of cyclic connecting homomorphisms

Lift a periodic cocycle through the original coefficient surjection, apply
the actual periodic differential, and lift that vector through the original
injection. Exactness earns the lifts and the next cocycle equation. The native
snake formula then gives the connecting class. Odd input uses a norm lift;
positive even input uses a generator-difference lift.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X : ShortComplex (Rep k G)}

/-- The native connecting class is computed from actual coefficient lifts. -/
lemma periodicConnecting_coefficientClass (hX : X.ShortExact) (i : ℕ)
    (z : X.X₃) (hz : ((moduleCatCochainComplex X.X₃ g).d i (i + 1)).hom z = 0)
    (y : X.X₂) (hy : X.g.hom y = z) (a : X.X₁)
    (ha : X.f.hom a = ((moduleCatCochainComplex X.X₂ g).d i (i + 1)).hom y) :
    (groupCohomology.δ hX i (i + 1) rfl).hom (coefficientPeriodicClass g hg X.X₃ i z hz) =
      coefficientPeriodicClass g hg X.X₁ (i + 1) a
        (periodicCoefficient_lift_is_cycle g hX i (i + 1) y a ha (i + 2)) := by
  have hd : (periodicCoefficientConnecting g hX i (i + 1) rfl).hom
      (((moduleCatCochainComplex X.X₃ g).homologyπ i).hom
        ((moduleCatCochainComplex X.X₃ g).cyclesMk z (i + 1) (by simp) hz)) =
        ((moduleCatCochainComplex X.X₁ g).homologyπ (i + 1)).hom
          ((moduleCatCochainComplex X.X₁ g).cyclesMk a (i + 2) (by simp)
            (periodicCoefficient_lift_is_cycle g hX i (i + 1) y a ha (i + 2))) := by
    exact (periodicCoefficientsShortExact g hX).δ_apply i (i + 1) rfl z hz y hy a ha
      (i + 2) (by simp)
  have hn : periodicClassProjection g hg X.X₃ i ≫ groupCohomology.δ hX i (i + 1) rfl =
      (moduleCatCochainComplex X.X₃ g).homologyπ i ≫
        periodicCoefficientConnecting g hX i (i + 1) rfl ≫
          (periodicCohomologyIso g hg X.X₁ (i + 1)).inv := by
    dsimp only [periodicClassProjection]
    rw [Category.assoc, nativeConnecting_periodic_inv]
  have h := congrArg
    (fun f : (moduleCatCochainComplex X.X₃ g).cycles i ⟶ groupCohomology X.X₁ (i + 1) =>
      f.hom ((moduleCatCochainComplex X.X₃ g).cyclesMk z (i + 1) (by simp) hz)) hn
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hd,
    coefficientPeriodicClass, periodicClassProjection] using h

/-- A norm lift through the genuine coefficient injection is generator-fixed. -/
def normConnectingCycle (hX : X.ShortExact) (y : X.X₂) (a : X.X₁)
    (ha : X.f.hom a = (coefficientNorm X.X₂).hom y) : evenCoefficientCycles g X.X₁ :=
  ⟨a, by
    have h := periodicCoefficient_lift_is_cycle g hX 1 2 y a
      (by simpa only [periodicDifferential_odd g X.X₂ 1 (by decide)] using ha) 3
    simpa only [periodicDifferential_even g X.X₁ 2 (by decide)] using h⟩

/-- A generator-difference lift through the original injection has zero norm. -/
def differenceConnectingCycle (hX : X.ShortExact) (y : X.X₂) (a : X.X₁)
    (ha : X.f.hom a = (coefficientDifference g X.X₂).hom y) : oddCoefficientCycles X.X₁ :=
  ⟨a, by
    have h := periodicCoefficient_lift_is_cycle g hX 0 1 y a
      (by simpa only [periodicDifferential_even g X.X₂ 0 (by decide)] using ha) 2
    simpa only [periodicDifferential_odd g X.X₁ 1 (by decide)] using h⟩

/-- The original surjection and exactness earn a norm lift for every actual norm-kernel coefficient. -/
lemma normConnectingLift_exists (hX : X.ShortExact) (z : oddCoefficientCycles X.X₃) :
    ∃ y : X.X₂, ∃ a : X.X₁, X.g.hom y = z.val ∧
      X.f.hom a = (coefficientNorm X.X₂).hom y := by
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective X.g).mp hX.epi_g z.val
  obtain ⟨a, ha⟩ := periodicCoefficient_boundary_lift_exists g hX 1 2 z.val
    (by simpa only [periodicDifferential_odd g X.X₃ 1 (by decide)] using z.property) y hy
  exact ⟨y, a, hy, by simpa only [periodicDifferential_odd g X.X₂ 1 (by decide)] using ha⟩

/-- Exactness earns a difference lift for every actual generator-fixed coefficient. -/
lemma differenceConnectingLift_exists (hX : X.ShortExact) (z : evenCoefficientCycles g X.X₃) :
    ∃ y : X.X₂, ∃ a : X.X₁, X.g.hom y = z.val ∧
      X.f.hom a = (coefficientDifference g X.X₂).hom y := by
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective X.g).mp hX.epi_g z.val
  obtain ⟨a, ha⟩ := periodicCoefficient_boundary_lift_exists g hX 0 1 z.val
    (by simpa only [periodicDifferential_even g X.X₃ 0 (by decide)] using z.property) y hy
  exact ⟨y, a, hy, by simpa only [periodicDifferential_even g X.X₂ 0 (by decide)] using ha⟩

/-- Every odd-degree connecting class is the class of an actual norm lift. -/
lemma nativeConnecting_odd_class (hX : X.ShortExact) (i : ℕ) (hi : Odd i)
    (z : oddCoefficientCycles X.X₃) (y : X.X₂) (hy : X.g.hom y = z.val)
    (a : X.X₁) (ha : X.f.hom a = (coefficientNorm X.X₂).hom y) :
    (groupCohomology.δ hX i (i + 1) rfl).hom ((oddClassProjection g hg X.X₃ i hi).hom z) =
      (evenClassProjection g hg X.X₁ (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom
          (normConnectingCycle g hX y a ha) := by
  have h := periodicConnecting_coefficientClass g hg hX i z.val
    (by simpa only [periodicDifferential_odd g X.X₃ i hi] using z.property) y hy a
    (by simpa only [periodicDifferential_odd g X.X₂ i hi] using ha)
  rw [coefficientPeriodicClass_odd g hg X.X₃ i hi z] at h
  exact h.trans (coefficientPeriodicClass_even g hg X.X₁ (i + 1)
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (normConnectingCycle g hX y a ha))

/-- Every positive even-degree connecting class is an actual generator-difference lift. -/
lemma nativeConnecting_even_class (hX : X.ShortExact) (i : ℕ) [NeZero i] (hi : Even i)
    (z : evenCoefficientCycles g X.X₃) (y : X.X₂) (hy : X.g.hom y = z.val)
    (a : X.X₁) (ha : X.f.hom a = (coefficientDifference g X.X₂).hom y) :
    (groupCohomology.δ hX i (i + 1) rfl).hom ((evenClassProjection g hg X.X₃ i hi).hom z) =
      (oddClassProjection g hg X.X₁ (i + 1)
        (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom
          (differenceConnectingCycle g hX y a ha) := by
  have h := periodicConnecting_coefficientClass g hg hX i z.val
    (by simpa only [periodicDifferential_even g X.X₃ i hi] using z.property) y hy a
    (by simpa only [periodicDifferential_even g X.X₂ i hi] using ha)
  rw [coefficientPeriodicClass_even g hg X.X₃ i hi z] at h
  exact h.trans (coefficientPeriodicClass_odd g hg X.X₁ (i + 1)
    (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi)) (differenceConnectingCycle g hX y a ha))

/-- Different valid norm lifts have the same connecting class, by the native snake formula. -/
lemma normConnectingCycle_class_independent (hX : X.ShortExact) (i : ℕ) (hi : Odd i)
    (z : oddCoefficientCycles X.X₃) (y y' : X.X₂)
    (hy : X.g.hom y = z.val) (hy' : X.g.hom y' = z.val)
    (a a' : X.X₁) (ha : X.f.hom a = (coefficientNorm X.X₂).hom y)
    (ha' : X.f.hom a' = (coefficientNorm X.X₂).hom y') :
    (evenClassProjection g hg X.X₁ (i + 1)
      (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom (normConnectingCycle g hX y a ha) =
        (evenClassProjection g hg X.X₁ (i + 1)
          (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom
            (normConnectingCycle g hX y' a' ha') :=
  (nativeConnecting_odd_class g hg hX i hi z y hy a ha).symm.trans
    (nativeConnecting_odd_class g hg hX i hi z y' hy' a' ha')

/-- Different valid difference lifts have the same actual connecting class. -/
lemma differenceConnectingCycle_class_independent (hX : X.ShortExact)
    (i : ℕ) [NeZero i] (hi : Even i) (z : evenCoefficientCycles g X.X₃)
    (y y' : X.X₂) (hy : X.g.hom y = z.val) (hy' : X.g.hom y' = z.val)
    (a a' : X.X₁) (ha : X.f.hom a = (coefficientDifference g X.X₂).hom y)
    (ha' : X.f.hom a' = (coefficientDifference g X.X₂).hom y') :
    (oddClassProjection g hg X.X₁ (i + 1)
      (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom
        (differenceConnectingCycle g hX y a ha) =
      (oddClassProjection g hg X.X₁ (i + 1)
        (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom
          (differenceConnectingCycle g hX y' a' ha') :=
  (nativeConnecting_even_class g hg hX i hi z y hy a ha).symm.trans
    (nativeConnecting_even_class g hg hX i hi z y' hy' a' ha')

end Rep.FiniteCyclicGroup
