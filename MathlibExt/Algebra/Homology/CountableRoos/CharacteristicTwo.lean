/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.DegreeCoordinates
public import MathlibExt.Algebra.Homology.CountableRoos.ShiftCokernel
public import Mathlib.Algebra.Ring.Int.Units

/-!
# The actual product-total differential in characteristic two

The integer tensor-sign units act trivially on the given characteristic-two
modules. Both native total summand maps retain their original projections.
The horizontal and vertical component transports are proved from the actual
bicomplex entries. These give the original chosen total's countable Roos
differential under the earned degree-zero and degree-one coordinate charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos
open HomologicalComplex₂.CountableRoos

universe u v w

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k] [CharP k 2]

theorem neg_eq_self {A : Type w} [AddCommGroup A] [Module k A] (x : A) : -x = x :=
  (eq_neg_iff_add_eq_zero.mpr (LinearMap.CountableRoos.add_self_eq_zero (k := k) x)).symm

theorem unit_smul_eq_self {A : Type w} [AddCommGroup A] [Module k A]
    (e : ℤˣ) (x : A) : e • x = x := by
  rcases Int.units_eq_one_or e with he | he
  · rw [he, one_smul]
  · rw [he]
    change (-1 : ℤ) • x = x
    simpa only [neg_smul, one_smul] using neg_eq_self (k := k) x

section NativeTotal

variable (B : HomologicalComplex₂ (ModuleCat.{v} k)ᵒᵖ (.down ℤ) (.down ℤ))
  [B.HasTotal (.down ℤ)]

/-- The signs are removed only after their actual action is proved to be
trivial in the coefficient category. -/
@[reassoc]
theorem actualTotalProjection_charTwo (q r n : ℤ) (h : q + r = n + 1) :
    B.dualResolutionTotal.d n (n + 1) ≫ actualTotalProjection B q r (n + 1) h =
      actualTotalProjection B (q - 1) r n (by omega) ≫ ((B.d q (q - 1)).f r).unop +
      actualTotalProjection B q (r - 1) n (by omega) ≫ ((B.X q).d r (r - 1)).unop := by
  rw [actualTotalDifferentialProjection_signed]
  simp only [unit_smul_eq_self (k := k), unop_comp]
  rfl

end NativeTotal

variable {V : Type v} [AddCommGroup V] [Module k V]

private theorem horizontal_cell_transport (ρ : V →ₗ[k] V) (i j : ℤ)
    (h : i + j = 1) (hj : 1 ≤ j) :
    (cellDegreeIso ρ (0 : Fin 2) (i - 1) j (by omega) (by omega)).inv ≫
        (((K ρ).d i (i - 1)).f j).unop ≫
          (cellDegreeIso ρ (1 : Fin 2) i j h hj).hom = ModuleCat.ofHom ρ := by
  have hs : Cell 0 none i j := by simp only [Cell]; omega
  have ht : Cell 0 none (i - 1) j := by simp only [Cell]; omega
  apply Quiver.Hom.op_inj
  change (modelCellIso (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ) hs).inv ≫
    horizontal (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ) none i (i - 1) j ≫
      (modelCellIso (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ) ht).hom =
        (ModuleCat.ofHom ρ).op
  rw [horizontal, dif_pos ⟨hs, ht, by omega⟩]
  simp only [modelCellIso, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem vertical_cell_transport (ρ : V →ₗ[k] V) (i j : ℤ)
    (h : i + j = 1) (hj : 1 ≤ j) :
    (cellDegreeIso ρ (0 : Fin 2) i (j - 1) (by omega) (by omega)).inv ≫
        (((K ρ).X i).d j (j - 1)).unop ≫
          (cellDegreeIso ρ (1 : Fin 2) i j h hj).hom =
      𝟙 (coefficient (k := k) (V := V)) := by
  have hs : Cell 0 none i j := by simp only [Cell]; omega
  have ht : Cell 0 none i (j - 1) := by simp only [Cell]; omega
  apply Quiver.Hom.op_inj
  change (modelCellIso (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ) hs).inv ≫
    vertical (coefficient (k := k) (V := V)) 0 none i j (j - 1) ≫
      (modelCellIso (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ) ht).hom =
        𝟙 (Opposite.op (coefficient (k := k) (V := V)))
  rw [vertical, dif_pos ⟨hs, ht, by omega⟩]
  simp only [modelCellIso, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private theorem horizontal_cell_projection (ρ : V →ₗ[k] V) (i j : ℤ)
    (h : i + j = 1) (hj : 1 ≤ j) :
    (((K ρ).d i (i - 1)).f j).unop ≫ (cellDegreeIso ρ (1 : Fin 2) i j h hj).hom =
      (cellDegreeIso ρ (0 : Fin 2) (i - 1) j (by omega) (by omega)).hom ≫ ModuleCat.ofHom ρ := by
  apply (cancel_epi (cellDegreeIso ρ (0 : Fin 2) (i - 1) j (by omega) (by omega)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using horizontal_cell_transport ρ i j h hj

private theorem vertical_cell_projection (ρ : V →ₗ[k] V) (i j : ℤ)
    (h : i + j = 1) (hj : 1 ≤ j) :
    (((K ρ).X i).d j (j - 1)).unop ≫ (cellDegreeIso ρ (1 : Fin 2) i j h hj).hom =
      (cellDegreeIso ρ (0 : Fin 2) i (j - 1) (by omega) (by omega)).hom := by
  apply (cancel_epi (cellDegreeIso ρ (0 : Fin 2) i (j - 1) (by omega) (by omega)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id] using vertical_cell_transport ρ i j h hj

/-- The actual original target coordinate is the sum of its original
vertical source coordinate and original horizontal coefficient coordinate. -/
@[reassoc]
theorem coordinateDifferential (ρ : V →ₗ[k] V) (i j : ℤ)
    (h : i + j = 1) (hj : 1 ≤ j) :
    (total ρ).d 0 1 ≫ (actualTotalProjection (K ρ) i j 1 h ≫
      (cellDegreeIso ρ (1 : Fin 2) i j h hj).hom) =
      (actualTotalProjection (K ρ) i (j - 1) 0 (by omega) ≫
        (cellDegreeIso ρ (0 : Fin 2) i (j - 1) (by omega) (by omega)).hom) +
      (actualTotalProjection (K ρ) (i - 1) j 0 (by omega) ≫
        (cellDegreeIso ρ (0 : Fin 2) (i - 1) j (by omega) (by omega)).hom) ≫
          ModuleCat.ofHom ρ := by
  rw [← Category.assoc, actualTotalProjection_charTwo, add_comp]
  simp only [Category.assoc, horizontal_cell_projection, vertical_cell_projection]
  exact add_comm _ _

@[reassoc]
theorem degreeProjection_d (ρ : V →ₗ[k] V) (n : ℕ) :
    (total ρ).d 0 1 ≫ degreeProjection ρ (1 : Fin 2) n =
      degreeProjection ρ (0 : Fin 2) n +
        degreeProjection ρ (0 : Fin 2) (n + 1) ≫ ModuleCat.ofHom ρ := by
  have h := coordinateDifferential ρ (-(n : ℤ)) (1 + (n : ℤ)) (by omega) (by omega)
  change (total ρ).d 0 1 ≫ degreeProjection ρ (1 : Fin 2) n = _ at h
  rw [projection_eq_degreeProjection ρ (0 : Fin 2)
    (-(n : ℤ)) (1 + (n : ℤ) - 1) (by omega) (by omega) n rfl (by omega),
    projection_eq_degreeProjection ρ (0 : Fin 2)
      (-(n : ℤ) - 1) (1 + (n : ℤ)) (by omega) (by omega) (n + 1) (by omega) (by omega)] at h
  exact h

/-- This is the original chosen product total's actual differential,
transported through its earned coefficient-sequence charts. -/
theorem originalDifferential_eq_roos (ρ : V →ₗ[k] V) :
    (degreeZeroIso ρ).inv ≫ (total ρ).d 0 1 ≫ (degreeOneIso ρ).hom =
      ModuleCat.ofHom (difference ρ) := by
  apply (sequenceFanIsLimit (k := k) (V := V)).hom_ext
  intro j
  rcases j with ⟨n⟩
  simp only [degreeZeroIso, degreeOneIso, Category.assoc,
    degreeIso_hom_projection, degreeProjection_d, comp_add,
    degreeIso_inv_projection_assoc, degreeIso_inv_projection]
  ext a
  change a n + ρ (a (n + 1)) = a n - ρ (a (n + 1))
  rw [sub_eq_add_neg, neg_eq_self (k := k)]

end ModuleCat.CountableRoos.Realization
