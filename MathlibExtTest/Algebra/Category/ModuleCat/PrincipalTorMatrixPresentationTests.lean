/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationRingMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

/-!
# A noncommutative matrix client of principal Tor presentation maps

Let `R` be the ring of two-by-two matrices over `k[X]`. The coefficient
module is the native regular left matrix module over `k`, restricted
through entrywise evaluation at zero. The presentation square has
`a=X I`, `b=X² I`, `r=E₁₂` and `s=X E₁₂`. For `m=E₂₁`, the actual Tor map
has reader `r • m=E₁₁≠0`, whereas `s • m=0`.

A second square with degree-one scalar `E₂₁` tests composition: the
composite reader is `(E₂₁ E₁₂) • m=m`, while the reversed product kills
`m`. All matrix units, polynomial evaluations, scalar actions and module
lifts use native constructors. The coefficient evaluation is only used
to restrict the module; its image of `a` is zero and is not claimed regular.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ModuleCat.RegularElement

namespace MathlibExtTest.PrincipalTorMatrixPresentation

universe uK

variable (k : Type uK) [CommRing k] [Nontrivial k]

abbrev R := Matrix (Fin 2) (Fin 2) (Polynomial k)
abbrev S := Matrix (Fin 2) (Fin 2) k

/-- Entrywise polynomial evaluation, as the native matrix ring homomorphism. -/
def evaluation : R k →+* S k := (Polynomial.evalRingHom (0 : k)).mapMatrix

/-- Restriction of the native regular left matrix module through entrywise evaluation. -/
instance coefficientModule : Module (R k) (S k) := Module.compHom (S k) (evaluation k)

def N : ModuleCat.{uK} (R k) := ModuleCat.of (R k) (S k)

def a : R k := (Polynomial.X : Polynomial k) • (1 : R k)
def b : R k := (Polynomial.X ^ 2 : Polynomial k) • (1 : R k)
def c : R k := (Polynomial.X ^ 3 : Polynomial k) • (1 : R k)
def r : R k := Matrix.single 0 1 1
def s : R k := (Polynomial.X : Polynomial k) • r k
def t : R k := Matrix.single 1 0 1
def u : R k := (Polynomial.X : Polynomial k) • t k

def m : N k := Matrix.single 1 0 1
def e11 : N k := Matrix.single 0 0 1

/-- Multiplication by `X` is injective by the native coefficient-shift formula. -/
theorem X_leftRegular : IsLeftRegular (Polynomial.X : Polynomial k) := by
  intro p q h
  apply Polynomial.ext
  intro i
  have hi := congrArg (fun f : Polynomial k => f.coeff (i + 1)) h
  simpa only [Polynomial.coeff_X_mul] using hi

/-- A regular polynomial scalar remains left regular in the native matrix ring. -/
theorem scalar_leftRegular (p : Polynomial k) (hp : IsLeftRegular p) :
    IsLeftRegular (p • (1 : R k)) := by
  intro M P h
  apply Matrix.ext
  intro i j
  apply hp
  have hij := congrArg (fun Q : R k => Q i j) h
  simpa only [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul] using hij

theorem a_leftRegular : IsLeftRegular (a k) :=
  scalar_leftRegular k Polynomial.X (X_leftRegular k)

theorem b_leftRegular : IsLeftRegular (b k) :=
  scalar_leftRegular k (Polynomial.X ^ 2) (IsLeftRegular.pow 2 (X_leftRegular k))

theorem c_leftRegular : IsLeftRegular (c k) :=
  scalar_leftRegular k (Polynomial.X ^ 3) (IsLeftRegular.pow 3 (X_leftRegular k))

/-- The first scalar square is an equality in the actual noncommutative matrix ring. -/
theorem condition : s k * a k = b k * r k := by
  simp only [a, b, s, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, pow_two]

/-- The second square has degree-one scalar `E₂₁`. -/
theorem condition' : u k * b k = c k * t k := by
  simp only [b, c, u, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  rw [← pow_succ']

theorem evaluation_a : evaluation k (a k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((a k) i j) = 0
  simp [a, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_b : evaluation k (b k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((b k) i j) = 0
  simp [b, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_c : evaluation k (c k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((c k) i j) = 0
  simp [c, Matrix.smul_apply, smul_eq_mul]

theorem evaluation_r : evaluation k (r k) = Matrix.single 0 1 1 := by
  change (Matrix.single 0 1 (1 : Polynomial k)).map (Polynomial.evalRingHom 0) = _
  simp only [Matrix.map_single, map_one]

theorem evaluation_t : evaluation k (t k) = Matrix.single 1 0 1 := by
  change (Matrix.single 1 0 (1 : Polynomial k)).map (Polynomial.evalRingHom 0) = _
  simp only [Matrix.map_single, map_one]

theorem evaluation_s : evaluation k (s k) = 0 := by
  ext i j
  change Polynomial.eval 0 ((s k) i j) = 0
  simp [s, Matrix.smul_apply, smul_eq_mul]

theorem a_m_zero : a k • m k = 0 := by
  change evaluation k (a k) * (m k : S k) = 0
  rw [evaluation_a, zero_mul]

theorem b_e11_zero : b k • e11 k = 0 := by
  change evaluation k (b k) * (e11 k : S k) = 0
  rw [evaluation_b, zero_mul]

theorem c_m_zero : c k • m k = 0 := by
  change evaluation k (c k) * (m k : S k) = 0
  rw [evaluation_c, zero_mul]

/-- The degree-one parameter gives the nonzero matrix unit `E₁₁`. -/
theorem r_m : r k • m k = e11 k := by
  change evaluation k (r k) * Matrix.single 1 0 (1 : k) = Matrix.single 0 0 1
  rw [evaluation_r, Matrix.single_mul_single_same, one_mul]

/-- The degree-zero parameter acts by zero on the very same input coefficient. -/
theorem s_m_zero : s k • m k = 0 := by
  change evaluation k (s k) * (m k : S k) = 0
  rw [evaluation_s, zero_mul]

theorem e11_ne_zero : e11 k ≠ 0 := by
  intro h
  have he := congrArg (fun M : N k => M 0 0) h
  exact (one_ne_zero : (1 : k) ≠ 0)
    (by simpa only [e11, Matrix.single_apply_same, Matrix.zero_apply] using he)

theorem m_ne_zero : m k ≠ 0 := by
  intro h
  have he := congrArg (fun M : N k => M 1 0) h
  exact (one_ne_zero : (1 : k) ≠ 0)
    (by simpa only [m, Matrix.single_apply_same, Matrix.zero_apply] using he)

abbrev Tₐ : AddCommGrpCat.{uK} :=
  ((rightTensorGroup.{uK, uK} (R k) (N k)).leftDerived 1).obj (quotient.{uK, uK} (R k) (a k))
abbrev Tᵦ : AddCommGrpCat.{uK} :=
  ((rightTensorGroup.{uK, uK} (R k) (N k)).leftDerived 1).obj (quotient.{uK, uK} (R k) (b k))
abbrev T𝒸 : AddCommGrpCat.{uK} :=
  ((rightTensorGroup.{uK, uK} (R k) (N k)).leftDerived 1).obj (quotient.{uK, uK} (R k) (c k))

def torClass : Tₐ k :=
  principalRightTorOneClass.{uK, uK} (R k) (N k) (a k) (a_leftRegular k) (m k) (a_m_zero k)
def torImage : Tᵦ k :=
  principalRightTorOneClass.{uK, uK} (R k) (N k) (b k) (b_leftRegular k) (e11 k) (b_e11_zero k)
def torCompositeImage : T𝒸 k :=
  principalRightTorOneClass.{uK, uK} (R k) (N k) (c k) (c_leftRegular k) (m k) (c_m_zero k)

abbrev torMap : Tₐ k ⟶ Tᵦ k :=
  principalRightTorPresentationMap.{uK, uK} (R k) (N k)
    (a k) (b k) (r k) (s k) (condition k)
abbrev torMap' : Tᵦ k ⟶ T𝒸 k :=
  principalRightTorPresentationMap.{uK, uK} (R k) (N k)
    (b k) (c k) (t k) (u k) (condition' k)

/-- The actual native derived map carries the input Tor class to the class read as `E₁₁`. -/
theorem torMap_class : torMap k (torClass k) = torImage k := by
  simpa only [torMap, torClass, torImage, r_m] using
    principalRightTorPresentationMap_class.{uK, uK} (R k) (N k)
      (a k) (b k) (r k) (s k) (condition k) (a_leftRegular k) (b_leftRegular k)
      (m k) (a_m_zero k)

theorem torMap_read :
    (principalRightTorOneIso.{uK, uK} (R k) (N k) (b k) (b_leftRegular k)).hom.hom
      (torMap k (torClass k)) = ⟨e11 k, b_e11_zero k⟩ := by
  rw [torMap_class]
  exact principalRightTorOneClass_read.{uK, uK} (R k) (N k)
    (b k) (b_leftRegular k) (e11 k) (b_e11_zero k)

/-- The original connecting map, followed by its native augmentation and unit reader, is `E₁₁`. -/
theorem torMap_connecting_read :
    (LDdelta (rightTensorGroup.{uK, uK} (R k) (N k)) 0 (sequence.{uK, uK} (R k) (b k))
        (sequence_shortExact (R k) (b k) (b_leftRegular k)) ≫
      (rightTensorGroup.{uK, uK} (R k) (N k)).fromLeftDerivedZero.app
        (rightRegular.{uK, uK} (R k)) ≫
      (regularRightTensorUnitIso.{uK, uK} (R k) (N k)).hom).hom
        (torMap k (torClass k)) = e11 k := by
  have he := ConcreteCategory.congr_hom
    (principalRightTorOneIso_hom_inclusion.{uK, uK} (R k) (N k)
      (b k) (b_leftRegular k)) (torMap k (torClass k))
  simpa only [AddCommGrpCat.comp_apply, torMap_read, annihilatorInclusion] using he.symm

theorem torMap_class_ne_zero : torMap k (torClass k) ≠ 0 := by
  rw [torMap_class]
  exact principalRightTorOneClass_ne_zero.{uK, uK} (R k) (N k)
    (b k) (b_leftRegular k) (e11 k) (b_e11_zero k) (e11_ne_zero k)

theorem torClass_ne_zero : torClass k ≠ 0 :=
  principalRightTorOneClass_ne_zero.{uK, uK} (R k) (N k)
    (a k) (a_leftRegular k) (m k) (a_m_zero k) (m_ne_zero k)

theorem t_e11 : t k • e11 k = m k := by
  change evaluation k (t k) * Matrix.single 0 0 (1 : k) = Matrix.single 1 0 1
  rw [evaluation_t, Matrix.single_mul_single_same, one_mul]

theorem torMap'_class : torMap' k (torImage k) = torCompositeImage k := by
  simpa only [torMap', torImage, torCompositeImage, t_e11] using
    principalRightTorPresentationMap_class.{uK, uK} (R k) (N k)
      (b k) (c k) (t k) (u k) (condition' k) (b_leftRegular k) (c_leftRegular k)
      (e11 k) (b_e11_zero k)

/-- The composite actual derived map uses `E₂₁ E₁₂`, in the native categorical order. -/
theorem torMap_comp : torMap k ≫ torMap' k =
    principalRightTorPresentationMap.{uK, uK} (R k) (N k) (a k) (c k)
      (t k * r k) (u k * s k)
      (principalPresentation_comp_condition (R k) (a k) (b k) (c k)
        (r k) (s k) (t k) (u k) (condition k) (condition' k)) :=
  principalRightTorPresentationMap_comp.{uK, uK} (R k) (N k)
    (a k) (b k) (c k) (r k) (s k) (t k) (u k) (condition k) (condition' k)

theorem successive_maps_class_ne_zero : torMap' k (torMap k (torClass k)) ≠ 0 := by
  rw [torMap_class, torMap'_class]
  exact principalRightTorOneClass_ne_zero.{uK, uK} (R k) (N k)
    (c k) (c_leftRegular k) (m k) (c_m_zero k) (m_ne_zero k)

/-- Reversing the degree-one product gives a different, vanishing coefficient action. -/
theorem reverse_product_m_zero : (r k * t k) • m k = 0 := by
  change evaluation k (r k * t k) * Matrix.single 1 0 (1 : k) = 0
  rw [map_mul, evaluation_r, evaluation_t, Matrix.single_mul_single_same, one_mul]
  exact Matrix.single_mul_single_of_ne (1 : k) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)
    (by decide) (1 : k)

/-- The coefficient matrix ring has two explicitly noncommuting native matrix units. -/
theorem matrixUnits_noncommute : r k * t k ≠ t k * r k := by
  intro h
  have he := congrArg (fun Q : R k => Q 0 0) h
  simp only [r, t, Matrix.single_mul_single_same, one_mul, Matrix.single_apply_same,
    Matrix.single, Matrix.of_apply] at he
  norm_num at he

end MathlibExtTest.PrincipalTorMatrixPresentation
