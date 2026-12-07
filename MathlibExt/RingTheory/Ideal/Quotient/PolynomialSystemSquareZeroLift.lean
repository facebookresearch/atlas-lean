/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.ToSquareZero

/-!
# The Jacobian obstruction to lifting polynomial solutions across a square-zero ideal

At a tuple of representatives, corrections in a square-zero ideal change the defect
by the evaluated Jacobian. A lift is a correction that maps to the negative defect.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {R A σ τ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype σ] (I : Ideal A)

/-- Adding an ideal-valued tuple changes the value by the first partial derivatives
when the square of the ideal is zero. -/
theorem aeval_add_ideal_eq_of_sq_zero (hI : I ^ 2 = ⊥) (a : σ → A) (d : σ → I)
    (p : MvPolynomial σ R) :
    aeval (fun i ↦ a i + (d i : A)) p =
      aeval a p + ∑ i, aeval a (pderiv i p) * (d i : A) := by
  classical
  let _ : Algebra (MvPolynomial σ R) A := (aeval a).toRingHom.toAlgebra
  let _ : IsScalarTower R (MvPolynomial σ R) A := IsScalarTower.of_algHom (aeval a)
  have halgebra (q : MvPolynomial σ R) : algebraMap (MvPolynomial σ R) A q = aeval a q := rfl
  let f : MvPolynomial σ R →ₐ[R] A := aeval (fun i ↦ a i + (d i : A))
  have hf : (Ideal.Quotient.mkₐ R I).comp f =
      IsScalarTower.toAlgHom R (MvPolynomial σ R) (A ⧸ I) := by
    apply MvPolynomial.algHom_ext
    intro i
    change Ideal.Quotient.mk I (aeval (fun j ↦ a j + (d j : A)) (X i)) =
      Ideal.Quotient.mk I (aeval a (X i))
    simp only [aeval_X, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (d i).property, add_zero]
  let D := derivationToSquareZeroOfLift I hI f hf
  let E (i : σ) : Derivation R (MvPolynomial σ R) I :=
    (LinearMap.toSpanSingleton (MvPolynomial σ R) I (d i)).compDer (pderiv i)
  let G := ∑ i, E i
  have hE (q : MvPolynomial σ R) : G q = ∑ i, pderiv i q • d i := by
    change ((∑ i, E i : Derivation R (MvPolynomial σ R) I) : MvPolynomial σ R →ₗ[R] I) q = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have hDG : D = G := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [hE]
    apply Subtype.ext
    simp only [D, derivationToSquareZeroOfLift_apply, f, halgebra, aeval_X, add_sub_cancel_left]
    have heq : ∑ j, pderiv j (X i : MvPolynomial σ R) • d j = d i := by
      simp [pderiv_X, Pi.single_apply, ite_smul]
    exact (congrArg Subtype.val heq).symm
  have hd := derivationToSquareZeroOfLift_apply I hI f hf p
  change (D p : A) = aeval (fun i ↦ a i + (d i : A)) p - aeval a p at hd
  rw [hDG, hE, Submodule.coe_sum] at hd
  have hsmul (i : σ) : ((pderiv i p • d i : I) : A) =
      aeval a (pderiv i p) * (d i : A) := rfl
  simp only [hsmul] at hd
  exact (sub_eq_iff_eq_add.mp hd.symm).trans (add_comm _ _)

/-- The evaluated Jacobian sends a tuple of ideal elements to the corresponding
linear correction of the polynomial system. -/
def squareZeroJacobian (F : τ → MvPolynomial σ R) (a : σ → A) : (σ → I) →ₗ[A] (τ → I) :=
  LinearMap.pi fun j ↦ ∑ i, aeval a (pderiv i (F j)) • LinearMap.proj i

/-- The `j`th Jacobian correction is the sum of the `j`th row applied to the tuple. -/
theorem squareZeroJacobian_apply (F : τ → MvPolynomial σ R) (a : σ → A) (d : σ → I) (j : τ) :
    squareZeroJacobian I F a d j = ∑ i, aeval a (pderiv i (F j)) • d i := by
  simp only [squareZeroJacobian, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply]

/-- Each polynomial at the corrected tuple is its original value plus the corresponding
entry of the evaluated Jacobian correction. -/
theorem aeval_add_eq_add_squareZeroJacobian (hI : I ^ 2 = ⊥)
    (F : τ → MvPolynomial σ R) (a : σ → A) (d : σ → I) (j : τ) :
    aeval (fun i ↦ a i + (d i : A)) (F j) =
      aeval a (F j) + (squareZeroJacobian I F a d j : A) := by
  rw [aeval_add_ideal_eq_of_sq_zero I hI, squareZeroJacobian_apply, Submodule.coe_sum]
  rfl

/-- At representatives of a solution in the quotient, the system's values form an
ideal-valued defect tuple. -/
def squareZeroDefect (F : τ → MvPolynomial σ R) (a : σ → A)
    (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0) : τ → I :=
  fun j ↦ ⟨aeval a (F j), Ideal.Quotient.eq_zero_iff_mem.mp (ha j)⟩

/-- A solution lifting the prescribed quotient tuple exists exactly when the negative
of the defect belongs to the range of the evaluated linear Jacobian on ideal tuples. -/
theorem exists_solution_lift_iff_neg_defect_mem_range (hI : I ^ 2 = ⊥)
    (F : τ → MvPolynomial σ R) (a : σ → A)
    (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0) :
    (∃ b : σ → A, (∀ i, Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I (a i)) ∧
      ∀ j, aeval b (F j) = 0) ↔
      -squareZeroDefect I F a ha ∈ (squareZeroJacobian I F a).range := by
  have correction (d : σ → I) (j : τ) := aeval_add_eq_add_squareZeroJacobian I hI F a d j
  constructor
  · rintro ⟨b, hb, hF⟩
    let d : σ → I := fun i ↦ ⟨b i - a i, Ideal.Quotient.eq.mp (hb i)⟩
    have hd : (fun i ↦ a i + (d i : A)) = b := by
      funext i
      change a i + (b i - a i) = b i
      abel
    refine ⟨d, funext fun j ↦ Subtype.ext ?_⟩
    have he := correction d j
    rw [hd, hF j] at he
    exact eq_neg_of_add_eq_zero_right he.symm
  · rintro ⟨d, hd⟩
    refine ⟨fun i ↦ a i + (d i : A), fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (d i).property, add_zero]
    · rw [correction, congrFun hd j]
      change aeval a (F j) + -(aeval a (F j)) = 0
      exact add_neg_cancel _

end MvPolynomial
