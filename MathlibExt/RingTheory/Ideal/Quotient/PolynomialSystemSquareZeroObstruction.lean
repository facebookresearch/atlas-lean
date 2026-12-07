/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Ideal.Quotient.PolynomialSystemSquareZeroLift
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The canonical obstruction class for a square-zero polynomial lift

Changing representatives of a quotient solution leaves the Jacobian on ideal-valued
corrections unchanged. It changes the defect by a Jacobian correction, so its class
in the module cokernel is independent of representatives. A lift exists exactly when
this class vanishes.
-/

@[expose] public noncomputable section

namespace MvPolynomial

variable {R A σ τ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype σ] (I : Ideal A)

/-- The evaluated Jacobian on ideal-valued tuples depends only on the quotient tuple. -/
theorem squareZeroJacobian_eq_of_quotient_eq (hI : I ^ 2 = ⊥) (F : τ → MvPolynomial σ R)
    (a b : σ → A) (hab : ∀ i, Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I (a i)) :
    squareZeroJacobian I F b = squareZeroJacobian I F a := by
  have hcomp : (Ideal.Quotient.mkₐ R I).comp (aeval b) =
      (Ideal.Quotient.mkₐ R I).comp (aeval a) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    exact hab i
  apply LinearMap.ext
  intro d
  funext j
  apply Subtype.ext
  simp only [squareZeroJacobian_apply, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  let p := pderiv i (F j)
  have hp : aeval b p - aeval a p ∈ I :=
    Ideal.Quotient.eq.mp (AlgHom.congr_fun hcomp p)
  have hz := Ideal.mul_mem_mul hp (d i).property
  rw [← pow_two, hI, Ideal.mem_bot, sub_mul, sub_eq_zero] at hz
  exact hz

/-- The defect's image in the native range quotient, the cokernel of the evaluated Jacobian. -/
def squareZeroObstruction (F : τ → MvPolynomial σ R) (a : σ → A)
    (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0) :
    (τ → I) ⧸ (squareZeroJacobian I F a).range :=
  (squareZeroJacobian I F a).range.mkQ (squareZeroDefect I F a ha)

/-- Both defects have the same image in the common Jacobian cokernel. The right side
uses the literal defect at `b` and the quotient by the range at `a`; these are the same
range by `squareZeroJacobian_eq_of_quotient_eq`. -/
theorem squareZeroObstruction_eq_of_quotient_eq (hI : I ^ 2 = ⊥) (F : τ → MvPolynomial σ R)
    (a b : σ → A) (hab : ∀ i, Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I (a i))
    (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0)
    (hb : ∀ j, Ideal.Quotient.mk I (aeval b (F j)) = 0) :
    squareZeroObstruction I F a ha =
      (squareZeroJacobian I F a).range.mkQ (squareZeroDefect I F b hb) := by
  let d : σ → I := fun i ↦ ⟨b i - a i, Ideal.Quotient.eq.mp (hab i)⟩
  have hd : (fun i ↦ a i + (d i : A)) = b := by
    funext i
    change a i + (b i - a i) = b i
    abel
  have hDefect : squareZeroDefect I F b hb =
      squareZeroDefect I F a ha + squareZeroJacobian I F a d := by
    funext j
    apply Subtype.ext
    have h := aeval_add_eq_add_squareZeroJacobian I hI F a d j
    rw [hd] at h
    exact h
  unfold squareZeroObstruction
  rw [hDefect, map_add]
  have hz : (squareZeroJacobian I F a).range.mkQ (squareZeroJacobian I F a d) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨d, rfl⟩
  rw [hz, add_zero]

/-- The canonical obstruction vanishes exactly when the quotient tuple lifts to a
solution, with no finiteness assumption on the equation index type. -/
theorem squareZeroObstruction_eq_zero_iff (hI : I ^ 2 = ⊥) (F : τ → MvPolynomial σ R)
    (a : σ → A) (ha : ∀ j, Ideal.Quotient.mk I (aeval a (F j)) = 0) :
    squareZeroObstruction I F a ha = 0 ↔
      ∃ b : σ → A, (∀ i, Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I (a i)) ∧
        ∀ j, aeval b (F j) = 0 := by
  rw [squareZeroObstruction, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    exists_solution_lift_iff_neg_defect_mem_range I hI F a ha, Submodule.neg_mem_iff]

end MvPolynomial
