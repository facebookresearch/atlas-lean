/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleQuadraticChange

/-!
# Composition of quadratic coordinate changes

On order-two tuples the composite of `x ↦ A x + Q(x)` and `y ↦ B y + S(y)` is
`x ↦ (B A) x + B Q(x) + S(A x)`. As a polynomial, the difference between substituting
`A x + Q(x)` and `A x` into a homogeneous quadratic is in the cube of the variables ideal.
Evaluation on an order-two tuple kills that cube.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MvPolynomial Matrix
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj Pointwise

namespace CategoryTheory.higherInfinitesimalsTuple

private theorem aeval_sub_mem_ideal {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (J : Ideal A) {f g : I → A} (h : ∀ i, f i - g i ∈ J) (p : MvPolynomial I K) :
    aeval f p - aeval g p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add, add_sub_add_comm] using J.add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    rw [show aeval f p * f i - aeval g p * g i =
      aeval f p * (f i - g i) + (aeval f p - aeval g p) * g i by ring]
    exact J.add_mem (J.mul_mem_left _ (h i)) (J.mul_mem_right _ hp)

private theorem homogeneous_mem_vars_pow {K I : Type*} [CommRing K]
    {p : MvPolynomial I K} {d : ℕ} (hp : p.IsHomogeneous d) : p ∈ idealOfVars I K ^ d :=
  (mem_pow_idealOfVars_iff' _ _).2 fun _ h ↦ hp.coeff_eq_zero (ne_of_lt h)

private theorem quadratic_subst_sub_mem_cube {K I : Type*} [CommRing K]
    (L Q : I → MvPolynomial I K) (hL : ∀ i, (L i).IsHomogeneous 1)
    (hQ : ∀ i, (Q i).IsHomogeneous 2) {p : MvPolynomial I K} (hp : p.IsHomogeneous 2) :
    aeval (L + Q) p - aeval L p ∈ idealOfVars I K ^ 3 := by
  let J := idealOfVars I K
  have hlin (i) : L i ∈ J := by
    simpa only [pow_one] using homogeneous_mem_vars_pow (hL i)
  have hquad (i) : Q i ∈ J ^ 2 := homogeneous_mem_vars_pow (hQ i)
  have hdiff (q : MvPolynomial I K) : aeval (L + Q) q - aeval L q ∈ J ^ 2 :=
    aeval_sub_mem_ideal (J ^ 2)
      (fun i ↦ by simpa only [Pi.add_apply, add_sub_cancel_left] using hquad i) q
  have hmem {f : I → MvPolynomial I K} (hf : ∀ i, f i ∈ J) {q : MvPolynomial I K}
      (hq : q ∈ homogeneousSubmodule I K 1) : aeval f q ∈ J := by
    have hzero : constantCoeff q = 0 :=
      ((mem_homogeneousSubmodule 1 q).1 hq).coeff_eq_zero (by simp)
    simpa only [Pi.zero_apply, aeval_zero, hzero, map_zero, sub_zero] using
      aeval_sub_mem_ideal J (g := 0)
        (f := f) (fun i ↦ by simpa only [Pi.zero_apply, sub_zero] using hf i) q
  have hp' : p ∈ homogeneousSubmodule I K 1 * homogeneousSubmodule I K 1 := by
    rw [← pow_two, homogeneousSubmodule_one_pow, mem_homogeneousSubmodule]
    exact hp
  change aeval (L + Q) p - aeval L p ∈ J ^ 3
  refine Submodule.mul_induction_on hp' ?_ ?_
  · intro a ha b hb
    have ha' : aeval (L + Q) a ∈ J := hmem
      (fun i ↦ J.add_mem (hlin i) (Ideal.pow_le_self (by decide : 2 ≠ 0) (hquad i))) ha
    have hb' : aeval L b ∈ J := hmem hlin hb
    have hmul {r s : MvPolynomial I K} (hr : r ∈ J) (hs : s ∈ J ^ 2) : r * s ∈ J ^ 3 := by
      rw [pow_succ' J 2]
      exact Ideal.mul_mem_mul hr hs
    simp only [map_mul]
    rw [show aeval (L + Q) a * aeval (L + Q) b - aeval L a * aeval L b =
      aeval (L + Q) a * (aeval (L + Q) b - aeval L b) +
        aeval L b * (aeval (L + Q) a - aeval L a) by ring]
    exact (J ^ 3).add_mem (hmul ha' (hdiff b)) (hmul hb' (hdiff a))
  · intro a b ha hb
    simpa only [map_add, add_sub_add_comm] using (J ^ 3).add_mem ha hb

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The quadratic correction for `(B,S)` after `(A,Q)` is `B Q + S ∘ A`:
apply the outer matrix to the inner quadratics and substitute the inner linear rows
into the outer quadratics. -/
def quadraticCompositeCorrection (A B : Matrix (Fin n) (Fin n) K)
    (Q S : Fin n → MvPolynomial (Fin n) K) (j : Fin n) : MvPolynomial (Fin n) K :=
  (∑ i, C (B j i) * Q i) + aeval (linearForm A) (S j)

/-- The composite correction is homogeneous of degree two when both input families are. -/
theorem quadraticCompositeCorrection_homogeneous (A B : Matrix (Fin n) (Fin n) K)
    (Q S : Fin n → MvPolynomial (Fin n) K)
    (hQ : ∀ j, (Q j).IsHomogeneous 2) (hS : ∀ j, (S j).IsHomogeneous 2) (j : Fin n) :
    (quadraticCompositeCorrection A B Q S j).IsHomogeneous 2 :=
  (IsHomogeneous.sum _ _ _ (fun i _ ↦ (hQ i).C_mul (B j i))).add
    ((hS j).aeval _ (linearForm_homogeneous A))

/-- The composite correction evaluates as `B Q(z) + S(A z)` on a vector `z`. -/
theorem aeval_quadraticCompositeCorrection (A B : Matrix (Fin n) (Fin n) K)
    (Q S : Fin n → MvPolynomial (Fin n) K) (z : Fin n → K) (j : Fin n) :
    aeval z (quadraticCompositeCorrection A B Q S j) =
      (B *ᵥ (fun i ↦ aeval z (Q i))) j + aeval (A *ᵥ z) (S j) := by
  change aeval z ((∑ i, C (B j i) * Q i) + aeval (linearForm A) (S j)) = _
  rw [map_add, comp_aeval_apply, show (fun i ↦ aeval z (linearForm A i)) = A *ᵥ z from
    funext (eval_linearForm A z)]
  simp only [map_sum, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    mulVec_apply_eq_sum]

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] {n : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin 3 → Fin n ↦ R)]
  [HasEqualizer (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 2 n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin 3 → Fin n))]
  {T : C}

local notation "D" => higherInfinitesimalsTuple R 2 n
local notation "P" => MvPolynomial (Fin n) (T ⟶ R)
local notation "M" => Matrix (Fin n) (Fin n) (T ⟶ R)

/-- On the actual order-two tuples at a fixed stage, applying `(A,Q)` and then `(B,S)` gives
exactly the coordinate equivalence with linear part `B A` and quadratic part `B Q + S ∘ A`. -/
theorem quadraticChange_trans (A B : Mˣ) (Q S : Fin n → P)
    (hQ : ∀ j, (Q j).IsHomogeneous 2) (hS : ∀ j, (S j).IsHomogeneous 2) :
    (quadraticChange R A Q hQ).trans (quadraticChange R B S hS) =
      quadraticChange R (B * A) (quadraticCompositeCorrection A.val B.val Q S)
        (quadraticCompositeCorrection_homogeneous A.val B.val Q S hQ hS) := by
  apply Equiv.ext
  intro x
  let coords (y : T ⟶ D) : Fin n → (T ⟶ R) := fun i ↦ y ≫ coord R 2 n i
  let z := coords x
  let q := fun i ↦ aeval z (Q i)
  have hfirst : coords (quadraticChange R A Q hQ x) = A.val *ᵥ z + q :=
    funext fun i ↦ quadraticChange_apply_coord R A Q hQ x i
  have hshift (j : Fin n) : aeval (A.val *ᵥ z + q) (S j) = aeval (A.val *ᵥ z) (S j) := by
    have hz := pow_idealOfVars_le_ker_aeval R 2 x
      (quadratic_subst_sub_mem_cube (linearForm A.val) Q (linearForm_homogeneous A.val) hQ
        (hS j))
    change aeval z (aeval (linearForm A.val + Q) (S j) - aeval (linearForm A.val) (S j)) = 0 at hz
    change aeval (fun i ↦ (A.val *ᵥ z) i + aeval z (Q i)) (S j) = _
    simpa only [map_sub, sub_eq_zero, comp_aeval_apply, Pi.add_apply, map_add,
      eval_linearForm] using hz
  apply hom_ext R 2 n
  intro j
  rw [Equiv.trans_apply, quadraticChange_apply_coord R B S hS,
    quadraticChange_apply_coord R (B * A)]
  change (B.val *ᵥ coords (quadraticChange R A Q hQ x)) j +
      aeval (coords (quadraticChange R A Q hQ x)) (S j) =
    ((B.val * A.val) *ᵥ z) j + aeval z (quadraticCompositeCorrection A.val B.val Q S j)
  rw [hfirst, Matrix.mulVec_add, Matrix.mulVec_mulVec, hshift, aeval_quadraticCompositeCorrection]
  exact add_assoc _ _ _

end CategoryTheory.higherInfinitesimalsTuple
