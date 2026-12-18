/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteMatrixIntegerPerturbation
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalModTwoCoefficientControl
public import Mathlib.LinearAlgebra.TensorProduct.Map
public meta import Mathlib.Tactic.NormNum

/-!
# Actual mod-two loss of a finite original integer homotopy

The nonzero integer matrix twice the row-one, column-zero insertion is
killed by the actual coefficient reduction. Both original product
perturbation squares remain faithful. A nonzero actual tensor word is
also killed by this finite matrix, using the native tensor map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteMatrixModTwoCoefficient

open CofinalIntegerCokernel (Z twice tower pulseClass)
open CofinalModTwoCoefficientControl (M zeroTower reduction reduceTower)
open FiniteMatrixIntegerPerturbation (coords vector)

/-- **The original integer homotopy whose coefficient is lost under reduction.**
Here $A$ is the published doubling tower over $\mathbb Z$.
Put $H_2=E_{1,0}(2\cdot1_{\mathbb Z}):P(A)\to P(A)$.

Source: derived here.
-/
def homotopyTwo : sequentialProduct tower ⟶ sequentialProduct tower :=
  elementaryRoosMatrix 1 0 twice

/-- **The actual finite homotopy is twice an original elementary product map.**
Here $A,H_2$ have the preceding data. Then $H_2=2E_{1,0}(1_{\mathbb Z})$.

Source: derived here.
-/
theorem homotopyTwo_scalar :
    homotopyTwo = (2 : ℕ) • elementaryRoosMatrix 1 0 (𝟙 Z) := by
  exact elementaryRoosMatrix_nsmul 1 0 (𝟙 Z) 2

/-- **The original integer finite homotopy is nonzero.**
Here $A,H_2$ have the preceding data. On the vector supported at zero with value one,
its actual row-one coordinate is $2$, so $H_2\ne0$.

Source: derived here.
-/
theorem homotopyTwo_nonzero : homotopyTwo ≠ 0 := by
  intro h
  have e := FiniteMatrixIntegerPerturbation.elementary_coords 1 0 2 1
    (vector (fun n => if n = 0 then 1 else 0))
  change coords (homotopyTwo.hom (vector (fun n => if n = 0 then 1 else 0))) 1 = _ at e
  rw [h] at e
  norm_num [coords, ModuleCat.hom_zero] at e

private theorem reduction_after_twice : twice ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((twice.hom z : ℤ) : ZMod 2) = 0
  have hz : twice.hom z = 2 * z := by
    simp [CofinalIntegerCokernel.twice, two_nsmul, two_mul]
  rw [hz, Int.cast_mul]
  norm_num

private theorem reduction_app (n : ℕ) : reduceTower.app (op n) = reduction := rfl

/-- **The actual original coefficient reduction kills the finite homotopy matrix.**
Here $A,H_2$ have the preceding data, $B$ is the actual zero-bonding mod-two tower,
and $\rho:A\to B$ is the published reduction transformation.
Then $H_2;P(\rho)=0:P(A)\to P(B)$.

Source: derived here.
-/
theorem actual_homotopy_reduction_zero : homotopyTwo ≫ sequentialProductMap reduceTower = 0 := by
  have h := elementaryRoosMatrix_coefficients (𝟙 tower) reduceTower 1 0 twice
  simpa only [homotopyTwo, sequentialProductMap_id, Category.id_comp, NatTrans.id_app,
    reduction_app, reduction_after_twice, elementaryRoosMatrix_zero] using h

/-- **Actual reduction retains the original perturbed degree-zero square.**
Here $A,B,\rho,H_2$ have the preceding data. The nonzero original homotopy gives
$R(1_A,H_2);P(\rho)=P(\rho)$; the target homotopy is the actual zero matrix.

Source: derived here.
-/
theorem actual_product_coefficient_square :
    originalCoefficientProduct (𝟙 tower) homotopyTwo ≫ sequentialProductMap reduceTower =
      sequentialProductMap reduceTower := by
  have h := originalCoefficientProduct_coefficients (𝟙 tower) (𝟙 tower) reduceTower homotopyTwo
  simpa only [sequentialProductMap_id, Category.id_comp, originalHomotopyCoefficients,
    actual_homotopy_reduction_zero, originalCoefficientProduct_zero] using h

/-- **Actual reduction retains the original perturbed degree-one square.**
Here $A,B,\rho,H_2$ have the preceding data. Then
$Q(1_A,H_2);P(\rho)=P(\rho)$ on the original defect products.

Source: derived here.
-/
theorem actual_defect_coefficient_square :
    originalCoefficientDefect (𝟙 tower) homotopyTwo ≫ sequentialProductMap reduceTower =
      sequentialProductMap reduceTower := by
  have h := originalCoefficientDefect_coefficients (𝟙 tower) (𝟙 tower) reduceTower homotopyTwo
  simpa only [sequentialProductMap_id, Category.id_comp, originalHomotopyCoefficients,
    actual_homotopy_reduction_zero, originalCoefficientDefect_zero] using h

/-- **The actual coefficient product map is nonzero despite killing the homotopy.**
Here $A,B,\rho,H_2$ have the preceding data. The vector supported at zero with value one
has reduction coordinate $\overline1\ne0$, so $P(\rho)\ne0$.

Source: derived here.
-/
theorem actual_product_reduction_nonzero : sequentialProductMap reduceTower ≠ 0 := by
  intro h
  have e := congrArg
    (fun f : sequentialProduct tower ⟶ M => f.hom (vector (fun n => if n = 0 then 1 else 0)))
    (sequentialProductMap_π reduceTower 0)
  change (Pi.π (fun n : ℕ => zeroTower.obj (op n)) 0).hom
      ((sequentialProductMap reduceTower).hom (vector (fun n => if n = 0 then 1 else 0))) =
    reduction.hom ((Pi.π (fun n : ℕ => tower.obj (op n)) 0).hom
      (vector (fun n => if n = 0 then 1 else 0))) at e
  rw [h] at e
  rw [← FiniteMatrixIntegerPerturbation.coords_projection,
    FiniteMatrixIntegerPerturbation.coords_vector] at e
  norm_num [ModuleCat.hom_zero, CofinalModTwoCoefficientControl.reduction] at e

/-- **The actual original cokernel perturbation and coefficient reduction commute.**
Here $A,B,\rho,H_2$ have the preceding data. Then
$L^1(1_A,H_2);L^1(\rho)=L^1(\rho)$ on the actual native cokernels.

Source: derived here.
-/
theorem actual_cokernel_coefficient_square :
    originalCoefficientCokernelMap (𝟙 tower) homotopyTwo ≫ sequentialLimOneMap reduceTower =
      sequentialLimOneMap reduceTower := by
  simp only [originalCoefficientCokernelMap_id, Category.id_comp]

/-- **The nonzero original class is preserved before actual reduction kills it.**
Here $A,B,\rho,H_2$ have the preceding data and $\xi\ne0$ is the published alternating
class. The actual perturbation retains $\xi$, and the native coefficient map sends it to zero.

Source: derived here.
-/
theorem actual_class_preservation_then_loss :
    (originalCoefficientCokernelMap (𝟙 tower) homotopyTwo).hom pulseClass = pulseClass ∧
      pulseClass ≠ 0 ∧ (sequentialLimOneMap reduceTower).hom pulseClass = 0 := by
  constructor
  · simpa only [originalCoefficientCokernelMap_id, ModuleCat.hom_id, LinearMap.id_apply] using
      (rfl : pulseClass = pulseClass)
  · exact ⟨CofinalIntegerCokernel.pulseClass_nonzero,
      CofinalModTwoCoefficientControl.reduction_kills_integer_class⟩

/-- **Native tensor map of the actual finite original homotopy.**
Here $A,H_2$ have the preceding data and $M=\mathbb Z/2\mathbb Z$ as an integer module.
Put $T(H_2)=1_M\otimes H_2:M\otimes_{\mathbb Z}P(A)\to M\otimes_{\mathbb Z}P(A)$.

Source: derived here.
-/
def tensorHomotopy : (ZMod 2) ⊗[ℤ] sequentialProduct tower →ₗ[ℤ]
    (ZMod 2) ⊗[ℤ] sequentialProduct tower :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) homotopyTwo.hom

/-- **Actual nonzero tensor word in the original product.**
Here $A,M$ have the preceding data. Let $e_0\in P(A)$ be the native vector supported at
zero with value one. Put $w=\overline1\otimes e_0$.

Source: derived here.
-/
def productTensorWord : (ZMod 2) ⊗[ℤ] sequentialProduct tower :=
  (1 : ZMod 2) ⊗ₜ[ℤ] vector (fun n => if n = 0 then 1 else 0)

/-- **The actual product tensor word has a nonzero original coordinate image.**
Here $A,M,w$ have the preceding data. The native tensor of $\pi_0^A$ sends $w$ to
the published nonzero word $\overline1\otimes1\in M\otimes_{\mathbb Z}\mathbb Z$.

Source: derived here.
-/
theorem productTensorWord_coordinate :
    TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)
        (Pi.π (fun n : ℕ => tower.obj (op n)) 0).hom productTensorWord =
      CofinalModTwoCoefficientControl.tensorWord := by
  simp only [productTensorWord, TensorProduct.map_tmul, LinearMap.id_apply,
    ← FiniteMatrixIntegerPerturbation.coords_projection,
    FiniteMatrixIntegerPerturbation.coords_vector, if_pos rfl,
    CofinalModTwoCoefficientControl.tensorWord]

/-- **The actual original product tensor word is nonzero.**
Here $A,M,w$ have the preceding data. Its native coordinate image is the published
nonzero tensor word, hence $w\ne0$.

Source: derived here.
-/
theorem productTensorWord_nonzero : productTensorWord ≠ 0 := by
  intro h
  have e := productTensorWord_coordinate
  rw [h, map_zero] at e
  exact CofinalModTwoCoefficientControl.tensorWord_nonzero e.symm

/-- **The actual finite tensor homotopy kills the nonzero product word.**
Here $A,H_2,M,w$ have the preceding data. Although $H_2\ne0$ and $w\ne0$,
the native tensor map satisfies $T(H_2)(w)=0$, since $\overline1+\overline1=0$.

Source: derived here.
-/
theorem tensorHomotopy_kills_word : tensorHomotopy productTensorWord = 0 := by
  simp only [tensorHomotopy, productTensorWord, TensorProduct.map_tmul, LinearMap.id_apply,
    homotopyTwo_scalar, ModuleCat.hom_nsmul, LinearMap.nsmul_apply, two_nsmul,
    TensorProduct.tmul_add, ← TensorProduct.add_tmul]
  norm_num

/-- **The actual finite tensor homotopy is not injective.**
Here $A,H_2,M,w$ have the preceding data. The genuine word $w\ne0$ and the actual
equation $T(H_2)(w)=0$ prove that $T(H_2)$ is not injective.

Source: derived here.
-/
theorem tensorHomotopy_not_injective : ¬ Function.Injective tensorHomotopy := by
  intro h
  apply productTensorWord_nonzero
  exact h (by rw [tensorHomotopy_kills_word, map_zero])

/-- **The genuine nonflat coefficient boundary accompanies the actual finite matrix loss.**
Here $A,H_2,M$ have the preceding data. The original integer bond $2$ is injective,
its native tensor with $M$ is not injective, and the nonzero finite matrix is killed
by the nonzero actual product coefficient map $P(\rho)$.

Source: derived here.
-/
theorem actual_nonflat_finite_matrix_control :
    Function.Injective twice.hom ∧
      ¬ Function.Injective CofinalModTwoCoefficientControl.tensorTwice ∧
      homotopyTwo ≠ 0 ∧ sequentialProductMap reduceTower ≠ 0 ∧
      homotopyTwo ≫ sequentialProductMap reduceTower = 0 :=
  ⟨CofinalModTwoCoefficientControl.integer_twice_injective,
    CofinalModTwoCoefficientControl.tensorTwice_not_injective,
    homotopyTwo_nonzero, actual_product_reduction_nonzero, actual_homotopy_reduction_zero⟩

end FiniteMatrixModTwoCoefficient
