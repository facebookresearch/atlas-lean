/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationHomotopyComposition
public import MathlibExtTest.Algebra.Category.ModuleCat.ExplicitPrincipalMatrixVarianceTests

/-!
**Noncommuting matrix readout of the composed homotopy gauge.**

In $R=M_2(\mathbb Z[X])$, put $a=XI$, $k=E_{12}$ and $l=E_{21}$.
The two boundary presentation maps $(ka,ak)$ and $(la,al)$ have explicit
null-homotopies. The composed homotopy has component $\lambda_{lak}$.

On the integral regular-module input $v=2E_{21}$, this component has
value $Xv\ne0$. Reversing the two gauge parameters gives component
$\lambda_{kal}$ and value zero on that input. The tests evaluate the
constructed homotopies rather than an assumed scalar formula.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement.PrincipalMatrixGaugeComposition

open ScalarExtensionPolynomialMatrixChain ExplicitPrincipalMatrixVariance

/-- **Nonzero polynomial matrix output of the ordered gauge.**

In the original regular right module of $R=M_2(\mathbb Z[X])$, put
$w=2XE_{21}$. It is the expected readout of $\lambda_{lak}(2E_{21})$ for
$a=XI$, $k=E_{12}$ and $l=E_{21}$.

Source: derived here.
-/
def scaledInput : rightRegular.{0, 0} R :=
  ULift.up (op (Matrix.single 1 0 (Polynomial.X * 2)))

private theorem ordered_parameter : t * a * r = Polynomial.X • (Matrix.single 1 1 1 : R) := by
  simp only [a, mul_smul_comm, smul_mul_assoc, mul_one, t, r,
    Matrix.single_mul_single_same, one_mul]

private theorem reversed_parameter : r * a * t = Polynomial.X • (Matrix.single 0 0 1 : R) := by
  simp only [a, mul_smul_comm, smul_mul_assoc, mul_one, r, t,
    Matrix.single_mul_single_same, one_mul]

/-- **Ordered composed homotopy has a nonzero matrix readout.**

For $a=XI$, $k=E_{12}$, $l=E_{21}$ in $M_2(\mathbb Z[X])$, evaluate
the degree-zero-to-one component of the composed explicit null-homotopies
at $v=2E_{21}$. Its value is $w=2XE_{21}$ in the original integral regular module.

Source: derived here.
-/
theorem ordered_composed_homotopy_read :
    (((principalPresentationNullHomotopy.{0, 0} R a a r).comp
      (principalPresentationNullHomotopy R a a t)).hom 0 1).hom chainInput = scaledInput := by
  rw [principalPresentationNullHomotopy_comp_hom_zero_one]
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (t * a * r) * (Matrix.single 1 0 2 : R) = Matrix.single 1 0 (Polynomial.X * 2)
  rw [ordered_parameter, smul_mul_assoc, Matrix.single_mul_single_same, one_mul]
  ext i j
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;>
    simp [Matrix.single_apply, hi, hj, smul_eq_mul]

/-- **Reversed composed homotopy kills the input matrix.**

For the reversed order $k=E_{21}$, $l=E_{12}$ and $a=XI$ in
$M_2(\mathbb Z[X])$, the component of the composed null-homotopies
evaluated at $v=2E_{21}$ is zero. Its gauge is $XE_{11}$, rather than $XE_{22}$.

Source: derived here.
-/
theorem reversed_composed_homotopy_read :
    (((principalPresentationNullHomotopy.{0, 0} R a a t).comp
      (principalPresentationNullHomotopy R a a r)).hom 0 1).hom chainInput = 0 := by
  rw [principalPresentationNullHomotopy_comp_hom_zero_one]
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (r * a * t) * (Matrix.single 1 0 2 : R) = 0
  rw [reversed_parameter, smul_mul_assoc,
    Matrix.single_mul_single_of_ne (1 : Polynomial ℤ) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)
      (by decide) (2 : Polynomial ℤ), smul_zero]

/-- **The ordered polynomial matrix output is nonzero.**

For $w=2XE_{21}$ in the integral regular right module of $M_2(\mathbb Z[X])$,
the coefficient of $X$ in entry $(2,1)$ is the nonzero integer $2$.

Source: derived here.
-/
theorem scaledInput_ne_zero : scaledInput ≠ 0 := by
  intro h
  have hc := congrArg (fun z : rightRegular.{0, 0} R => (z.down.unop 1 0).coeff 1) h
  have h2 : (2 : ℤ) = 0 := by
    simpa [scaledInput, Matrix.single_apply, Polynomial.coeff_X_mul] using hc
  norm_num at h2

/-- **Ordered and reversed gauge readouts differ.**

For the two composed explicit null-homotopies over $M_2(\mathbb Z[X])$,
their components applied to $v=2E_{21}$ differ: the ordered value is $2XE_{21}$,
while the reversed value is zero. This detects the order of the factor $lak$.

Source: derived here.
-/
theorem composed_homotopy_readouts_ne :
    (((principalPresentationNullHomotopy.{0, 0} R a a r).comp
      (principalPresentationNullHomotopy R a a t)).hom 0 1).hom chainInput ≠
    (((principalPresentationNullHomotopy.{0, 0} R a a t).comp
      (principalPresentationNullHomotopy R a a r)).hom 0 1).hom chainInput := by
  rw [ordered_composed_homotopy_read, reversed_composed_homotopy_read]
  exact scaledInput_ne_zero

end ModuleCat.RegularElement.PrincipalMatrixGaugeComposition
