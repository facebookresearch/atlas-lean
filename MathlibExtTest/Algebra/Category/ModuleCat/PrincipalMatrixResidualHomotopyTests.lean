/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationNullHomotopy
public import MathlibExtTest.Algebra.Category.ModuleCat.ScalarExtensionPolynomialMatrixChainTests

/-!
**A zero principal quotient map with non-null-homotopic matrix residual.**

Let $R=M_2((\mathbb Z/4)[X])$, $a=XI$, $b=2I$, $r=2E_{12}$ and $s=0$.
Then $sa=br=0$. The quotient map $R/aR\to R/bR$ is zero,
but its explicit two-term presentation chain map is not null-homotopic:
its degree-one parameter $r$ cannot be $ka$, because its constant coefficient is nonzero.

Entrywise evaluation at zero gives a left coefficient $N=M_2(\mathbb Z/4)$.
The source cycle $m=E_{21}$ is killed by $a$, while the degree-one map sends it
to $2E_{11}\ne0$, killed by $b$. The first derived quotient map is nevertheless zero.
The target two-term presentation is not asserted to be a projective resolution.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement.PrincipalMatrixResidualHomotopy

/-- **Characteristic-four polynomial matrix ring.**

The ring is $R=M_2((\mathbb Z/4)[X])$ with its ordinary noncommutative matrix product.

Source: derived here.
-/
abbrev R := ScalarExtensionPolynomialMatrixChain.S

/-- **Regular source scalar.**

In $R=M_2((\mathbb Z/4)[X])$, put $a=XI$.

Source: derived here.
-/
def a : R := ScalarExtensionPolynomialMatrixChain.b

/-- **Zero-divisor target scalar.**

In the polynomial matrix ring $R$, put $b=2I$.

Source: derived here.
-/
def b : R := 2

/-- **Nonzero residual presentation parameter.**

In $R$, put $r=2E_{12}$ as a constant polynomial matrix.

Source: derived here.
-/
def r : R := Matrix.single 0 1 2

/-- **Residual presentation square.**

For $a=XI$, $b=2I$, $r=2E_{12}$ and $s=0$ in characteristic four,
the equation $sa=br=0$ defines a principal presentation map.

Source: derived here.
-/
theorem condition : (0 : R) * a = b * r := by
  have hz : (2 : Polynomial (ZMod 4)) + 2 = 0 := by
    simpa only [Polynomial.C_add, map_ofNat, map_zero] using
      congrArg (Polynomial.C : ZMod 4 → Polynomial (ZMod 4))
        (show (2 : ZMod 4) + 2 = 0 by decide)
  simp only [zero_mul, b, two_mul]
  ext i j
  by_cases hi : (0 : Fin 2) = i <;> by_cases hj : (1 : Fin 2) = j <;>
    simp [r, Matrix.single, hi, hj, hz]

/-- **Original regularity of the source scalar.**

The polynomial matrix scalar $a=XI$ is left regular, by the existing
characteristic-four polynomial matrix coefficient-shift proof.

Source: derived here.
-/
theorem a_leftRegular : IsLeftRegular a := by
  have h := ScalarExtensionPolynomialMatrixChain.fa_leftRegular
  rw [ScalarExtensionPolynomialMatrixChain.f_a] at h
  exact h

/-- **Zero quotient map of the residual square.**

For $s=0$, the principal cokernel map $q_{r,0}:R/aR\to R/bR$ is zero.
This claim concerns the quotient map, independently of chain null-homotopy.

Source: derived here.
-/
theorem quotient_map_zero : principalQuotientMap.{0, 0} R a b r 0 condition = 0 := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{0, 0} R a))).1
  rw [principalQuotientMap_π, leftMultiplication_zero,
    CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

/-- **The residual parameter has a nonzero constant coefficient.**

The $(1,2)$ constant coefficient of $r=2E_{12}$ is $2\ne0$ in $\mathbb Z/4$.
Thus $r$ is not divisible on the right by $a=XI$.

Source: derived here.
-/
theorem residual_not_source_boundary : ¬ ∃ k : R, r = k * a := by
  rintro ⟨k, hk⟩
  have he := congrArg (fun A : R => (A 0 1).coeff 0) hk
  have hz : ((k * a) 0 1).coeff 0 = 0 := by
    simp only [a, ScalarExtensionPolynomialMatrixChain.b, mul_smul_comm, mul_one,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_mul_zero]
  rw [hz] at he
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **Non-null-homotopic explicit chain map over the zero quotient map.**

For $a=XI$, $b=2I$, $r=2E_{12}$ and $s=0$, the explicit two-term
principal chain map is not null-homotopic, although $q_{r,0}=0$.
The full null-homotopy criterion would require $r=ka$, contradicted by its constant coefficient.

Source: derived here.
-/
theorem residual_not_nullHomotopic :
    ¬ Nonempty (Homotopy
      (CategoryTheory.ProjectiveResolution.presentationComplexMap
        (principalPresentationMorphism.{0, 0} R a b r 0 condition)) 0) := by
  intro h
  obtain ⟨k, hk, _⟩ := (principalPresentation_nullHomotopy_iff R a b r 0 condition).1 h
  exact residual_not_source_boundary ⟨k, hk⟩

/-- **Constant left coefficient under entrywise evaluation.**

Let $K=M_2(\mathbb Z/4)$, with left $R$-action through entrywise evaluation
$e:R\to K$ at zero. This uses the regular left $K$-module and scalar restriction.

Source: derived here.
-/
abbrev K := ScalarExtensionPolynomialMatrixChain.K

/-- **Left polynomial matrix coefficient.**

The coefficient $N=K$ is a left $R$-module via entrywise evaluation at zero.

Source: derived here.
-/
instance coefficientModule : Module R K :=
  Module.compHom K ScalarExtensionPolynomialMatrixChain.e

/-- **Original left coefficient object.**

Let $N$ be $M_2(\mathbb Z/4)$ as a left $R=M_2((\mathbb Z/4)[X])$-module by evaluation at zero.

Source: derived here.
-/
def N : ModuleCat.{0} R := ModuleCat.of R K

/-- **Source coefficient cycle.**

In the left coefficient $N$, let $m=E_{21}$.

Source: derived here.
-/
def m : N := Matrix.single 1 0 1

/-- **Nonzero target coefficient cycle.**

In $N$, let $y=2E_{11}$.

Source: derived here.
-/
def y : N := Matrix.single 0 0 2

/-- **Evaluation kills the source cycle differential.**

For $a=XI$ and the coefficient $N$ by evaluation at zero, $am=0$.

Source: derived here.
-/
theorem a_m_zero : a • m = 0 := by
  change ScalarExtensionPolynomialMatrixChain.e a * (Matrix.single 1 0 1 : K) = 0
  have he := ScalarExtensionPolynomialMatrixChain.evaluation_fa_zero
  rw [ScalarExtensionPolynomialMatrixChain.f_a] at he
  rw [he, zero_mul]

/-- **The residual degree-one action is nonzero.**

For $r=2E_{12}$ and $m=E_{21}$, the left coefficient action is $rm=2E_{11}=y$.
It is the action of the explicit chain map's degree-one parameter.

Source: derived here.
-/
theorem r_m : r • m = y := by
  change ScalarExtensionPolynomialMatrixChain.e r * (Matrix.single 1 0 1 : K) =
    Matrix.single 0 0 2
  have he : ScalarExtensionPolynomialMatrixChain.e r = (Matrix.single 0 1 2 : K) := by
    ext i j
    simp [ScalarExtensionPolynomialMatrixChain.e, r, Matrix.single]
  rw [he]
  decide

/-- **The image is a target coefficient cycle.**

For $b=2I$ and $y=2E_{11}$ in characteristic four, $by=0$.

Source: derived here.
-/
theorem b_y_zero : b • y = 0 := by
  change ScalarExtensionPolynomialMatrixChain.e b * (Matrix.single 0 0 2 : K) = 0
  rw [show ScalarExtensionPolynomialMatrixChain.e b = (2 : K) by simp only [b, map_ofNat]]
  decide

/-- **Nonzero target cycle image.**

The coefficient $y=2E_{11}$ is nonzero in $M_2(\mathbb Z/4)$, detected by its $(1,1)$ entry.

Source: derived here.
-/
theorem y_ne_zero : y ≠ 0 := by
  intro h
  have he := congrArg (fun z : N => z 0 0) h
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **The original derived quotient map is zero.**

For the coefficient $N$ and the zero map $q_{r,0}:R/aR\to R/bR$,
its map on the existing first left-derived tensor functor is zero.
This is compatible with the nonzero residual chain-cycle action, because the
target two-term presentation is not asserted to be a projective resolution.

Source: derived here.
-/
theorem derived_quotient_map_zero :
    ((rightTensorGroup.{0, 0} R N).leftDerived 1).map
      (principalQuotientMap.{0, 0} R a b r 0 condition) = 0 := by
  rw [quotient_map_zero, Functor.map_zero]

end ModuleCat.RegularElement.PrincipalMatrixResidualHomotopy
