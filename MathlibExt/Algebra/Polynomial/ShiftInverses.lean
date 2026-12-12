/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Linear left inverses and the commutant of the polynomial shift

Multiplication by the indeterminate omits every nonzero constant. A left inverse is free to choose
the image of one, while a commuting operator must act by polynomial multiplication everywhere.
-/

public section

open Polynomial Function

namespace PolynomialShiftInverses

variable {R : Type*} [CommSemiring R]

private theorem map_C (T : R[X] →ₗ[R] R[X]) (c : R) : T (C c) = c • T 1 := by
  rw [← T.map_smul, smul_eq_C_mul, mul_one]

/-- **Linear backward shift with prescribed value on one.**
Over a commutative semiring, let $p=\sum_{k\ge0}c_kX^k$ and fix a polynomial $b$. The linear
map $B_b$ sends $p$ to $\sum_{k\ge0}c_{k+1}X^k+c_0 b$: it drops the constant coefficient,
shifts the other coefficients down, and adds $c_0 b$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.9, p. 19, poses injectivity and failure of surjectivity for multiplication by $X$ over
$\mathbb R$. The family of backward shifts is derived here. -/
@[expose]
noncomputable def backward (b : R[X]) : R[X] →ₗ[R] R[X] :=
  { divX_hom with
    toFun := divX
    map_smul' := fun c p => by simp only [RingHom.id_apply, smul_eq_C_mul, divX_C_mul] } +
    (lcoeff R 0).smulRight b

private theorem apply_backward (b p : R[X]) : backward b p = p.divX + p.coeff 0 • b := rfl

private theorem backward_X (b p : R[X]) : backward b (X * p) = p := by
  rw [apply_backward, coeff_X_mul_zero, zero_smul, add_zero]
  ext i; exact coeff_divX.trans (coeff_X_mul p i)

/-- **All linear left inverses of multiplication by the indeterminate.**
Over a commutative semiring, a linear endomorphism $T$ of the polynomial module satisfies
$T(Xp)=p$ for all $p$ if and only if there is a unique polynomial $b$ with $T=B_b$, where
$B_b$ shifts coefficients down and adds the constant coefficient times $b$. This parameter is
$T(1)$.

Source: injectivity and failure of surjectivity over the reals are posed as an exercise in
Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise 8.1.9,
p. 19. The classification of linear left inverses over commutative semirings is derived here. -/
theorem leftInverse_iff (T : R[X] →ₗ[R] R[X]) :
    LeftInverse T (LinearMap.mulLeft R (X : R[X])) ↔ ∃! b, T = backward b := by
  constructor
  · intro h
    refine ⟨T 1, LinearMap.ext (fun p => ?_), ?_⟩
    · calc T p = T (X * p.divX + C (p.coeff 0)) := congrArg T (X_mul_divX_add p).symm
           _ = backward (T 1) p := by rw [map_add, map_C, apply_backward, show T (X * p.divX) = _
             from h p.divX]
    · intro b hb; rw [hb]; simp [apply_backward]
  · rintro ⟨b, rfl, -⟩; exact backward_X b

/-- **Kernel of a polynomial backward shift.**
Over a commutative ring, the kernel of $B_b$ is precisely the submodule generated over the
coefficient ring by $1-Xb$. In particular this describes the kernel for every polynomial
choice of the image of one under a linear left inverse of multiplication by $X$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.9, p. 19, asks about the forward shift over the reals. This kernel formula is derived here. -/
theorem ker_backward {A : Type*} [CommRing A] (b : A[X]) :
    (backward b).ker = A ∙ (1 - X * b) := by
  ext p; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have hd : p.divX = -(p.coeff 0 • b) := eq_neg_of_add_eq_zero_left h
    refine ⟨p.coeff 0, ?_⟩
    calc p.coeff 0 • (1 - X * b) = X * (-(p.coeff 0 • b)) + C (p.coeff 0) := by
           simp only [smul_eq_C_mul]; ring
         _ = p := by rw [← hd, X_mul_divX_add]
  · rintro ⟨c, rfl⟩; rw [map_smul, map_sub, backward_X]; simp [apply_backward]

/-- **Commutant of the polynomial shift.**
Over a commutative semiring, a linear endomorphism $T$ of the polynomial module commutes with
multiplication by $X$ if and only if $T$ is multiplication by $T(1)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.9, p. 19, poses the forward shift example over the reals. The description of all commuting
operators is derived here. -/
theorem commute_iff (T : R[X] →ₗ[R] R[X]) :
    Commute T (LinearMap.mulLeft R (X : R[X])) ↔ T = LinearMap.mulLeft R (T 1) := by
  constructor
  · intro h
    have he (p : R[X]) : T (X * p) = X * T p := DFunLike.congr_fun h.eq p
    apply LinearMap.ext; intro p
    change T p = T 1 * p
    induction p using Polynomial.recOnHorner with
    | M0 => simp
    | MC p c _ _ ih => rw [map_add, ih, map_C, mul_add, smul_eq_C_mul, mul_comm (C c)]
    | MX p _ ih => rw [mul_comm p X, he, ih]; ring
  · intro h
    change T * _ = _ * T
    apply LinearMap.ext; intro p
    change T (X * p) = X * T p
    conv_lhs => rw [h, LinearMap.mulLeft_apply]
    conv_rhs => rw [h, LinearMap.mulLeft_apply]
    ring

end PolynomialShiftInverses
