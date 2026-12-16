/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationCompositionFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationModelFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationDerivedFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalLeftPresentationFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationRingFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalHomCoordinates
public import MathlibExtTest.Algebra.Category.ModuleCat.PrincipalTorMatrixPresentationTests
public import MathlibExtTest.Algebra.Category.ModuleCat.RegularPrincipalExtMatrixTests
public import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Tactic

/-!
**Principal Presentation Fibres ZMod Four Tests.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. The presentation quotient map is $q_{\rho,\sigma}:R/aR\to R/bR$,
$[x]\mapsto[\sigma x]$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian ModuleCat.RegularElement

namespace MathlibExtTest.PrincipalPresentationFibresZModFour

/-- **Characteristic-four coefficient ring.**

The coefficient ring is $K=\mathbb Z/4$.

Source: derived here.
-/
abbrev k := ZMod 4
/-- **Polynomial matrix presentation ring.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$ and $S=M_2(K)$. Entrywise evaluation at zero is
$\operatorname{ev}_0:R\to S$.

The noncommutative presentation ring is $R=M_2((\mathbb Z/4)[X])$.

Source: derived here.
-/
abbrev A := PrincipalTorMatrixPresentation.R k
/-- **Left matrix coefficient module.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$ and $S=M_2(K)$. Entrywise evaluation at zero is
$\operatorname{ev}_0:R\to S$.

The left coefficient module is $N={}_RM_2(\mathbb Z/4)$ with action $p\cdot
n=\operatorname{ev}_0(p)n$.

Source: derived here.
-/
abbrev L := PrincipalTorMatrixPresentation.N k
/-- **Right matrix coefficient module.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$ and $S=M_2(K)$. Entrywise evaluation at zero is
$\operatorname{ev}_0:R\to S$.

The right coefficient module is $M=M_2(\mathbb Z/4)_R$ with action $m\cdot
p=m\operatorname{ev}_0(p)$.

Source: derived here.
-/
abbrev MR := RegularPrincipalExtMatrix.MR k

/--
**Source polynomial relator.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The source relator is $a=XI$.

Source: derived here.
-/
abbrev alpha : A := PrincipalTorMatrixPresentation.a k
/--
**Target polynomial relator.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The regular target relator is $b=X^2I$.

Source: derived here.
-/
abbrev beta : A := PrincipalTorMatrixPresentation.b k
/--
**Degree-one matrix scalar.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The degree-one presentation scalar is $\rho=E_{12}$.

Source: derived here.
-/
abbrev rho : A := PrincipalTorMatrixPresentation.r k
/--
**Degree-zero matrix scalar.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The degree-zero presentation scalar is $\sigma=XE_{12}$.

Source: derived here.
-/
abbrev sigma : A := PrincipalTorMatrixPresentation.s k
/--
**Matrix boundary parameter.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The boundary parameter is $\kappa=E_{21}$.

Source: derived here.
-/
abbrev kappa : A := PrincipalTorMatrixPresentation.t k
/--
**Matrix coefficient cycle.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The coefficient cycle is $z=E_{21}\in N$.

Source: derived here.
-/
abbrev z : L := PrincipalTorMatrixPresentation.m k
/--
**Matrix image coefficient.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The left coefficient image is $z_{11}=E_{11}\in N$.

Source: derived here.
-/
abbrev z11 : L := PrincipalTorMatrixPresentation.e11 k

/--
**Boundary Rho.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed degree-one scalar is $\rho_H=\rho+\kappa a$.

Source: derived here.
-/
abbrev boundaryRho : A := rho + kappa * alpha
/--
**Boundary Sigma.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed degree-zero scalar is $\sigma_H=\sigma+b\kappa$.

Source: derived here.
-/
abbrev boundarySigma : A := sigma + beta * kappa

/--
**Boundary condition.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed pair satisfies $\sigma_Ha=b\rho_H$.

Source: derived here.
-/
theorem boundary_condition : boundarySigma * alpha = beta * boundaryRho :=
  principalPresentation_add_condition A alpha beta rho sigma (kappa * alpha)
    (beta * kappa) (PrincipalTorMatrixPresentation.condition k)
    (principalPresentation_null_condition A alpha beta kappa)

/--
**Boundary Rho ne rho.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The degree-one scalar changes nontrivially: $\rho_H\ne\rho$.

Source: derived here.
-/
theorem boundaryRho_ne_rho : boundaryRho ≠ rho := by
  intro h
  have hk0 : kappa * alpha = 0 := add_left_cancel
    (h.trans (add_zero rho).symm)
  have hk : kappa = 0 := RegularPrincipalExtMatrix.a_rightRegular k
    (by rw [hk0, zero_mul])
  have hm : z = 0 := (PrincipalTorMatrixPresentation.t_e11 k).symm.trans
    (by rw [hk, zero_smul])
  exact PrincipalTorMatrixPresentation.m_ne_zero k hm

/--
**Boundary Sigma ne sigma.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The degree-zero scalar changes nontrivially: $\sigma_H\ne\sigma$.

Source: derived here.
-/
theorem boundarySigma_ne_sigma : boundarySigma ≠ sigma := by
  intro h
  have hk0 : beta * kappa = 0 := add_left_cancel
    (h.trans (add_zero sigma).symm)
  have hk : kappa = 0 := PrincipalTorMatrixPresentation.b_leftRegular k
    (by rw [hk0, mul_zero])
  have hm : z = 0 := (PrincipalTorMatrixPresentation.t_e11 k).symm.trans
    (by rw [hk, zero_smul])
  exact PrincipalTorMatrixPresentation.m_ne_zero k hm

/--
**Boundary quotient eq.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed quotient map equals $q_{\rho,\sigma}:R/aR\to R/bR$.

Source: derived here.
-/
theorem boundary_quotient_eq :
    principalQuotientMap A alpha beta boundaryRho boundarySigma boundary_condition =
      principalQuotientMap A alpha beta rho sigma
        (PrincipalTorMatrixPresentation.condition k) :=
  principalQuotientMap_add_null A alpha beta rho sigma kappa
    (PrincipalTorMatrixPresentation.condition k)

/--
**Boundary tor class.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$.

The changed first Tor map sends $[z]$ to $[E_{11}]$.

Source: derived here.
-/
theorem boundary_tor_class :
    principalRightTorPresentationMap A L alpha beta boundaryRho boundarySigma boundary_condition
        (PrincipalTorMatrixPresentation.torClass k) =
      PrincipalTorMatrixPresentation.torImage k := by
  rw [principalRightTorPresentationMap_add_null A L alpha beta rho sigma kappa
    (PrincipalTorMatrixPresentation.condition k)]
  exact PrincipalTorMatrixPresentation.torMap_class k

/--
**Boundary tor class ne zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$.

The image of $[z]$ under the changed first Tor map is nonzero.

Source: derived here.
-/
theorem boundary_tor_class_ne_zero :
    principalRightTorPresentationMap A L alpha beta boundaryRho boundarySigma boundary_condition
      (PrincipalTorMatrixPresentation.torClass k) ≠ 0 := by
  rw [principalRightTorPresentationMap_add_null A L alpha beta rho sigma kappa
    (PrincipalTorMatrixPresentation.condition k)]
  exact PrincipalTorMatrixPresentation.torMap_class_ne_zero k

/--
**Right-product coefficient of the first Ext image.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$.

The changed first Ext pullback sends the positive coefficient class $[E_{21}]$ to $[E_{22}]$,
with right product $E_{21}E_{12}$.

Source: derived here.
-/
theorem boundary_ext_class :
    quotientExtOnePullback A MR alpha beta boundaryRho boundarySigma boundary_condition.symm
        (quotientExtOneClass A MR beta (PrincipalTorMatrixPresentation.b_leftRegular k)
          (RegularPrincipalExtMatrix.mR k)) =
      quotientExtOneClass A MR alpha (PrincipalTorMatrixPresentation.a_leftRegular k)
        (RegularPrincipalExtMatrix.e22R k) := by
  rw [quotientExtOnePullback_add_null A MR alpha beta rho sigma kappa
    (PrincipalTorMatrixPresentation.condition k)]
  exact RegularPrincipalExtMatrix.rightMap_class k

/--
**Boundary ext class ne zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_H=\rho+\kappa a$ and $\sigma_H=\sigma+b\kappa$. Write
$q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$.

The changed first Ext image of the positive coefficient class $[E_{21}]$ is nonzero.

Source: derived here.
-/
theorem boundary_ext_class_ne_zero :
    quotientExtOnePullback A MR alpha beta boundaryRho boundarySigma boundary_condition.symm
        (quotientExtOneClass A MR beta (PrincipalTorMatrixPresentation.b_leftRegular k)
          (RegularPrincipalExtMatrix.mR k)) ≠ 0 := by
  rw [quotientExtOnePullback_add_null A MR alpha beta rho sigma kappa
    (PrincipalTorMatrixPresentation.condition k)]
  exact RegularPrincipalExtMatrix.rightMap_class_ne_zero k

/-- **Scalar two squared zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The scalar matrix satisfies $(2I)^2=0$ in $R$.

Source: derived here.
-/
theorem scalar_two_squared_zero : (2 : A) * 2 = 0 := by
  calc
    _ = (4 : A) := by norm_num
    _ = 0 := CharP.cast_eq_zero A 4

/-- **Zero Divisor Target.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The zero-divisor target relator is $b_0=2I$.

Source: derived here.
-/
abbrev zeroDivisorTarget : A := 2
/-- **Residual.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The residual scalar is $\epsilon=2E_{12}$.

Source: derived here.
-/
abbrev residual : A := (2 : A) * rho

/-- **Target residual zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The target and residual satisfy $b_0\epsilon=0$.

Source: derived here.
-/
theorem target_residual_zero : zeroDivisorTarget * residual = 0 := by
  change (2 : A) * ((2 : A) * rho) = 0
  rw [← mul_assoc, scalar_two_squared_zero, zero_mul]

/-- **Residual condition.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The pair $(\epsilon,0)$ satisfies $0a=b_0\epsilon$.

Source: derived here.
-/
theorem residual_condition : (0 : A) * alpha = zeroDivisorTarget * residual := by
  rw [zero_mul, target_residual_zero]

/-- **Residual action.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The residual left action is $\epsilon z=2E_{11}=z_{11}+z_{11}$.

Source: derived here.
-/
theorem residual_action : residual • z = z11 + z11 := by
  simp only [residual, mul_smul, PrincipalTorMatrixPresentation.r_m, two_smul]

/-- **Doubled e11 ne zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. Coefficient doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The coefficient $2E_{11}$ is nonzero in $M_2(\mathbb Z/4)$.

Source: derived here.
-/
theorem doubled_e11_ne_zero : z11 + z11 ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : L => M 0 0) h
  change (1 : ZMod 4) + 1 = 0 at h00
  norm_num at h00

/-- **Residual action ne zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The residual action $\epsilon z=2E_{11}$ is nonzero.

Source: derived here.
-/
theorem residual_action_ne_zero : residual • z ≠ 0 := by
  rw [residual_action]
  exact doubled_e11_ne_zero

/-- **Residual ne zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The residual matrix $\epsilon=2E_{12}$ is nonzero in $R$.

Source: derived here.
-/
theorem residual_ne_zero : residual ≠ 0 := by
  intro h
  exact residual_action_ne_zero (by rw [h, zero_smul])

/-- **Nonregularity of the scalar-matrix target.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The target $b_0=2I$ is not left-regular, since it kills the nonzero $\epsilon$.

Source: derived here.
-/
theorem target_not_left_regular : ¬IsLeftRegular zeroDivisorTarget := by
  intro h
  exact residual_ne_zero (h (by rw [target_residual_zero, mul_zero]))

/-- **Residual quotient zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The quotient map $q_{\epsilon,0}:R/aR\to R/b_0R$ is zero.

Source: derived here.
-/
theorem residual_quotient_zero :
    principalQuotientMap A alpha zeroDivisorTarget residual 0 residual_condition = 0 :=
  principalQuotientMap_kernel_parameter_zero A alpha zeroDivisorTarget residual
    target_residual_zero

/-- **Residual outside the boundary image.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

There is no $q\in R$ with $\epsilon=qa$.

Source: derived here.
-/
theorem residual_not_boundary : ¬∃ q : A, residual = q * alpha := by
  rintro ⟨q, hq⟩
  apply residual_action_ne_zero
  rw [hq, mul_smul, PrincipalTorMatrixPresentation.a_m_zero, smul_zero]

/-- **Residual fibre needs kernel.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar.

The maps $q_{\epsilon,0}$ and $q_{0,0}$ agree, but their parameter difference cannot be a pair
$(qa,b_0q)$.

Source: derived here.
-/
theorem residual_fibre_needs_kernel :
    principalQuotientMap A alpha zeroDivisorTarget residual 0 residual_condition =
        principalQuotientMap A alpha zeroDivisorTarget 0 0
          (principalPresentation_zero_condition A alpha zeroDivisorTarget) ∧
      ¬∃ q : A, residual = q * alpha ∧ (0 : A) = zeroDivisorTarget * q := by
  refine ⟨?_, ?_⟩
  · rw [residual_quotient_zero, principalQuotientMap_zero]
  · rintro ⟨q, hq, _⟩
    exact residual_not_boundary ⟨q, hq⟩

/-- **Vanishing first Tor map of the residual pair.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. Write $[n]\in\operatorname{Tor}_1^R(R/aR,N)$ for the coefficient class when
$an=0$.

The first Tor map of $q_{\epsilon,0}$ sends the nonzero source class $[z]$ to zero; no
annihilator comparison at $b_0$ is used.

Source: derived here.
-/
theorem residual_actual_tor_zero :
    principalRightTorPresentationMap A L alpha zeroDivisorTarget residual 0 residual_condition
      (PrincipalTorMatrixPresentation.torClass k) = 0 := by
  simp only [principalRightTorPresentationMap_kernel_parameter_zero
    A L alpha zeroDivisorTarget residual target_residual_zero]

/-- **Residual source tor ne zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. Write $[n]\in\operatorname{Tor}_1^R(R/aR,N)$ for the coefficient class when
$an=0$.

The source class $[z]\in\operatorname{Tor}_1^R(R/aR,N)$ is nonzero.

Source: derived here.
-/
theorem residual_source_tor_ne_zero : PrincipalTorMatrixPresentation.torClass k ≠ 0 :=
  PrincipalTorMatrixPresentation.torClass_ne_zero k

/-- **Residual Annihilator Image.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. Write $[n]\in\operatorname{Tor}_1^R(R/aR,N)$ for the coefficient class when
$an=0$.

The residual action defines $\epsilon z\in\{n\in N:b_0n=0\}$.

Source: derived here.
-/
def residualAnnihilatorImage : annihilatorGroup A zeroDivisorTarget L :=
  principalAnnihilatorPresentationMap A L alpha zeroDivisorTarget residual 0 residual_condition
    ⟨z, PrincipalTorMatrixPresentation.a_m_zero k⟩

/-- **Residual Annihilator Image read.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. Write $[n]\in\operatorname{Tor}_1^R(R/aR,N)$ for the coefficient class when
$an=0$.

The annihilator coefficient is $\epsilon z=2E_{11}$.

Source: derived here.
-/
theorem residualAnnihilatorImage_read : residualAnnihilatorImage.val = z11 + z11 :=
  residual_action

/-- **Residual Annihilator Image ne zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. Write $[n]\in\operatorname{Tor}_1^R(R/aR,N)$ for the coefficient class when
$an=0$.

The annihilator coefficient $2E_{11}$ is nonzero although the first Tor map is zero.

Source: derived here.
-/
theorem residualAnnihilatorImage_ne_zero : residualAnnihilatorImage ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  change residualAnnihilatorImage.val = 0 at hv
  rw [residualAnnihilatorImage_read] at hv
  exact doubled_e11_ne_zero hv

/--
**Double Coefficient.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The left coefficient endomorphism is $D_N(n)=n+n$.

Source: derived here.
-/
def doubleCoefficient : L ⟶ L :=
  ModuleCat.ofHom ((LinearMap.id : L →ₗ[A] L) + LinearMap.id)

/--
**Double Coefficient apply.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

For $n\in N$, $D_N(n)=n+n$.

Source: derived here.
-/
theorem doubleCoefficient_apply (x : L) : doubleCoefficient.hom x = x + x := rfl

/--
**Doubled m ne zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The coefficient $2z=2E_{21}$ is nonzero.

Source: derived here.
-/
theorem doubled_m_ne_zero : z + z ≠ 0 := by
  intro h
  have h10 := congrArg (fun M : L => M 1 0) h
  change (1 : ZMod 4) + 1 = 0 at h10
  norm_num at h10

/--
**Nonzero kernel of coefficient doubling.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The nonzero coefficient $2z$ lies in $\ker D_N$, since $D_N(2z)=4z=0$.

Source: derived here.
-/
theorem doubleCoefficient_has_nonzero_kernel :
    z + z ≠ 0 ∧ doubleCoefficient.hom (z + z) = 0 := by
  refine ⟨doubled_m_ne_zero, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [doubleCoefficient_apply, z, PrincipalTorMatrixPresentation.m, Matrix.single]

/--
**Noninjectivity of coefficient doubling.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The coefficient endomorphism $D_N$ is not injective.

Source: derived here.
-/
theorem doubleCoefficient_not_injective : ¬Function.Injective doubleCoefficient.hom := by
  intro h
  exact doubled_m_ne_zero
    (h ((doubleCoefficient_has_nonzero_kernel.2).trans (map_zero doubleCoefficient.hom).symm))

/--
**Double Tor Class.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The doubled first Tor class is $[2z]\in\operatorname{Tor}_1^R(R/aR,N)$.

Source: derived here.
-/
def doubleTorClass : PrincipalTorMatrixPresentation.Tₐ k :=
  principalRightTorOneClass A L alpha (PrincipalTorMatrixPresentation.a_leftRegular k) (z + z)
    (by simp only [smul_add, PrincipalTorMatrixPresentation.a_m_zero, add_zero])

/--
**Double Tor Class coefficient.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The derived coefficient map of $D_N$ sends $[z]$ to $[2z]$.

Source: derived here.
-/
theorem doubleTorClass_coefficient :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor A).flip.map
      doubleCoefficient) 1).app (quotient A alpha)
      (PrincipalTorMatrixPresentation.torClass k) = doubleTorClass := by
  exact principalRightTorOneClass_coefficient A L alpha
    (PrincipalTorMatrixPresentation.a_leftRegular k) z
    (PrincipalTorMatrixPresentation.a_m_zero k) doubleCoefficient

/--
**Double Tor Class ne zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The first Tor class $[2z]$ is nonzero.

Source: derived here.
-/
theorem doubleTorClass_ne_zero : doubleTorClass ≠ 0 :=
  principalRightTorOneClass_ne_zero A L alpha (PrincipalTorMatrixPresentation.a_leftRegular k)
    (z + z) (by simp only [smul_add, PrincipalTorMatrixPresentation.a_m_zero, add_zero])
    doubled_m_ne_zero

/--
**Double Right Coefficient.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The right coefficient endomorphism is $D_M(m)=m+m$.

Source: derived here.
-/
def doubleRightCoefficient : MR ⟶ MR :=
  ModuleCat.ofHom ((LinearMap.id : MR →ₗ[Aᵐᵒᵖ] MR) + LinearMap.id)

/--
**Double Ext Input.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$. Coefficient doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The input first Ext class over $R/bR$ has positive coefficient $2E_{21}$.

Source: derived here.
-/
def doubleExtInput : AddCommGrpCat.of (Ext (quotient A beta) MR 1) :=
  quotientExtOneClass A MR beta (PrincipalTorMatrixPresentation.b_leftRegular k)
    (RegularPrincipalExtMatrix.mR k + RegularPrincipalExtMatrix.mR k)

/--
**Double Ext Image.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$. Coefficient doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The output first Ext class over $R/aR$ has positive coefficient $2E_{22}$.

Source: derived here.
-/
def doubleExtImage : AddCommGrpCat.of (Ext (quotient A alpha) MR 1) :=
  quotientExtOneClass A MR alpha (PrincipalTorMatrixPresentation.a_leftRegular k)
    (RegularPrincipalExtMatrix.e22R k + RegularPrincipalExtMatrix.e22R k)

/--
**Double Ext Input coefficient.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$. Coefficient doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The Ext coefficient map of $D_M$ sends $[E_{21}]$ to $[2E_{21}]$.

Source: derived here.
-/
theorem doubleExtInput_coefficient :
    quotientExtOneCoefficientMap A MR beta doubleRightCoefficient
        (quotientExtOneClass A MR beta (PrincipalTorMatrixPresentation.b_leftRegular k)
          (RegularPrincipalExtMatrix.mR k)) = doubleExtInput :=
  quotientExtOneClass_coefficient A MR beta (PrincipalTorMatrixPresentation.b_leftRegular k)
    (RegularPrincipalExtMatrix.mR k) doubleRightCoefficient

/--
**Double Ext Image presentation.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$. Coefficient doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The first Ext pullback of $q_{\rho,\sigma}$ sends $[2E_{21}]$ to $[2E_{22}]$.

Source: derived here.
-/
theorem doubleExtImage_presentation :
    quotientExtOnePullback A MR alpha beta rho sigma
      (PrincipalTorMatrixPresentation.condition k).symm doubleExtInput = doubleExtImage := by
  dsimp only [doubleExtInput, doubleExtImage]
  rw [quotientExtOnePullback_class A MR alpha beta rho sigma
    (PrincipalTorMatrixPresentation.condition k).symm
    (PrincipalTorMatrixPresentation.a_leftRegular k)
    (PrincipalTorMatrixPresentation.b_leftRegular k)]
  congr 1
  simp only [map_add, RegularPrincipalExtMatrix.right_r_m]

/--
**Doubled e22 ne zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Coefficient
doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The right coefficient $2E_{22}$ is nonzero.

Source: derived here.
-/
theorem doubled_e22_ne_zero :
    RegularPrincipalExtMatrix.e22R k + RegularPrincipalExtMatrix.e22R k ≠ 0 := by
  intro h
  have h11 := congrArg (fun M : MR => M 1 1) h
  change (1 : ZMod 4) + 1 = 0 at h11
  norm_num at h11

/--
**Double Ext Image ne zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/xR,M)$ for right quotient modules and
$x=a,b$. Coefficient doubling is $D_N(n)=n+n$ and $D_M(m)=m+m$.

The positive first Ext class $[2E_{22}]$ is nonzero.

Source: derived here.
-/
theorem doubleExtImage_ne_zero : doubleExtImage ≠ 0 :=
  quotientExtOneClass_ne_zero_of_action_zero A MR alpha
    (PrincipalTorMatrixPresentation.a_leftRegular k)
    (RegularPrincipalExtMatrix.right_action_zero k (RegularPrincipalExtMatrix.a k)
      (RegularPrincipalExtMatrix.evaluation_a k))
    (RegularPrincipalExtMatrix.e22R k + RegularPrincipalExtMatrix.e22R k) doubled_e22_ne_zero

/--
**Ordered tor composite nonzero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$. Put
$c=X^3I$, $t=E_{21}$, $u=XE_{21}$. The second presentation map has endpoints $R/bR$ and $R/cR$.

The successive first Tor maps for $E_{12}$ and $E_{21}$ have nonzero image, governed by
$E_{21}E_{12}$.

Source: derived here.
-/
theorem ordered_tor_composite_nonzero :
    PrincipalTorMatrixPresentation.torMap' k
      (PrincipalTorMatrixPresentation.torMap k (PrincipalTorMatrixPresentation.torClass k)) ≠ 0 :=
  PrincipalTorMatrixPresentation.successive_maps_class_ne_zero k

/--
**Reversed scalar kills cycle.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The reversed product kills the cycle: $(E_{12}E_{21})z=0$.

Source: derived here.
-/
theorem reversed_scalar_kills_cycle :
    (PrincipalTorMatrixPresentation.r k * PrincipalTorMatrixPresentation.t k) • z = 0 :=
  PrincipalTorMatrixPresentation.reverse_product_m_zero k

/--
**Left Boundary Rho.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_L=\rho+a\kappa$, $\sigma_L=\sigma+\kappa b$. The left quotient modules
are $R/Ra$ and $R/Rb$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map,
with $q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed left-presentation degree-one scalar is $\rho_L=\rho+a\kappa$.

Source: derived here.
-/
abbrev leftBoundaryRho : A := rho + alpha * kappa
/--
**Left Boundary Sigma.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_L=\rho+a\kappa$, $\sigma_L=\sigma+\kappa b$. The left quotient modules
are $R/Ra$ and $R/Rb$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map,
with $q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed left-presentation degree-zero scalar is $\sigma_L=\sigma+\kappa b$.

Source: derived here.
-/
abbrev leftBoundarySigma : A := sigma + kappa * beta

/--
**Left Boundary condition.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_L=\rho+a\kappa$, $\sigma_L=\sigma+\kappa b$. The left quotient modules
are $R/Ra$ and $R/Rb$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map,
with $q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The changed left pair satisfies $\rho_Lb=a\sigma_L$.

Source: derived here.
-/
theorem leftBoundary_condition : leftBoundaryRho * beta = alpha * leftBoundarySigma := by
  simpa only [add_zero] using leftPresentation_fibre_condition A alpha beta rho sigma kappa 0
    (RegularPrincipalExtMatrix.left_condition k) (zero_mul beta)

/--
**Left-product coefficient of the first Ext image.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Put $\rho_L=\rho+a\kappa$, $\sigma_L=\sigma+\kappa b$. The left quotient modules
are $R/Ra$ and $R/Rb$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map,
with $q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Positive
coefficient classes lie in $\operatorname{Ext}_R^1(R/Rx,N)$ for left quotient modules and
$x=a,b$.

The left-module first Ext pullback sends $[E_{21}]$ to $[E_{11}]$, with left product
$E_{12}E_{21}$.

Source: derived here.
-/
theorem left_boundary_ext_class :
    leftQuotientExtOnePullback A L alpha beta leftBoundaryRho leftBoundarySigma
        leftBoundary_condition
        (leftQuotientExtOneClass A L beta (RegularPrincipalExtMatrix.b_rightRegular k) z) =
      leftQuotientExtOneClass A L alpha (RegularPrincipalExtMatrix.a_rightRegular k) z11 := by
  have h := leftQuotientExtOnePullback_fibre A L alpha beta rho sigma leftBoundaryRho
    leftBoundarySigma kappa 0 (RegularPrincipalExtMatrix.left_condition k)
    leftBoundary_condition (zero_mul beta) (by simp only [add_zero]) rfl
  rw [← h]
  exact RegularPrincipalExtMatrix.leftMap_class k

/--
**Residual all derived zero.**

Let $R=M_2((\mathbb Z/4)[X])$ and $N=M_2(\mathbb Z/4)$ as a left $R$-module through evaluation
$X\mapsto0$. Put $a=XI$, $b_0=2I$, $\epsilon=2E_{12}$, $z=E_{21}$, $z_{11}=E_{11}$. The source
scalar $a$ is left-regular. The residual pair gives $q_{\epsilon,0}:R/aR\to R/b_0R$ with zero
middle scalar. For a right $R$-module $X$, let $T_N(X)=X\otimes_R N$ as an additive group.

For every $n\in\mathbb N$, $L_nT_N(q_{\epsilon,0})=0$.

Source: derived here.
-/
theorem residual_all_derived_zero (n : ℕ) :
    ((rightTensorGroup A L).leftDerived n).map
      (principalQuotientMap A alpha zeroDivisorTarget residual 0 residual_condition) = 0 := by
  rw [residual_quotient_zero, Functor.map_zero]

/--
**Reduce Scalar.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The coefficient homomorphism is reduction $\mathbb Z/4\to\mathbb Z/2$.

Source: derived here.
-/
def reduceScalar : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/--
**Reduce Ring.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Let $\bar
R=M_2((\mathbb Z/2)[X])$, and let $\varphi:R\to\bar R$ reduce each coefficient. The left module
$\bar N=M_2(\mathbb Z/2)$ uses evaluation at zero.

Entrywise coefficient reduction gives $\varphi:R\to\bar R=M_2((\mathbb Z/2)[X])$.

Source: derived here.
-/
def reduceRing : A →+* PrincipalTorMatrixPresentation.R (ZMod 2) :=
  (Polynomial.mapRingHom reduceScalar).mapMatrix

/--
**Reduced boundary quotient.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Let $\bar
R=M_2((\mathbb Z/2)[X])$, and let $\varphi:R\to\bar R$ reduce each coefficient. The left module
$\bar N=M_2(\mathbb Z/2)$ uses evaluation at zero.

Over $\bar R$, the quotient maps of the reduced boundary and original pairs agree.

Source: derived here.
-/
theorem reduced_boundary_quotient :
    principalQuotientMap (PrincipalTorMatrixPresentation.R (ZMod 2))
        (reduceRing alpha) (reduceRing beta) (reduceRing boundaryRho)
        (reduceRing boundarySigma)
        (principalPresentation_ring_condition reduceRing alpha beta boundaryRho boundarySigma
          boundary_condition) =
      principalQuotientMap (PrincipalTorMatrixPresentation.R (ZMod 2))
        (reduceRing alpha) (reduceRing beta) (reduceRing rho) (reduceRing sigma)
        (principalPresentation_ring_condition reduceRing alpha beta rho sigma
          (PrincipalTorMatrixPresentation.condition k)) :=
  principalQuotientMap_ring_eq_of_eq reduceRing alpha beta boundaryRho boundarySigma rho sigma
    boundary_condition (PrincipalTorMatrixPresentation.condition k) boundary_quotient_eq

/--
**Reduced boundary tor.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. For $x=a,b$,
write $[n]\in\operatorname{Tor}_1^R(R/xR,N)$ for the coefficient class when $xn=0$. Let $\bar
R=M_2((\mathbb Z/2)[X])$, and let $\varphi:R\to\bar R$ reduce each coefficient. The left module
$\bar N=M_2(\mathbb Z/2)$ uses evaluation at zero.

For $\bar N=M_2(\mathbb Z/2)$ through evaluation at zero, the first Tor maps of the two reduced
pairs agree.

Source: derived here.
-/
theorem reduced_boundary_tor :
    principalRightTorPresentationMap (PrincipalTorMatrixPresentation.R (ZMod 2))
        (PrincipalTorMatrixPresentation.N (ZMod 2))
        (reduceRing alpha) (reduceRing beta) (reduceRing boundaryRho)
        (reduceRing boundarySigma)
        (principalPresentation_ring_condition reduceRing alpha beta boundaryRho boundarySigma
          boundary_condition) =
      principalRightTorPresentationMap (PrincipalTorMatrixPresentation.R (ZMod 2))
        (PrincipalTorMatrixPresentation.N (ZMod 2))
        (reduceRing alpha) (reduceRing beta) (reduceRing rho) (reduceRing sigma)
        (principalPresentation_ring_condition reduceRing alpha beta rho sigma
          (PrincipalTorMatrixPresentation.condition k)) :=
  principalRightTorPresentationMap_ring_eq_of_eq reduceRing
    (PrincipalTorMatrixPresentation.N (ZMod 2)) alpha beta boundaryRho boundarySigma rho sigma
    boundary_condition (PrincipalTorMatrixPresentation.condition k) boundary_quotient_eq

/--
**Hom Input.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular.

The quotient morphism $\theta_b:R/bR\to M$ has generator coefficient $E_{21}$ and is induced by
$x\mapsto E_{21}\operatorname{ev}_0(x)$.

Source: derived here.
-/
def homInput : quotient A beta ⟶ MR :=
  principalHomFrom A MR beta (RegularPrincipalExtMatrix.mR k)
    (by simpa only [RegularPrincipalExtMatrix.right_action_zero k
      (RegularPrincipalExtMatrix.b k) (RegularPrincipalExtMatrix.evaluation_b k)])

/--
**Vanishing of degree-zero matrix precomposition.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Define
$\theta_b:R/bR\to M$ by $\theta_b([x])=E_{21}\operatorname{ev}_0(x)$ and let
$\zeta=[\theta_b]\in\operatorname{Ext}_R^0(R/bR,M)$.

The composition $\theta_b\circ q_{\rho,\sigma}$ is zero because
$E_{21}\operatorname{ev}_0(\sigma)=0$.

Source: derived here.
-/
theorem hom_degree_zero_precomp_zero :
    principalQuotientMap A alpha beta rho sigma
      (PrincipalTorMatrixPresentation.condition k) ≫ homInput = 0 := by
  apply (principalHomEquiv A MR alpha).injective
  apply Subtype.ext
  change principalHomValue A MR alpha
      (principalQuotientMap A alpha beta rho sigma
        (PrincipalTorMatrixPresentation.condition k) ≫ homInput) =
    principalHomValue A MR alpha (0 : quotient A alpha ⟶ MR)
  rw [principalHomValue_precomp, principalHomValue_zero]
  dsimp only [homInput]
  rw [principalHomValue_from]
  exact RegularPrincipalExtMatrix.right_s_m_zero k

/--
**Ext Zero Input.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Define
$\theta_b:R/bR\to M$ by $\theta_b([x])=E_{21}\operatorname{ev}_0(x)$ and let
$\zeta=[\theta_b]\in\operatorname{Ext}_R^0(R/bR,M)$.

The degree-zero Ext input is $\zeta=[\theta_b]\in\operatorname{Ext}_R^0(R/bR,M)$.

Source: derived here.
-/
def extZeroInput : Ext (quotient A beta) MR 0 := Ext.mk₀ homInput

/--
**Nonzero degree-zero matrix Ext class.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Define
$\theta_b:R/bR\to M$ by $\theta_b([x])=E_{21}\operatorname{ev}_0(x)$ and let
$\zeta=[\theta_b]\in\operatorname{Ext}_R^0(R/bR,M)$.

The degree-zero Ext class $\zeta$ is nonzero.

Source: derived here.
-/
theorem extZeroInput_ne_zero : extZeroInput ≠ 0 := by
  intro h
  have hx := congrArg (principalExtZeroIso A MR beta).hom h
  change (principalExtZeroIso A MR beta).hom (Ext.mk₀ homInput) =
    (principalExtZeroIso A MR beta).hom 0 at hx
  rw [principalExtZeroIso_mk₀, map_zero] at hx
  have hv := congrArg Subtype.val hx
  change principalHomValue A MR beta homInput = 0 at hv
  dsimp only [homInput] at hv
  rw [principalHomValue_from] at hv
  exact RegularPrincipalExtMatrix.matrixSingle_ne_zero k 1 0 hv

/--
**Ext Zero composed class zero.**

Let $K=\mathbb Z/4$, $R=M_2(K[X])$, $S=M_2(K)$. Coefficients $N={}_RS$ and $M=S_R$ use entrywise
evaluation $X\mapsto0$. Put $a=XI$, $b=X^2I$, $\rho=E_{12}$, $\sigma=XE_{12}$, $\kappa=E_{21}$
and $z=E_{21}$. Write $q_{\rho,\sigma}:R/aR\to R/bR$ for the presentation quotient map, with
$q_{\rho,\sigma}([x])=[\sigma x]$. Both $a$ and $b$ are left- and right-regular. Define
$\theta_b:R/bR\to M$ by $\theta_b([x])=E_{21}\operatorname{ev}_0(x)$ and let
$\zeta=[\theta_b]\in\operatorname{Ext}_R^0(R/bR,M)$.

The degree-zero Ext class of $\theta_b\circ q_{\rho,\sigma}$ is zero.

Source: derived here.
-/
theorem extZero_composed_class_zero :
    Ext.mk₀ (principalQuotientMap A alpha beta rho sigma
      (PrincipalTorMatrixPresentation.condition k) ≫ homInput) = 0 := by
  rw [hom_degree_zero_precomp_zero]
  exact Ext.addEquiv₀.symm.map_zero

end MathlibExtTest.PrincipalPresentationFibresZModFour
