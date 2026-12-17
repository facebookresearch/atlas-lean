/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarPrincipalPresentationNaturality
public import MathlibExtTest.Algebra.Category.ModuleCat.ScalarExtensionPolynomialMatrixChainTests

/-!
**Contravariant matrix controls for explicit principal projective maps.**

Use $R=M_2(\mathbb Z[X])$, $a=XI$, and the constant characteristic-four
right coefficient $M$ of the polynomial coefficient-reduction client.
Put $r=E_{12}$, $t=E_{21}$, $x=2E_{12}$ and $y=2E_{11}$.

The positive principal Ext classes of $x,y$ are nonzero. Pullback by $q_{t,t}$
sends $\xi_x$ to $\xi_y$, and then pullback by $q_{r,r}$ returns $\xi_x$.
The forward projective-map composite has parameters $(tr,tr)$; its Ext action
is contravariant. Reversing these parameters to $(rt,rt)$ gives a zero class.
All presentations, coefficient maps and matrix products use the previously constructed modules.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement.ExplicitPrincipalMatrixVariance

open ScalarExtensionPolynomialMatrixChain

/-- **First noncommuting integral presentation parameter.**

In $R=M_2(\mathbb Z[X])$, let $r=E_{12}$.

Source: derived here.
-/
def r : R := Matrix.single 0 1 1

/-- **Second noncommuting integral presentation parameter.**

In $R=M_2(\mathbb Z[X])$, let $t=E_{21}$.

Source: derived here.
-/
def t : R := Matrix.single 1 0 1

/-- **First principal matrix square.**

For $a=XI$ and $r=E_{12}$ in $M_2(\mathbb Z[X])$, $(r,r)$ satisfies $ra=ar$.
Only the scalar-matrix commutation in this example is used.

Source: derived here.
-/
theorem condition_r : r * a = a * r := by
  simp only [a, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **Second principal matrix square.**

For $a=XI$ and $t=E_{21}$ in $M_2(\mathbb Z[X])$, $(t,t)$ satisfies $ta=at$.

Source: derived here.
-/
theorem condition_t : t * a = a * t := by
  simp only [a, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **Nonzero contravariant input coefficient.**

In the constant right characteristic-four coefficient $M$, put $x=2E_{12}$.

Source: derived here.
-/
def x : M := Matrix.single 0 1 2

/-- **Nonzero contravariant intermediate coefficient.**

In the constant right characteristic-four coefficient $M$, put $y=2E_{11}$.

Source: derived here.
-/
def y : M := Matrix.single 0 0 2

private theorem evaluate_r : e (f r) = (Matrix.single 0 1 1 : K) := by
  ext i j
  simp [r, ScalarExtensionPolynomialMatrixChain.f, e, Matrix.single]

private theorem evaluate_t : e (f t) = (Matrix.single 1 0 1 : K) := by
  ext i j
  simp [t, ScalarExtensionPolynomialMatrixChain.f, e, Matrix.single]

/-- **Right coefficient action of the second parameter.**

For $x=2E_{12}$ and $t=E_{21}$, the right $R$-coefficient action is $xt=2E_{11}=y$.
It uses entrywise coefficient reduction and evaluation at zero on $M$.

Source: derived here.
-/
theorem x_t : coefficientRightAction R t M x = y := by
  change (Matrix.single 0 1 2 : K) * e (f t) = Matrix.single 0 0 2
  rw [evaluate_t]
  decide

/-- **Right coefficient action of the first parameter.**

For $y=2E_{11}$ and $r=E_{12}$, the right $R$-coefficient action is $yr=2E_{12}=x$.

Source: derived here.
-/
theorem y_r : coefficientRightAction R r M y = x := by
  change (Matrix.single 0 0 2 : K) * e (f r) = Matrix.single 0 1 2
  rw [evaluate_r]
  decide

/-- **Reversed parameter product kills the input.**

For $r=E_{12}$, $t=E_{21}$ and $x=2E_{12}$, right action by $rt=E_{11}$ is zero.
Right action by $tr=E_{22}$ preserves $x$.

Source: derived here.
-/
theorem x_rt_zero : coefficientRightAction R (r * t) M x = 0 := by
  change (Matrix.single 0 1 2 : K) * e (f (r * t)) = 0
  rw [f.map_mul, e.map_mul, evaluate_r, evaluate_t]
  decide

/-- **Positive input Ext class for the explicit maps.**

For $a=XI$ in $R=M_2(\mathbb Z[X])$ and the constant right coefficient $M$,
let $\xi_x$ be the positive principal Ext class of $x=2E_{12}$.

Source: derived here.
-/
def ξx : Ext.{0} (quotient.{0, 0} R a) M 1 := quotientExtOneClass R M a a_leftRegular x

/-- **Positive intermediate Ext class for the explicit maps.**

For $a=XI$ and coefficient $M$, let $\xi_y$ be the positive principal Ext class of $y=2E_{11}$.

Source: derived here.
-/
def ξy : Ext.{0} (quotient.{0, 0} R a) M 1 := quotientExtOneClass R M a a_leftRegular y

/-- **Nonzero input class.**

For $a=XI$ and the constant right coefficient $M$, the class $\xi_x$ of
$x=2E_{12}$ is nonzero. Right action by $a$ on $M$ is zero and the entry $x_{12}=2$ is nonzero.

Source: derived here.
-/
theorem ξx_ne_zero : ξx ≠ 0 := by
  apply quotientExtOneClass_ne_zero_of_action_zero R M a a_leftRegular source_action_zero
  intro h
  have he := congrArg (fun z : M => z 0 1) h
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **Nonzero intermediate class.**

For $a=XI$ and coefficient $M$, the positive principal class $\xi_y$ of
$y=2E_{11}$ is nonzero, detected by its entry $(1,1)$.

Source: derived here.
-/
theorem ξy_ne_zero : ξy ≠ 0 := by
  apply quotientExtOneClass_ne_zero_of_action_zero R M a a_leftRegular source_action_zero
  intro h
  have he := congrArg (fun z : M => z 0 0) h
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **Second-parameter pullback has a nonzero intermediate value.**

Pullback by the quotient map $q_{t,t}$ on $R/aR$ sends the nonzero
positive class of $2E_{12}$ to the nonzero class of $2E_{11}$.

Source: derived here.
-/
theorem pullback_t_ξx : quotientExtOnePullback R M a a t t condition_t.symm ξx = ξy := by
  simpa only [ξx, ξy, x_t] using
    quotientExtOnePullback_class R M a a t t condition_t.symm a_leftRegular a_leftRegular x

/-- **First-parameter pullback returns the original class.**

Pullback by $q_{r,r}$ sends the nonzero positive class of $2E_{11}$ back
to the class of $2E_{12}$, because right coefficient action is multiplication by $r$.

Source: derived here.
-/
theorem pullback_r_ξy : quotientExtOnePullback R M a a r r condition_r.symm ξy = ξx := by
  simpa only [ξx, ξy, y_r] using
    quotientExtOnePullback_class R M a a r r condition_r.symm a_leftRegular a_leftRegular y

/-- **Contravariant order of the nonzero composite.**

For the forward principal maps first $q_{r,r}$ and then $q_{t,t}$, the Ext
pullbacks act first by $t$ and then by $r$. Their composite preserves $\xi_x\ne0$.

Source: derived here.
-/
theorem ordered_Ext_composite :
    (quotientExtOnePullback R M a a t t condition_t.symm ≫
      quotientExtOnePullback R M a a r r condition_r.symm) ξx = ξx := by
  change quotientExtOnePullback R M a a r r condition_r.symm
    (quotientExtOnePullback R M a a t t condition_t.symm ξx) = ξx
  rw [pullback_t_ξx, pullback_r_ξy]

/-- **Wrong reversed parameters give a zero Ext value.**

For $a=XI$, $r=E_{12}$ and $t=E_{21}$, the reversed parameters $(rt,rt)$
give a principal quotient map whose Ext pullback kills $\xi_x$.

Source: derived here.
-/
theorem reversed_Ext_zero :
    quotientExtOnePullback R M a a (r * t) (r * t)
      (by simp only [a, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]) ξx = 0 := by
  rw [ξx, quotientExtOnePullback_class R M a a (r * t) (r * t) _
    a_leftRegular a_leftRegular, x_rt_zero, quotientExtOneClass_zero]

/-- **Nonzero vector in the original integral projective model.**

In the regular right module of $R=M_2(\mathbb Z[X])$, let $v=2E_{21}$.
It is an element of degree one of the regular principal projective resolution of $R/aR$.

Source: derived here.
-/
def chainInput : rightRegular.{0, 0} R := ULift.up (op (Matrix.single 1 0 2))

/-- **Ordered projective degree-one map returns the original vector.**

For the supplied projective maps of $(r,r)$ and $(t,t)$, where $r=E_{12}$
and $t=E_{21}$, the forward composite has degree-one action $v\mapsto(tr)v$.
On the integral vector $v=2E_{21}$ this is $v$, independently of the Ext pullback computation.

Source: derived here.
-/
theorem projective_ordered_degree_one :
    (((principalProjectivePresentationHom.{0, 0} R a a r r condition_r
      a_leftRegular a_leftRegular).comp
      (principalProjectivePresentationHom R a a t t condition_t
        a_leftRegular a_leftRegular)).hom.f 1).hom chainInput = chainInput := by
  rw [ProjectiveResolution.Hom.comp_hom, HomologicalComplex.comp_f,
    principalProjectivePresentationHom_f_one, principalProjectivePresentationHom_f_one,
    leftMultiplication_comp]
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (t * r) * (Matrix.single 1 0 2 : R) = Matrix.single 1 0 2
  simp only [t, r, Matrix.single_mul_single_same, one_mul]

/-- **Reversed projective degree-one parameters kill the vector.**

For $r=E_{12}$, $t=E_{21}$ and $v=2E_{21}$ in the integral regular right module,
the supplied principal map with reversed parameters $(rt,rt)$ has degree-one value zero.
This differs from the independently computed ordered value $v$.

Source: derived here.
-/
theorem projective_reversed_degree_one_zero :
    ((principalProjectivePresentationHom.{0, 0} R a a (r * t) (r * t)
      (by simp only [a, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
      a_leftRegular a_leftRegular).hom.f 1).hom chainInput = 0 := by
  rw [principalProjectivePresentationHom_f_one]
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (r * t) * (Matrix.single 1 0 2 : R) = 0
  rw [show r * t = (Matrix.single 0 0 1 : R) by
    simp only [r, t, Matrix.single_mul_single_same, one_mul]]
  exact Matrix.single_mul_single_of_ne (1 : Polynomial ℤ) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)
    (by decide) (2 : Polynomial ℤ)

end ModuleCat.RegularElement.ExplicitPrincipalMatrixVariance
