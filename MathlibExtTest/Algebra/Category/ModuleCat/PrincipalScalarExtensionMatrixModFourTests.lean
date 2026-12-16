/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalScalarExtensionExt
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalBimoduleTensorPushout
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GroupWithZero.Defs

/-!
**Nonflat matrix scalar extension with noncommuting presentation maps.**

Put $R=M_2(\mathbb Z)$, $S=M_2(\mathbb Z/4)$ and let $f:R\to S$ be entrywise reduction.
The scalar $a=2I$ is left regular in $R$, but $f(a)=2I$ kills $x=2E_{21}\ne0$ in $S$.
Thus $L_1(-\otimes_R S)(R/aR)$ contains a nonzero class $\xi_x$.

The presentation parameters $(E_{12},E_{12})$ send this class to $\xi_{2E_{11}}\ne0$.
The next parameters $(E_{21},E_{21})$ return it to $\xi_x$.
Their ordered product $E_{21}E_{12}$ acts nontrivially, whereas the reversed product
$E_{12}E_{21}$ kills $x$. All matrices, coefficient modules and maps use the ring
and module structures of these matrix rings.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement.PrincipalScalarExtensionMatrixModFour

/-- **Integral source matrix ring.**

The source ring is $R=M_2(\mathbb Z)$, with its ordinary noncommutative matrix product.

Source: derived here.
-/
abbrev R := Matrix (Fin 2) (Fin 2) ℤ

/-- **Characteristic-four target matrix ring.**

The target ring is $S=M_2(\mathbb Z/4)$, with its ordinary matrix product.

Source: derived here.
-/
abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- **Entrywise reduction homomorphism.**

For $R=M_2(\mathbb Z)$ and $S=M_2(\mathbb Z/4)$, $f:R\to S$ reduces each entry modulo four.

Source: derived here.
-/
def f : R →+* S := (Int.castRingHom (ZMod 4)).mapMatrix

/-- **Regular right target coefficient.**

For $S=M_2(\mathbb Z/4)$, $B$ is the regular right $S$-module, with its lifted opposite carrier.

Source: derived here.
-/
abbrev B := rightRegular.{0, 0} S

/-- **Left integral action on the target coefficient.**

For entrywise reduction $f:M_2(\mathbb Z)\to M_2(\mathbb Z/4)$,
the coefficient $B=S_S$ has left $R$-action $r\cdot x=f(r)x$.

Source: derived here.
-/
instance coefficientLeftModule : Module R B := scalarExtensionLeftModule R S f

/-- **Commuting source and target actions.**

Left multiplication through $f:R\to S$ commutes with the right $S$-action on $B=S_S$.

Source: derived here.
-/
instance coefficientActionsComm : SMulCommClass R Sᵐᵒᵖ B :=
  scalarExtensionActionsComm R S f

/-- **Matrix scalar-extension tensor functor.**

For entrywise reduction $f:R\to S$, the functor $F(X)=X\otimes_R S$
uses the regular right target coefficient $B=S_S$ with the left action through $f$.

Source: derived here.
-/
abbrev F := ModuleCat.BalancedTensorRight.tensorFunctor R S B

/-- **Regular integral principal scalar.**

In $R=M_2(\mathbb Z)$, put $a=2I$.

Source: derived here.
-/
def a : R := 2

/-- **First noncommuting presentation parameter.**

In $R=M_2(\mathbb Z)$, put $r=E_{12}$.

Source: derived here.
-/
def r : R := Matrix.single 0 1 1

/-- **Second noncommuting presentation parameter.**

In $R=M_2(\mathbb Z)$, put $t=E_{21}$.

Source: derived here.
-/
def t : R := Matrix.single 1 0 1

/-- **Nonzero coefficient in the target annihilator.**

In $B=S_S$, with $S=M_2(\mathbb Z/4)$, put $x=2E_{21}$.

Source: derived here.
-/
def x : B := ULift.up (op (Matrix.single 1 0 2))

/-- **Nonzero coefficient after the first presentation map.**

In $B=S_S$, put $y=2E_{11}$.

Source: derived here.
-/
def y : B := ULift.up (op (Matrix.single 0 0 2))

/-- **Integral left regularity of the principal scalar.**

In $R=M_2(\mathbb Z)$, multiplication on the left by $a=2I$ is injective entrywise.

Source: derived here.
-/
theorem a_leftRegular : IsLeftRegular a := by
  intro X Y h
  apply Matrix.ext
  intro i j
  have he := congrArg (fun A : R => A i j) h
  simp only [a, two_mul, Matrix.add_apply] at he
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa only [two_mul] using he)

/-- **First principal presentation condition.**

For $a=2I$ and $r=E_{12}$ in $M_2(\mathbb Z)$, the parameters $(r,r)$ satisfy $ra=ar$.

Source: derived here.
-/
theorem condition_r : r * a = a * r := by
  simp only [a, mul_two, two_mul]

/-- **Second principal presentation condition.**

For $a=2I$ and $t=E_{21}$ in $M_2(\mathbb Z)$, the parameters $(t,t)$ satisfy $ta=at$.

Source: derived here.
-/
theorem condition_t : t * a = a * t := by
  simp only [a, mul_two, two_mul]

/-- **Target annihilation of the original coefficient.**

For $f:R\to S$ given by reduction modulo four, $a=2I$ and $x=2E_{21}$,
the left coefficient action is $a\cdot x=f(a)x=0$.

Source: derived here.
-/
theorem a_x_zero : a • x = 0 := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f a * (Matrix.single 1 0 2 : S) = 0
  rw [show f a = (2 : S) by simp only [a, map_ofNat]]
  decide

/-- **Target annihilation of the image coefficient.**

For $a=2I$ and $y=2E_{11}$ in $S=M_2(\mathbb Z/4)$, the action through $f$ gives $a\cdot y=0$.

Source: derived here.
-/
theorem a_y_zero : a • y = 0 := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f a * (Matrix.single 0 0 2 : S) = 0
  rw [show f a = (2 : S) by simp only [a, map_ofNat]]
  decide

/-- **Nonzero original coefficient.**

For $S=M_2(\mathbb Z/4)$, the coefficient $x=2E_{21}$ is nonzero, detected in entry $(2,1)$.

Source: derived here.
-/
theorem x_ne_zero : x ≠ 0 := by
  intro h
  have he := congrArg (fun z : B => z.down.unop 1 0) h
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **Nonzero first image coefficient.**

For $S=M_2(\mathbb Z/4)$, $y=2E_{11}$ is nonzero, detected in entry $(1,1)$.

Source: derived here.
-/
theorem y_ne_zero : y ≠ 0 := by
  intro h
  have he := congrArg (fun z : B => z.down.unop 0 0) h
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **First noncommuting coefficient image.**

For reduction $f:M_2(\mathbb Z)\to M_2(\mathbb Z/4)$,
$r=E_{12}$ acts on $x=2E_{21}$ as $r\cdot x=2E_{11}=y$.

Source: derived here.
-/
theorem r_x : r • x = y := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f r * (Matrix.single 1 0 2 : S) = Matrix.single 0 0 2
  decide

/-- **Second noncommuting coefficient image.**

For reduction $f:M_2(\mathbb Z)\to M_2(\mathbb Z/4)$,
$t=E_{21}$ acts on $y=2E_{11}$ as $t\cdot y=2E_{21}=x$.

Source: derived here.
-/
theorem t_y : t • y = x := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f t * (Matrix.single 0 0 2 : S) = Matrix.single 1 0 2
  decide

/-- **Reversed product kills the original coefficient.**

For $r=E_{12}$, $t=E_{21}$ and $x=2E_{21}$, the reversed product acts as $(rt)\cdot x=0$.
The ordered product $(tr)\cdot x$ returns $x$.

Source: derived here.
-/
theorem reverse_x_zero : (r * t) • x = 0 := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  change f (r * t) * (Matrix.single 1 0 2 : S) = 0
  decide

/-- **First derived scalar-extension input.**

For $R=M_2(\mathbb Z)$, $S=M_2(\mathbb Z/4)$, $a=2I$ and $x=2E_{21}$,
define $\xi\in L_1F(R/aR)$ by the inverse right-$S$ kernel coordinate of $x$.

Source: derived here.
-/
def ξ : (F.leftDerived 1).obj (quotient.{0, 0} R a) :=
  rightTensorPrincipalTorClass R S B a a_leftRegular x a_x_zero

/-- **First derived scalar-extension image.**

For $R=M_2(\mathbb Z)$, $S=M_2(\mathbb Z/4)$ and $a=2I$, define $\eta\in L_1F(R/aR)$
by the inverse kernel coordinate of $y=2E_{11}$.

Source: derived here.
-/
def η : (F.leftDerived 1).obj (quotient.{0, 0} R a) :=
  rightTensorPrincipalTorClass R S B a a_leftRegular y a_y_zero

/-- **Derived map of the first presentation square.**

For $R=M_2(\mathbb Z)$ and $a=2I$, let $q_{r,r}([z])=[rz]$ with $r=E_{12}$.
Define $\phi=L_1F(q_{r,r})$ on the first derived scalar-extension module.

Source: derived here.
-/
abbrev φ : (F.leftDerived 1).obj (quotient.{0, 0} R a) ⟶
    (F.leftDerived 1).obj (quotient.{0, 0} R a) :=
  (F.leftDerived 1).map (principalQuotientMap R a a r r condition_r)

/-- **Derived map of the second presentation square.**

For $R=M_2(\mathbb Z)$ and $a=2I$, let $q_{t,t}([z])=[tz]$ with $t=E_{21}$.
Define $\psi=L_1F(q_{t,t})$ on the first derived scalar-extension module.

Source: derived here.
-/
abbrev ψ : (F.leftDerived 1).obj (quotient.{0, 0} R a) ⟶
    (F.leftDerived 1).obj (quotient.{0, 0} R a) :=
  (F.leftDerived 1).map (principalQuotientMap R a a t t condition_t)

/-- **Nonzero first derived class.**

For reduction $f:M_2(\mathbb Z)\to M_2(\mathbb Z/4)$, $a=2I$ and $x=2E_{21}$,
the class $\xi$ is nonzero in $L_1F(R/aR)$ despite $a$ being regular over $R$.

Source: derived here.
-/
theorem ξ_ne_zero : ξ ≠ 0 :=
  rightTensorPrincipalTorClass_ne_zero R S B a a_leftRegular x a_x_zero x_ne_zero

/-- **Nonzero first presentation image class.**

For $a=2I$ and $y=2E_{11}$ in the characteristic-four target,
the class $\eta\in L_1F(R/aR)$ is nonzero.

Source: derived here.
-/
theorem η_ne_zero : η ≠ 0 :=
  rightTensorPrincipalTorClass_ne_zero R S B a a_leftRegular y a_y_zero y_ne_zero

/-- **First derived map reads the nonzero matrix action.**

For $r=E_{12}$, $x=2E_{21}$ and $y=2E_{11}$, the presentation-derived map
$\phi=L_1F(q_{r,r})$ satisfies $\phi(\xi)=\eta\ne0$.

Source: derived here.
-/
theorem φ_ξ : φ.hom ξ = η := by
  simpa only [φ, ξ, η, r_x] using
    rightTensorPrincipalTorClass_map R S B a a r r condition_r
      a_leftRegular a_leftRegular x a_x_zero

/-- **Second derived map returns the original class.**

For $t=E_{21}$, $y=2E_{11}$ and $x=2E_{21}$, the map
$\psi=L_1F(q_{t,t})$ satisfies $\psi(\eta)=\xi$.

Source: derived here.
-/
theorem ψ_η : ψ.hom η = ξ := by
  simpa only [ψ, ξ, η, t_y] using
    rightTensorPrincipalTorClass_map R S B a a t t condition_t
      a_leftRegular a_leftRegular y a_y_zero

/-- **Ordered derived composition is nonzero.**

For the two characteristic-four matrix presentation maps, first $\phi$ and then $\psi$
returns $\xi$: $(\psi\circ\phi)(\xi)=\xi\ne0$.

Source: derived here.
-/
theorem ordered_composite_ξ : (φ ≫ ψ).hom ξ = ξ := by
  change ψ.hom (φ.hom ξ) = ξ
  rw [φ_ξ, ψ_η]

/-- **The composed parameters retain their noncommutative order.**

For $r=E_{12}$ and $t=E_{21}$, the derived composite $\psi\circ\phi$
is induced by the principal quotient map with parameters $(tr,tr)$.

Source: derived here.
-/
theorem ordered_composite_parameters :
    φ ≫ ψ = (F.leftDerived 1).map
      (principalQuotientMap R a a (t * r) (t * r)
        (principalPresentation_comp_condition R a a a r r t t condition_r condition_t)) := by
  simp only [φ, ψ, ← Functor.map_comp, principalQuotientMap_comp]

/-- **Reversed parameter product gives a zero class.**

For $a=2I$, $r=E_{12}$ and $t=E_{21}$, the quotient map with reversed
parameters $(rt,rt)$ sends $\xi_{2E_{21}}$ to zero under $L_1F$.

Source: derived here.
-/
theorem reversed_parameters_ξ_zero :
    ((F.leftDerived 1).map (principalQuotientMap R a a (r * t) (r * t)
      (by simp only [a, mul_two, two_mul]))).hom ξ = 0 := by
  rw [show ξ = rightTensorPrincipalTorClass R S B a a_leftRegular x a_x_zero from rfl,
    rightTensorPrincipalTorClass_map]
  rw [reverse_x_zero]
  change (rightTensorPrincipalTorSubmoduleIso R S B a a_leftRegular).inv.hom 0 = 0
  exact map_zero _

/-- **Failure of target coefficient monicity.**

For $a=2I$ in $M_2(\mathbb Z)$ and $B=M_2(\mathbb Z/4)_S$,
the extended left action $A_a(x)=f(a)x$ is not monic, witnessed by $x=2E_{21}\ne0$.
This is the obstruction to exactness of the extended principal resolution.

Source: derived here.
-/
theorem extended_action_not_mono : ¬ Mono (bimoduleLeftAction R S B a) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (bimoduleLeftAction R S B a)).1 h
  exact x_ne_zero (hi (by simpa only [bimoduleLeftAction_apply, smul_zero] using a_x_zero))

/-- **Identification with the scalar-extension functor.**

For entrywise reduction $f:R\to S$ of the matrix rings,
the coefficient tensor functor $F$ equals the right-module scalar-extension functor $E_f$.

Source: derived here.
-/
theorem tensorFunctor_eq_scalarExtension : F = principalScalarExtension.{0, 0, 0} R S f := rfl

end ModuleCat.RegularElement.PrincipalScalarExtensionMatrixModFour
