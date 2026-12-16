/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationLift

/-!
**Regular Principal Hom Coordinates.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MulOpposite

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- **Principal Hom From.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The right-linear quotient map $\kappa_m$ is the cokernel descent of $x\mapsto mx$.

Source: derived here.
-/
def principalHomFrom (a : R) (m : M) (hm : coefficientRightAction R a M m = 0) :
    quotient.{u, v} R a ⟶ M := by
  refine cokernel.desc (leftMultiplication.{u, v} R a) (regularHomFrom R M m) ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.down * op a) • m = 0
  rw [mul_smul, show op a • m = 0 from hm, smul_zero]

/-- **Principal Hom From π.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

For $m\in A_a(M)$, $\kappa_m\circ\pi_a(x)=mx$.

Source: derived here.
-/
@[reassoc]
theorem principalHomFrom_π (a : R) (m : M) (hm : coefficientRightAction R a M m = 0) :
    cokernel.π (leftMultiplication.{u, v} R a) ≫ principalHomFrom R M a m hm =
      regularHomFrom R M m :=
  cokernel.π_desc _ _ _

/-- **Principal Hom Value.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The quotient Hom coordinate is $\theta(f)=f([1])$.

Source: derived here.
-/
def principalHomValue (a : R) (f : quotient.{u, v} R a ⟶ M) : M :=
  regularHomEquiv R M (cokernel.π (leftMultiplication.{u, v} R a) ≫ f)

/-- **Principal Hom Value closed.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The coordinate satisfies $\theta(f)a=0$.

Source: derived here.
-/
theorem principalHomValue_closed (a : R) (f : quotient.{u, v} R a ⟶ M) :
    coefficientRightAction R a M (principalHomValue R M a f) = 0 := by
  dsimp only [principalHomValue]
  rw [← regularHomEquiv_leftMultiplication, ← Category.assoc, cokernel.condition,
    Preadditive.zero_comp, map_zero]

/-- **Principal Hom Value from.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

For $m\in A_a(M)$, $\theta(\kappa_m)=m$.

Source: derived here.
-/
theorem principalHomValue_from (a : R) (m : M)
    (hm : coefficientRightAction R a M m = 0) :
    principalHomValue R M a (principalHomFrom R M a m hm) = m := by
  dsimp only [principalHomValue]
  rw [principalHomFrom_π]
  exact (regularHomEquiv R M).apply_symm_apply m

/-- **Principal Hom From value.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

Every quotient morphism is recovered by $\kappa_{\theta(f)}=f$.

Source: derived here.
-/
theorem principalHomFrom_value (a : R) (f : quotient.{u, v} R a ⟶ M) :
    principalHomFrom R M a (principalHomValue R M a f) (principalHomValue_closed R M a f) = f := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  rw [principalHomFrom_π]
  change (regularHomEquiv R M).symm
      ((regularHomEquiv R M) (cokernel.π (leftMultiplication.{u, v} R a) ≫ f)) = _
  exact (regularHomEquiv R M).symm_apply_apply _

/-- **Hom group as a right annihilator.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The coordinate gives an additive equivalence $\operatorname{Hom}_R(C_a,M)\simeq A_a(M)$.

Source: derived here.
-/
def principalHomEquiv (a : R) :
    (quotient.{u, v} R a ⟶ M) ≃+ (coefficientRightAction R a M).ker where
  toFun f := ⟨principalHomValue R M a f, principalHomValue_closed R M a f⟩
  invFun m := principalHomFrom R M a m.val m.property
  left_inv := principalHomFrom_value R M a
  right_inv m := Subtype.ext (principalHomValue_from R M a m.val m.property)
  map_add' f g := by
    apply Subtype.ext
    change principalHomValue R M a (f + g) =
      principalHomValue R M a f + principalHomValue R M a g
    simp only [principalHomValue, Preadditive.comp_add, map_add]

/-- **Principal Hom Value zero.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The zero quotient morphism has coordinate $\theta(0)=0$.

Source: derived here.
-/
theorem principalHomValue_zero (a : R) :
    principalHomValue R M a (0 : quotient.{u, v} R a ⟶ M) = 0 := by
  simp only [principalHomValue, Preadditive.comp_zero, map_zero]

/-- **Principal Hom Value coefficient.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

For right-linear $g:M\to M'$, $\theta(g\circ f)=g(\theta(f))$.

Source: derived here.
-/
theorem principalHomValue_coefficient (a : R) (f : quotient.{u, v} R a ⟶ M)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    principalHomValue R M' a (f ≫ g) = g.hom (principalHomValue R M a f) := by
  rfl

/-- **Degree-zero precomposition by the middle scalar.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$. Put $C_b=R/bR$. For $r,s\in R$ with $sa=br$, the presentation map is
$q_{r,s}:C_a\to C_b$.

For $sa=br$ and $f:C_b\to M$, $\theta(f\circ q_{r,s})=\theta(f)s$.

Source: derived here.
-/
theorem principalHomValue_precomp (a b r s : R) (h : s * a = b * r)
    (f : quotient.{u, v} R b ⟶ M) :
    principalHomValue R M a (principalQuotientMap R a b r s h ≫ f) =
      coefficientRightAction R s M (principalHomValue R M b f) := by
  dsimp only [principalHomValue]
  rw [← Category.assoc, principalQuotientMap_π, Category.assoc,
    regularHomEquiv_leftMultiplication]

/-- **Principal Right Hom Presentation closed.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$. Put $C_b=R/bR$. For $r,s\in R$ with $sa=br$, the presentation map is
$q_{r,s}:C_a\to C_b$.

For $mb=0$ and $sa=br$, $(ms)a=m(sa)=m(br)=0$.

Source: derived here.
-/
theorem principalRightHomPresentation_closed (a b r s : R) (h : s * a = b * r)
    (m : M) (hm : coefficientRightAction R b M m = 0) :
    coefficientRightAction R a M (coefficientRightAction R s M m) = 0 := by
  change op a • (op s • m) = 0
  rw [← mul_smul]
  change op (s * a) • m = 0
  rw [h]
  change (op r * op b) • m = 0
  rw [mul_smul, show op b • m = 0 from hm, smul_zero]

/-- **Principal Hom From precomp.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$. Put $C_b=R/bR$. For $r,s\in R$ with $sa=br$, the presentation map is
$q_{r,s}:C_a\to C_b$.

For $mb=0$ and $sa=br$, $\kappa_m\circ q_{r,s}=\kappa_{ms}$.

Source: derived here.
-/
theorem principalHomFrom_precomp (a b r s : R) (h : s * a = b * r)
    (m : M) (hm : coefficientRightAction R b M m = 0) :
    principalQuotientMap R a b r s h ≫ principalHomFrom R M b m hm =
      principalHomFrom R M a (coefficientRightAction R s M m)
        (principalRightHomPresentation_closed R M a b r s h m hm) := by
  apply (principalHomEquiv R M a).injective
  apply Subtype.ext
  change principalHomValue R M a
      (principalQuotientMap R a b r s h ≫ principalHomFrom R M b m hm) =
    principalHomValue R M a (principalHomFrom R M a (coefficientRightAction R s M m) _)
  rw [principalHomValue_precomp, principalHomValue_from, principalHomValue_from]

/-- **Degree-zero Ext as a right annihilator.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The Hom coordinate gives $\operatorname{Ext}_R^0(C_a,M)\simeq A_a(M)$ as additive groups.

Source: derived here.
-/
def principalExtZeroIso (a : R) :
    AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} R a) M 0) ≅
      AddCommGrpCat.of (coefficientRightAction R a M).ker :=
  (Ext.addEquiv₀.trans (principalHomEquiv R M a)).toAddCommGrpIso

/-- **Principal Ext Zero Iso mk₀.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The degree-zero Ext class of $f:C_a\to M$ has coefficient coordinate $\theta(f)$.

Source: derived here.
-/
theorem principalExtZeroIso_mk₀ (a : R) (f : quotient.{u, v} R a ⟶ M) :
    (principalExtZeroIso R M a).hom (Ext.mk₀ f) = principalHomEquiv R M a f :=
  congrArg (principalHomEquiv R M a) (Ext.addEquiv₀.right_inv f)

/-- **Degree-zero Ext class of an annihilated coefficient.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The coefficient $m\in A_a(M)$ gives the degree-zero Ext class $[\kappa_m]$.

Source: derived here.
-/
def principalExtZeroClass (a : R) (m : M) (hm : coefficientRightAction R a M m = 0) :
    Ext.{max u v} (quotient.{u, v} R a) M 0 :=
  Ext.mk₀ (principalHomFrom R M a m hm)

/-- **Coefficient of a degree-zero Ext class.**

Let $R$ be a ring, $M$ a right $R$-module and $C_a=R/aR$. Set $A_a(M)=\{m\in M:ma=0\}$ as an
additive group. For $m\in A_a(M)$, write $\kappa_m:C_a\to M$ for $[x]\mapsto mx$ and
$\theta(f)=f([1])$.

The class $[\kappa_m]$ has coefficient coordinate $m$.

Source: derived here.
-/
theorem principalExtZeroClass_read (a : R) (m : M)
    (hm : coefficientRightAction R a M m = 0) :
    (principalExtZeroIso R M a).hom (principalExtZeroClass R M a m hm) = ⟨m, hm⟩ := by
  rw [principalExtZeroClass, principalExtZeroIso_mk₀]
  apply Subtype.ext
  exact principalHomValue_from R M a m hm

end ModuleCat.RegularElement
