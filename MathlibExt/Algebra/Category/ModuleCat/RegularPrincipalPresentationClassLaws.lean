/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtPresentation

/-!
**Regular Principal Presentation Class Laws.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. A second pair $r',s'\in R$ satisfies $s'a=br'$.
Assume $q_{r,s}=q_{r',s'}$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace ModuleCat.RegularElement

universe u v w

variable (R : Type u) [Ring R]

section LeftCoefficients

variable (N : ModuleCat.{max u v} R)

/-- **Principal Right Tor Presentation Map eq of fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. A second pair $r',s'\in R$ satisfies $s'a=br'$.
Assume $q_{r,s}=q_{r',s'}$.

Equal quotient maps induce equal first Tor maps $L_1T_N(q_{r,s})=L_1T_N(q_{r',s'})$.

Source: derived here.
-/
theorem principalRightTorPresentationMap_eq_of_fibre (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (hq : principalQuotientMap.{u, v} R a b r s h =
      principalQuotientMap.{u, v} R a b r' s' h') :
    principalRightTorPresentationMap.{u, v} R N a b r s h =
      principalRightTorPresentationMap.{u, v} R N a b r' s' h' := by
  dsimp only [principalRightTorPresentationMap]
  rw [hq]

/-- **Principal Right Tor Presentation Map kernel parameter zero.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group.

If $be=0$, then $L_1T_N(q_{e,0})=0$ without a target-regularity assumption.

Source: derived here.
-/
theorem principalRightTorPresentationMap_kernel_parameter_zero (a b e : R)
    (he : b * e = 0) :
    principalRightTorPresentationMap.{u, v} R N a b e 0 (by rw [zero_mul, he]) = 0 := by
  dsimp only [principalRightTorPresentationMap]
  rw [principalQuotientMap_kernel_parameter_zero R a b e he, Functor.map_zero]

/-- **Principal Annihilator Presentation Map null.**

Let $R$ be a ring, $N$ a left $R$-module and $a,b,k\in R$. Set $A_a(N)=\{n:an=0\}$ and
$A_b(N)=\{n:bn=0\}$. The boundary pair acts on these additive groups by $n\mapsto(ka)n$.

On $\{n\in N:an=0\}$, the scalar $ka$ acts by zero because $(ka)n=k(an)=0$.

Source: derived here.
-/
theorem principalAnnihilatorPresentationMap_null (a b k : R) :
    principalAnnihilatorPresentationMap R N a b (k * a) (b * k)
      (principalPresentation_null_condition R a b k) = 0 := by
  apply AddCommGrpCat.ext
  intro x
  apply Subtype.ext
  change (k * a) • x.val = 0
  rw [mul_smul, x.property, smul_zero]

/-- **Principal Right Tor Presentation Map fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$.

If $be=0$, $r'=r+ka+e$ and $s'=s+bk$, the two first Tor maps agree.

Source: derived here.
-/
theorem principalRightTorPresentationMap_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    principalRightTorPresentationMap.{u, v} R N a b r s h =
      principalRightTorPresentationMap.{u, v} R N a b r' s' h' := by
  exact principalRightTorPresentationMap_eq_of_fibre.{u, v} R N a b r s r' s' h h'
    ((principalQuotientMap_eq_iff_fibre_parameters.{u, v} R a b r s r' s' h h').2
      ⟨k, e, he, hr, hs⟩)

end LeftCoefficients

section RightCoefficients

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- **Additivity of first Ext presentation maps.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^1(-,M)$.

For $s'a=br'$, $q_{r+r',s+s'}^*=q_{r,s}^*+q_{r',s'}^*$.

Source: derived here.
-/
theorem quotientExtOnePullback_add (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    quotientExtOnePullback.{u, v} R M a b (r + r') (s + s')
        (principalPresentation_add_condition R a b r s r' s' h h').symm =
      quotientExtOnePullback.{u, v} R M a b r s h.symm +
        quotientExtOnePullback.{u, v} R M a b r' s' h'.symm := by
  simp only [quotientExtOnePullback, principalQuotientMap_add, op_add, Functor.map_add,
    NatTrans.app_add]

/-- **Quotient Ext One Pullback eq of fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^1(-,M)$. A second pair $r',s'\in R$
satisfies $s'a=br'$. Assume $q_{r,s}=q_{r',s'}$.

Equal quotient maps induce equal first Ext pullbacks $q_{r,s}^*=q_{r',s'}^*$.

Source: derived here.
-/
theorem quotientExtOnePullback_eq_of_fibre (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (hq : principalQuotientMap.{u, v} R a b r s h =
      principalQuotientMap.{u, v} R a b r' s' h') :
    quotientExtOnePullback.{u, v} R M a b r s h.symm =
      quotientExtOnePullback.{u, v} R M a b r' s' h'.symm := by
  dsimp only [quotientExtOnePullback]
  rw [hq]

/-- **Quotient Ext One Pullback null.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^1(-,M)$.

For $k\in R$, $q_{ka,bk}^*=0$.

Source: derived here.
-/
theorem quotientExtOnePullback_null (a b k : R) :
    quotientExtOnePullback.{u, v} R M a b (k * a) (b * k)
      (principalPresentation_null_condition R a b k).symm = 0 := by
  simp only [quotientExtOnePullback, principalQuotientMap_null, op_zero, Functor.map_zero,
    NatTrans.app_zero]

/-- **Quotient Ext One Pullback kernel parameter zero.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^1(-,M)$.

If $be=0$, then $q_{e,0}^*=0$, without assuming that $b$ is regular.

Source: derived here.
-/
theorem quotientExtOnePullback_kernel_parameter_zero (a b e : R) (he : b * e = 0) :
    quotientExtOnePullback.{u, v} R M a b e 0 (by rw [he, zero_mul]) = 0 := by
  simp only [quotientExtOnePullback, principalQuotientMap_kernel_parameter_zero R a b e he,
    op_zero, Functor.map_zero, NatTrans.app_zero]

/-- **Quotient Ext One Pullback add null.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^1(-,M)$.

For $k\in R$, $q_{r+ka,s+bk}^*=q_{r,s}^*$.

Source: derived here.
-/
theorem quotientExtOnePullback_add_null (a b r s k : R) (h : s * a = b * r) :
    quotientExtOnePullback.{u, v} R M a b (r + k * a) (s + b * k)
        (principalPresentation_add_condition R a b r s (k * a) (b * k) h
          (principalPresentation_null_condition R a b k)).symm =
      quotientExtOnePullback.{u, v} R M a b r s h.symm := by
  dsimp only [quotientExtOnePullback]
  rw [principalQuotientMap_add_null]

/-- **Quotient Ext One Pullback fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^1(-,M)$. For scalars $r',s',k,e\in R$,
assume $s'a=br'$, $be=0$, $r'=r+ka+e$ and $s'=s+bk$.

If $be=0$, $r'=r+ka+e$ and $s'=s+bk$, the two first Ext pullbacks agree.

Source: derived here.
-/
theorem quotientExtOnePullback_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    quotientExtOnePullback.{u, v} R M a b r s h.symm =
      quotientExtOnePullback.{u, v} R M a b r' s' h'.symm := by
  exact quotientExtOnePullback_eq_of_fibre.{u, v} R M a b r s r' s' h h'
    ((principalQuotientMap_eq_iff_fibre_parameters.{u, v} R a b r s r' s' h h').2
      ⟨k, e, he, hr, hs⟩)

end RightCoefficients

section RightCokernel

variable (M : ModuleCat.{w} Rᵐᵒᵖ)

/-- **Coefficient Right Action comp.**

Let $R$ be a ring and $M$ a right $R$-module. For $r,s\in R$, write $\rho_x:M\to M$ for the
additive action $m\mapsto mx$.

For $r,s\in R$, successive right actions are $m\mapsto mr\mapsto(mr)s=m(rs)$.

Source: derived here.
-/
theorem coefficientRightAction_comp (r s : R) :
    AddCommGrpCat.ofHom (coefficientRightAction R r M) ≫
        AddCommGrpCat.ofHom (coefficientRightAction R s M) =
      AddCommGrpCat.ofHom (coefficientRightAction R (r * s) M) := by
  ext m
  change op s • (op r • m) = op (r * s) • m
  simpa only [← mul_smul]

/-- **Coefficient Right Presentation Map null.**

Let $R$ be a ring, $M$ a right $R$-module and $a,b,k\in R$. Put $B_x(M)=M/Mx$ as an additive
group. The boundary pair $(ka,bk)$ defines the coefficient map $B_b(M)\to B_a(M)$ induced by
$m\mapsto mka$.

On the additive coefficient cokernels, the boundary pair induces zero because $m(ka)=(mk)a$.

Source: derived here.
-/
theorem coefficientRightPresentationMap_null (a b k : R) :
    coefficientRightPresentationMap R M a b (k * a) (b * k)
      (principalPresentation_null_condition R a b k).symm = 0 := by
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom
    (coefficientRightAction R b M)))).1
  simp only [coefficientRightPresentationMap_π, Preadditive.comp_zero]
  rw [← coefficientRightAction_comp R M k a, Category.assoc,
    cokernel.condition, Preadditive.comp_zero]

end RightCokernel

end ModuleCat.RegularElement
