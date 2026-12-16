/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationMap

/-!
**Regular Principal Presentation Additive.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR v

variable (R : Type uR) [Ring R]

/-- **Additivity of regular-module scalar maps.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

For $r,s\in R$, $\lambda_{r+s}=\lambda_r+\lambda_s$.

Source: derived here.
-/
theorem leftMultiplication_add (r s : R) :
    leftMultiplication.{uR, v} R (r + s) =
      leftMultiplication.{uR, v} R r + leftMultiplication.{uR, v} R s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (r + s) * x.down.unop = r * x.down.unop + s * x.down.unop
  exact add_mul _ _ _

/-- **Zero regular-module scalar map.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

The zero scalar gives $\lambda_0=0$.

Source: derived here.
-/
theorem leftMultiplication_zero : leftMultiplication.{uR, v} R 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (0 : R) * x.down.unop = 0
  exact zero_mul _

/-- **Negation of regular-module scalar maps.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

For $r\in R$, $\lambda_{-r}=-\lambda_r$.

Source: derived here.
-/
theorem leftMultiplication_neg (r : R) :
    leftMultiplication.{uR, v} R (-r) = -leftMultiplication.{uR, v} R r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (-r) * x.down.unop = -(r * x.down.unop)
  exact neg_mul _ _

/-- **Difference of regular-module scalar maps.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

For $r,s\in R$, $\lambda_{r-s}=\lambda_r-\lambda_s$.

Source: derived here.
-/
theorem leftMultiplication_sub (r s : R) :
    leftMultiplication.{uR, v} R (r - s) =
      leftMultiplication.{uR, v} R r - leftMultiplication.{uR, v} R s := by
  simp only [sub_eq_add_neg, leftMultiplication_add, leftMultiplication_neg]

/-- **Principal Presentation add condition.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$.

For a second square $s'a=br'$, $(s+s')a=b(r+r')$.

Source: derived here.
-/
theorem principalPresentation_add_condition (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    (s + s') * a = b * (r + r') := by
  rw [add_mul, mul_add, h, h']

/-- **Principal Presentation zero condition.**

Let $R$ be a ring, $a,b\in R$ and $C_a=R/aR$, $C_b=R/bR$ as right modules. The pair $(0,0)$
defines a presentation quotient map $q_{0,0}:C_a\to C_b$.

For arbitrary $a,b\in R$, the zero pair satisfies $0a=b0$.

Source: derived here.
-/
theorem principalPresentation_zero_condition (a b : R) : (0 : R) * a = b * 0 := by
  rw [zero_mul, mul_zero]

/-- **Principal Presentation neg condition.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$.

The pair $(-r,-s)$ satisfies $(-s)a=b(-r)$.

Source: derived here.
-/
theorem principalPresentation_neg_condition (a b r s : R) (h : s * a = b * r) :
    (-s) * a = b * (-r) := by
  rw [neg_mul, mul_neg, h]

/-- **Additivity of principal quotient maps.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$.

For $s'a=br'$, $q_{r+r',s+s'}=q_{r,s}+q_{r',s'}$.

Source: derived here.
-/
theorem principalQuotientMap_add (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    principalQuotientMap.{uR, v} R a b (r + r') (s + s')
        (principalPresentation_add_condition R a b r s r' s' h h') =
      principalQuotientMap.{uR, v} R a b r s h +
        principalQuotientMap.{uR, v} R a b r' s' h' := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{uR, v} R a))).1
  simp only [Preadditive.comp_add, principalQuotientMap_π, leftMultiplication_add,
    Preadditive.add_comp]

/-- **Zero principal quotient map.**

Let $R$ be a ring, $a,b\in R$ and $C_a=R/aR$, $C_b=R/bR$ as right modules. The pair $(0,0)$
defines a presentation quotient map $q_{0,0}:C_a\to C_b$.

The zero pair induces $q_{0,0}=0$.

Source: derived here.
-/
theorem principalQuotientMap_zero (a b : R) :
    principalQuotientMap.{uR, v} R a b 0 0
      (principalPresentation_zero_condition R a b) = 0 := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{uR, v} R a))).1
  simp only [principalQuotientMap_π, leftMultiplication_zero,
    Preadditive.zero_comp, Preadditive.comp_zero]

/-- **Principal Presentation null condition.**

Let $R$ be a ring and $a,b,k\in R$. Write $C_a=R/aR$, $C_b=R/bR$ as right modules. The boundary
pair $(ka,bk)$ defines $q_{ka,bk}:C_a\to C_b$.

For $k\in R$, the boundary pair $(ka,bk)$ satisfies $(bk)a=b(ka)$.

Source: derived here.
-/
theorem principalPresentation_null_condition (a b k : R) :
    (b * k) * a = b * (k * a) :=
  mul_assoc _ _ _

/-- **Vanishing of a boundary quotient map.**

Let $R$ be a ring and $a,b,k\in R$. Write $C_a=R/aR$, $C_b=R/bR$ as right modules. The boundary
pair $(ka,bk)$ defines $q_{ka,bk}:C_a\to C_b$.

For $k\in R$, $q_{ka,bk}=0$.

Source: derived here.
-/
theorem principalQuotientMap_null (a b k : R) :
    principalQuotientMap.{uR, v} R a b (k * a) (b * k)
      (principalPresentation_null_condition R a b k) = 0 := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{uR, v} R a))).1
  simp only [principalQuotientMap_π, Preadditive.comp_zero]
  rw [← leftMultiplication_comp R k b, Category.assoc, cokernel.condition,
    Preadditive.comp_zero]

/-- **Boundary invariance of a quotient map.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$.

For $k\in R$, $q_{r+ka,s+bk}=q_{r,s}$.

Source: derived here.
-/
theorem principalQuotientMap_add_null (a b r s k : R) (h : s * a = b * r) :
    principalQuotientMap.{uR, v} R a b (r + k * a) (s + b * k)
        (principalPresentation_add_condition R a b r s (k * a) (b * k) h
          (principalPresentation_null_condition R a b k)) =
      principalQuotientMap.{uR, v} R a b r s h := by
  rw [principalQuotientMap_add, principalQuotientMap_null, add_zero]

variable (N : ModuleCat.{max uR v} R)

/-- **Additivity of first Tor presentation maps.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group.

For $s'a=br'$, $L_1T_N(q_{r+r',s+s'})=L_1T_N(q_{r,s})+L_1T_N(q_{r',s'})$.

Source: derived here.
-/
theorem principalRightTorPresentationMap_add (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    principalRightTorPresentationMap.{uR, v} R N a b (r + r') (s + s')
        (principalPresentation_add_condition R a b r s r' s' h h') =
      principalRightTorPresentationMap.{uR, v} R N a b r s h +
        principalRightTorPresentationMap.{uR, v} R N a b r' s' h' := by
  dsimp only [principalRightTorPresentationMap]
  rw [principalQuotientMap_add, Functor.map_add]

/-- **Principal Right Tor Presentation Map zero.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group.

The zero pair induces $L_1T_N(q_{0,0})=0$.

Source: derived here.
-/
theorem principalRightTorPresentationMap_zero (a b : R) :
    principalRightTorPresentationMap.{uR, v} R N a b 0 0
      (principalPresentation_zero_condition R a b) = 0 := by
  dsimp only [principalRightTorPresentationMap]
  rw [principalQuotientMap_zero, Functor.map_zero]

/-- **Principal Right Tor Presentation Map null.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group.

For $k\in R$, $L_1T_N(q_{ka,bk})=0$.

Source: derived here.
-/
theorem principalRightTorPresentationMap_null (a b k : R) :
    principalRightTorPresentationMap.{uR, v} R N a b (k * a) (b * k)
      (principalPresentation_null_condition R a b k) = 0 := by
  dsimp only [principalRightTorPresentationMap]
  rw [principalQuotientMap_null, Functor.map_zero]

/-- **Principal Right Tor Presentation Map add null.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group.

For $k\in R$, $L_1T_N(q_{r+ka,s+bk})=L_1T_N(q_{r,s})$.

Source: derived here.
-/
theorem principalRightTorPresentationMap_add_null (a b r s k : R)
    (h : s * a = b * r) :
    principalRightTorPresentationMap.{uR, v} R N a b (r + k * a) (s + b * k)
        (principalPresentation_add_condition R a b r s (k * a) (b * k) h
          (principalPresentation_null_condition R a b k)) =
      principalRightTorPresentationMap.{uR, v} R N a b r s h := by
  dsimp only [principalRightTorPresentationMap]
  rw [principalQuotientMap_add_null]

end ModuleCat.RegularElement
