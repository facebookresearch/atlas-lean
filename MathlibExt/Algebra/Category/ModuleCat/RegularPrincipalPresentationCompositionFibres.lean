/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationClassLaws
import Mathlib.Tactic.Abel

/-!
**Regular Principal Presentation Composition Fibres.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/--
**Principal Presentation fibre condition.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

If $sa=br$ and $be=0$, then $(s+bk)a=b(r+ka+e)$.

Source: derived here.
-/
theorem principalPresentation_fibre_condition (a b r s k e : R)
    (h : s * a = b * r) (he : b * e = 0) :
    (s + b * k) * a = b * (r + k * a + e) := by
  rw [add_mul, mul_add, mul_add, mul_assoc, h, he, add_zero]

/--
**Principal Quotient Map fibre shift.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

If $sa=br$ and $be=0$, then $q_{r+ka+e,s+bk}=q_{r,s}$.

Source: derived here.
-/
theorem principalQuotientMap_fibre_shift (a b r s k e : R)
    (h : s * a = b * r) (he : b * e = 0) :
    principalQuotientMap.{u, v} R a b (r + k * a + e) (s + b * k)
        (principalPresentation_fibre_condition R a b r s k e h he) =
      principalQuotientMap.{u, v} R a b r s h := by
  exact (principalQuotientMap_eq_of_middle_difference.{u, v} R a b r s
    (r + k * a + e) (s + b * k) k h
    (principalPresentation_fibre_condition R a b r s k e h he) rfl).symm

/--
**Principal Presentation comp null left.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

If $sa=br$, then $(t+lb)(r+ka)=tr+Ka$.

Source: derived here.
-/
theorem principalPresentation_comp_null_left (a b r s t k l : R)
    (h : s * a = b * r) :
    (t + l * b) * (r + k * a) = t * r + (t * k + l * s + l * b * k) * a := by
  simp only [add_mul, mul_add, mul_assoc, h.symm] <;> abel

/--
**Degree-zero composition of boundary parameters.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

If $ub=ct$, then $(u+cl)(s+bk)=us+cK$.

Source: derived here.
-/
theorem principalPresentation_comp_null_middle (b c s t u k l : R)
    (h : u * b = c * t) :
    (u + c * l) * (s + b * k) = u * s + c * (t * k + l * s + l * b * k) := by
  have hu : u * (b * k) = c * (t * k) := by
    rw [← mul_assoc, h, mul_assoc]
  simp only [add_mul, mul_add, mul_assoc, hu] <;> abel

/--
**Degree-one composition of fibre parameters.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

If $sa=br$ and $be=0$, then $(t+lb+d)(r+ka+e)=tr+Ka+E$.

Source: derived here.
-/
theorem principalPresentation_comp_fibre_left (a b r s t k l e d : R)
    (h : s * a = b * r) (he : b * e = 0) :
    (t + l * b + d) * (r + k * a + e) =
      t * r + (t * k + l * s + l * b * k) * a +
        (t * e + d * (r + k * a + e)) := by
  simp only [add_mul, mul_add, mul_assoc, h.symm, he, mul_zero, add_zero] <;> abel

/--
**Target kernel of the composite residual.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

If $ub=ct$, $be=0$ and $cd=0$, then $cE=0$.

Source: derived here.
-/
theorem principalPresentation_comp_fibre_kernel (b c r t u k a e d : R)
    (h : u * b = c * t) (he : b * e = 0) (hd : c * d = 0) :
    c * (t * e + d * (r + k * a + e)) = 0 := by
  calc
    _ = (c * t) * e + (c * d) * (r + k * a + e) := by
      simp only [mul_add, mul_assoc]
    _ = u * (b * e) + 0 * (r + k * a + e) := by
      rw [← h, mul_assoc u b e, hd]
    _ = 0 := by simp only [he, mul_zero, zero_mul, zero_add]

/--
**Principal Presentation Morphism comp fibre.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

For $sa=br$, $ub=ct$, $be=cd=0$, the composite of shifted presentation morphisms has parameters
$(tr+Ka+E,us+cK)$.

Source: derived here.
-/
theorem principalPresentationMorphism_comp_fibre (a b c r s t u k l e d : R)
    (h : s * a = b * r) (h' : u * b = c * t) (he : b * e = 0) (hd : c * d = 0) :
    let K := t * k + l * s + l * b * k
    let E := t * e + d * (r + k * a + e)
    principalPresentationMorphism.{u, v} R a b (r + k * a + e) (s + b * k)
        (principalPresentation_fibre_condition R a b r s k e h he) ≫
      principalPresentationMorphism.{u, v} R b c (t + l * b + d) (u + c * l)
        (principalPresentation_fibre_condition R b c t u l d h' hd) =
      principalPresentationMorphism.{u, v} R a c (t * r + K * a + E) (u * s + c * K)
        (principalPresentation_fibre_condition R a c (t * r) (u * s) K E
          (principalPresentation_comp_condition R a b c r s t u h h')
          (principalPresentation_comp_fibre_kernel R b c r t u k a e d h' he hd)) := by
  dsimp only
  rw [principalPresentationMorphism_comp,
    principalPresentation_comp_fibre_left R a b r s t k l e d h he,
    principalPresentation_comp_null_middle R b c s t u k l h']

/--
**Principal Quotient Map comp fibre.**

Let $R$ be a ring and let $a,b,c,r,s,t,u,k,l,e,d\in R$. Put $K=tk+ls+lbk$ and $E=te+d(r+ka+e)$.
Quotient maps have endpoints $R/aR$, $R/bR$, $R/cR$. For $sa=br$, write $q_{r,s}:R/aR\to R/bR$
for $[x]\mapsto[sx]$. For $ub=ct$, write $q_{t,u}:R/bR\to R/cR$ for $[x]\mapsto[ux]$.

For $sa=br$, $ub=ct$, $be=cd=0$, the quotient composite of shifted representatives is
$q_{tr,us}:R/aR\to R/cR$.

Source: derived here.
-/
theorem principalQuotientMap_comp_fibre (a b c r s t u k l e d : R)
    (h : s * a = b * r) (h' : u * b = c * t) (he : b * e = 0) (hd : c * d = 0) :
    principalQuotientMap.{u, v} R a b (r + k * a + e) (s + b * k)
        (principalPresentation_fibre_condition R a b r s k e h he) ≫
      principalQuotientMap.{u, v} R b c (t + l * b + d) (u + c * l)
        (principalPresentation_fibre_condition R b c t u l d h' hd) =
      principalQuotientMap.{u, v} R a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  rw [principalQuotientMap_fibre_shift, principalQuotientMap_fibre_shift,
    principalQuotientMap_comp]

end ModuleCat.RegularElement
