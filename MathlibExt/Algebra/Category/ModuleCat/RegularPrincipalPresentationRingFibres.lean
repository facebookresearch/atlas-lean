/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationClassLaws
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationRingMap

/-!
**Regular Principal Presentation Ring Fibres.**

Let $f:R\to S$ be a ring homomorphism. For $sa=br$ and $s'a=br'$, let $q_{r,s},q_{r',s'}:R/aR\to
R/bR$ be right quotient maps. Write $\bar q_{r,s}=q^S_{f(r),f(s)}:S/f(a)S\to S/f(b)S$. For
scalars $r',s',k,e\in R$, assume $s'a=br'$, $be=0$, $r'=r+ka+e$ and $s'=s+bk$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

/--
**Principal Presentation fibre ring parameters.**

Let $f:R\to S$ be a ring homomorphism and let $a,b,r,s,r',s',k,e\in R$. Assume only $be=0$,
$r'=r+ka+e$ and $s'=s+bk$.

If $be=0$, $r'=r+ka+e$, $s'=s+bk$, then $f(b)f(e)=0$, $f(r')=f(r)+f(k)f(a)+f(e)$ and
$f(s')=f(s)+f(b)f(k)$.

Source: derived here.
-/
theorem principalPresentation_fibre_ring_parameters (a b r s r' s' k e : R)
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    f b * f e = 0 ∧ f r' = f r + f k * f a + f e ∧ f s' = f s + f b * f k := by
  constructor
  · simpa only [map_mul, map_zero] using congrArg f he
  constructor
  · simpa only [map_add, map_mul] using congrArg f hr
  · simpa only [map_add, map_mul] using congrArg f hs

/-- **Principal Quotient Map ring fibre.**

Let $f:R\to S$ be a ring homomorphism. For $sa=br$ and $s'a=br'$, let $q_{r,s},q_{r',s'}:R/aR\to
R/bR$ be right quotient maps. Write $\bar q_{r,s}=q^S_{f(r),f(s)}:S/f(a)S\to S/f(b)S$. For
scalars $r',s',k,e\in R$, assume $s'a=br'$, $be=0$, $r'=r+ka+e$ and $s'=s+bk$.

Explicit source fibre parameters imply $\bar q_{r,s}=\bar q_{r',s'}$.

Source: derived here.
-/
theorem principalQuotientMap_ring_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    principalQuotientMap.{uS, v} S (f a) (f b) (f r) (f s)
        (principalPresentation_ring_condition f a b r s h) =
      principalQuotientMap.{uS, v} S (f a) (f b) (f r') (f s')
        (principalPresentation_ring_condition f a b r' s' h') := by
  obtain ⟨he', hr', hs'⟩ := principalPresentation_fibre_ring_parameters f a b r s r' s' k e
    he hr hs
  exact (principalQuotientMap_eq_iff_fibre_parameters S (f a) (f b) (f r) (f s)
    (f r') (f s') (principalPresentation_ring_condition f a b r s h)
    (principalPresentation_ring_condition f a b r' s' h')).2 ⟨f k, f e, he', hr', hs'⟩

/-- **Principal Quotient Map ring eq of eq.**

Let $f:R\to S$ be a ring homomorphism. For $sa=br$ and $s'a=br'$, let $q_{r,s},q_{r',s'}:R/aR\to
R/bR$ be right quotient maps. Write $\bar q_{r,s}=q^S_{f(r),f(s)}:S/f(a)S\to S/f(b)S$.

An equality $q_{r,s}=q_{r',s'}$ over $R$ implies $\bar q_{r,s}=\bar q_{r',s'}$ over $S$.

Source: derived here.
-/
theorem principalQuotientMap_ring_eq_of_eq (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (hq : principalQuotientMap.{uR, v} R a b r s h =
      principalQuotientMap.{uR, v} R a b r' s' h') :
    principalQuotientMap.{uS, v} S (f a) (f b) (f r) (f s)
        (principalPresentation_ring_condition f a b r s h) =
      principalQuotientMap.{uS, v} S (f a) (f b) (f r') (f s')
        (principalPresentation_ring_condition f a b r' s' h') := by
  obtain ⟨k, e, he, hr, hs⟩ := principalQuotientMap_fibre_parameters R a b r s r' s' h h' hq
  exact principalQuotientMap_ring_fibre f a b r s r' s' k e h h' he hr hs

/-- **Principal Right Tor Presentation Map ring eq of eq.**

Let $f:R\to S$ be a ring homomorphism. For $sa=br$ and $s'a=br'$, let $q_{r,s},q_{r',s'}:R/aR\to
R/bR$ be right quotient maps. Write $\bar q_{r,s}=q^S_{f(r),f(s)}:S/f(a)S\to S/f(b)S$.

For any left $S$-module $N$, equality of the source quotient maps gives equality of the first
Tor maps of their target-ring parameters.

Source: derived here.
-/
theorem principalRightTorPresentationMap_ring_eq_of_eq
    (N : ModuleCat.{max uS v} S) (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (hq : principalQuotientMap.{uR, v} R a b r s h =
      principalQuotientMap.{uR, v} R a b r' s' h') :
    principalRightTorPresentationMap S N (f a) (f b) (f r) (f s)
        (principalPresentation_ring_condition f a b r s h) =
      principalRightTorPresentationMap S N (f a) (f b) (f r') (f s')
        (principalPresentation_ring_condition f a b r' s' h') := by
  exact principalRightTorPresentationMap_eq_of_fibre S N (f a) (f b) (f r) (f s)
    (f r') (f s') (principalPresentation_ring_condition f a b r s h)
    (principalPresentation_ring_condition f a b r' s' h')
    (principalQuotientMap_ring_eq_of_eq f a b r s r' s' h h' hq)

/-- **Quotient Ext One Pullback ring eq of eq.**

Let $f:R\to S$ be a ring homomorphism. For $sa=br$ and $s'a=br'$, let $q_{r,s},q_{r',s'}:R/aR\to
R/bR$ be right quotient maps. Write $\bar q_{r,s}=q^S_{f(r),f(s)}:S/f(a)S\to S/f(b)S$.

For any right $S$-module $M$, equality of the source quotient maps gives equality of the first
Ext pullbacks of their target-ring parameters.

Source: derived here.
-/
theorem quotientExtOnePullback_ring_eq_of_eq (M : ModuleCat.{max uS v} Sᵐᵒᵖ)
    (a b r s r' s' : R) (h : s * a = b * r) (h' : s' * a = b * r')
    (hq : principalQuotientMap.{uR, v} R a b r s h =
      principalQuotientMap.{uR, v} R a b r' s' h') :
    quotientExtOnePullback S M (f a) (f b) (f r) (f s)
        (principalPresentation_ring_condition f a b r s h).symm =
      quotientExtOnePullback S M (f a) (f b) (f r') (f s')
        (principalPresentation_ring_condition f a b r' s' h').symm := by
  exact quotientExtOnePullback_eq_of_fibre S M (f a) (f b) (f r) (f s)
    (f r') (f s') (principalPresentation_ring_condition f a b r s h)
    (principalPresentation_ring_condition f a b r' s' h')
    (principalQuotientMap_ring_eq_of_eq f a b r s r' s' h h' hq)

end ModuleCat.RegularElement
