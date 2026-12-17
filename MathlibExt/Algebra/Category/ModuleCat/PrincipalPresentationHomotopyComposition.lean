/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationHomotopyFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationCompositionFibres

/-!
**Ordered composition of principal presentation homotopy gauges.**

For a ring $R$, the map $(r,s):R/aR\to R/bR$ has $sa=br$ and
chain components $\lambda_s,\lambda_r$. The map $(t,w):R/bR\to R/cR$
has $wb=ct$. Their forward composite has parameters $(tr,ws)$.

A shift $(ka,bk)$ has homotopy component $\lambda_k$.
Postcomposition sends its gauge to $tk$; precomposition sends a later gauge $l$ to $ls$.
For shifts in both maps, the composed relative homotopy has
gauge $K=tk+ls+lbk$. These are the components of the existing homotopy
composition operations, without a commutativity assumption on $R$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution HomologicalComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Postcomposition of the explicit boundary homotopy.**

For $a,b,c,k,t,w\in R$ with $wb=ct$, postcomposing the null-homotopy
of the pair $(ka,bk)$ by the presentation map $(t,w)$ gives sole degree-zero
homotopy component $\lambda_{tk}$. The order follows $\lambda_k$ and then $\lambda_t$.

Source: derived here.
-/
theorem principalPresentationNullHomotopy_compRight_hom_zero_one
    (a b c k t w : R) (h : w * b = c * t) :
    ((principalPresentationNullHomotopy.{u, v} R a b k).compRight
      (presentationComplexMap (principalPresentationMorphism R b c t w h))).hom 0 1 =
      leftMultiplication.{u, v} R (t * k) := by
  change leftMultiplication R k ≫ leftMultiplication R t = leftMultiplication R (t * k)
  exact leftMultiplication_comp R k t

/-- **Precomposition of the explicit boundary homotopy.**

For $a,b,c,r,s,l\in R$ with $sa=br$, precomposing the null-homotopy
of the pair $(lb,cl)$ by the presentation map $(r,s)$ gives sole degree-zero
homotopy component $\lambda_{ls}$. The order follows $\lambda_s$ and then $\lambda_l$.

Source: derived here.
-/
theorem principalPresentationNullHomotopy_compLeft_hom_zero_one
    (a b c r s l : R) (h : s * a = b * r) :
    ((principalPresentationNullHomotopy.{u, v} R b c l).compLeft
      (presentationComplexMap (principalPresentationMorphism R a b r s h))).hom 0 1 =
      leftMultiplication.{u, v} R (l * s) := by
  change leftMultiplication R s ≫ leftMultiplication R l = leftMultiplication R (l * s)
  exact leftMultiplication_comp R s l

/-- **Composition of two boundary homotopies.**

For $a,b,c,k,l\in R$, composing the two null-homotopies of $(ka,bk)$
and $(lb,cl)$ gives degree-zero homotopy component $\lambda_{lbk}$.
The term through the zero first map vanishes. Neither $a,b,c$ is assumed regular.

Source: derived here.
-/
theorem principalPresentationNullHomotopy_comp_hom_zero_one (a b c k l : R) :
    ((principalPresentationNullHomotopy.{u, v} R a b k).comp
      (principalPresentationNullHomotopy R b c l)).hom 0 1 =
      leftMultiplication.{u, v} R (l * b * k) := by
  change (leftMultiplication R k ≫ leftMultiplication R (l * b)) +
    (0 : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R) ≫
      leftMultiplication R l = leftMultiplication R (l * b * k)
  rw [CategoryTheory.Limits.zero_comp, add_zero, leftMultiplication_comp]

/-- **Postcomposition of a relative boundary shift.**

For $sa=br$, $wb=ct$ and $k\in R$, postcomposition by the map $(t,w)$
of the relative homotopy from $(r+ka,s+bk)$ to $(r,s)$ has component $\lambda_{tk}$
from degree zero to degree one. All endpoint maps are the explicit presentation maps.

Source: derived here.
-/
theorem principalPresentationGaugeHomotopy_compRight_hom_zero_one
    (a b c r s k t w : R) (h : s * a = b * r) (h' : w * b = c * t) :
    ((principalPresentationGaugeHomotopy.{u, v} R a b r s k h).compRight
      (presentationComplexMap (principalPresentationMorphism R b c t w h'))).hom 0 1 =
      leftMultiplication.{u, v} R (t * k) := by
  change (principalPresentationGaugeHomotopy.{u, v} R a b r s k h).hom 0 1 ≫
    leftMultiplication R t = leftMultiplication R (t * k)
  rw [principalPresentationGaugeHomotopy_hom_zero_one, leftMultiplication_comp]

/-- **Precomposition of a relative boundary shift.**

For $sa=br$, $wb=ct$ and $l\in R$, precomposition by the map $(r,s)$
of the relative homotopy from $(t+lb,w+cl)$ to $(t,w)$ has component $\lambda_{ls}$
from degree zero to degree one. The middle-map parameter is $s$.

Source: derived here.
-/
theorem principalPresentationGaugeHomotopy_compLeft_hom_zero_one
    (a b c r s t w l : R) (h : s * a = b * r) (h' : w * b = c * t) :
    ((principalPresentationGaugeHomotopy.{u, v} R b c t w l h').compLeft
      (presentationComplexMap (principalPresentationMorphism R a b r s h))).hom 0 1 =
      leftMultiplication.{u, v} R (l * s) := by
  change leftMultiplication R s ≫
    (principalPresentationGaugeHomotopy.{u, v} R b c t w l h').hom 0 1 =
      leftMultiplication R (l * s)
  rw [principalPresentationGaugeHomotopy_hom_zero_one, leftMultiplication_comp]

/-- **The full ordered gauge of two shifted maps.**

For $sa=br$, $wb=ct$ and shifts $k,l\in R$, compose the relative
homotopies from $(r+ka,s+bk)$ to $(r,s)$ and from $(t+lb,w+cl)$ to $(t,w)$.
Their degree-zero-to-one component is $\lambda_K$ for $K=tk+ls+lbk$.
The term $lbk$ is retained in its original noncommutative order.

Source: derived here.
-/
theorem principalPresentationGaugeHomotopy_comp_hom_zero_one
    (a b c r s t w k l : R) (h : s * a = b * r) (h' : w * b = c * t) :
    ((principalPresentationGaugeHomotopy.{u, v} R a b r s k h).comp
      (principalPresentationGaugeHomotopy R b c t w l h')).hom 0 1 =
      leftMultiplication.{u, v} R (t * k + l * s + l * b * k) := by
  change ((principalPresentationGaugeHomotopy.{u, v} R a b r s k h).hom 0 1 ≫
      leftMultiplication R (t + l * b)) +
    (leftMultiplication R s ≫
      (principalPresentationGaugeHomotopy.{u, v} R b c t w l h').hom 0 1) =
        leftMultiplication R (t * k + l * s + l * b * k)
  rw [principalPresentationGaugeHomotopy_hom_zero_one,
    principalPresentationGaugeHomotopy_hom_zero_one,
    leftMultiplication_comp, leftMultiplication_comp, ← leftMultiplication_add]
  apply congrArg (leftMultiplication.{u, v} R)
  simp only [add_mul, mul_assoc]
  abel

/-- **Earned homotopy of the ordered composite parameter pairs.**

For $sa=br$, $wb=ct$ and $k,l\in R$, the explicit chain map with
parameters $((t+lb)(r+ka),(w+cl)(s+bk))$ is homotopic to the one with parameters
$(tr,ws)$. The homotopy is the composition of the two individual relative gauges,
with no supplied homotopy of the composite as an assumption.

Source: derived here.
-/
theorem principalPresentation_shifted_composite_homotopy
    (a b c r s t w k l : R) (h : s * a = b * r) (h' : w * b = c * t) :
    Nonempty (Homotopy
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a c
        ((t + l * b) * (r + k * a)) ((w + c * l) * (s + b * k))
        (principalPresentation_comp_condition R a b c
          (r + k * a) (s + b * k) (t + l * b) (w + c * l)
          (principalPresentation_add_condition R a b r s (k * a) (b * k) h
            (principalPresentation_null_condition R a b k))
          (principalPresentation_add_condition R b c t w (l * b) (c * l) h'
            (principalPresentation_null_condition R b c l)))))
      (presentationComplexMap (principalPresentationMorphism R a c (t * r) (w * s)
        (principalPresentation_comp_condition R a b c r s t w h h')))) := by
  refine ⟨?_⟩
  simpa only [presentationComplexMap_comp, principalPresentationMorphism_comp] using
    (principalPresentationGaugeHomotopy.{u, v} R a b r s k h).comp
      (principalPresentationGaugeHomotopy R b c t w l h')

/-- **Composite homotopy agrees with the established scalar gauge.**

For $sa=br$ and $wb=ct$, put $K=tk+ls+lbk$. The chain map with
parameters $(tr+Ka,ws+cK)$ is homotopic to the one with parameters $(tr,ws)$.
The parameter identification uses the existing ordered composition identities,
and the endpoint maps remain the explicit presentation chain maps.

Source: derived here.
-/
theorem principalPresentation_composite_gauge_homotopy
    (a b c r s t w k l : R) (h : s * a = b * r) (h' : w * b = c * t) :
    let K := t * k + l * s + l * b * k
    Nonempty (Homotopy
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a c
        (t * r + K * a) (w * s + c * K)
        (principalPresentation_add_condition R a c (t * r) (w * s) (K * a) (c * K)
          (principalPresentation_comp_condition R a b c r s t w h h')
          (principalPresentation_null_condition R a c K))))
      (presentationComplexMap (principalPresentationMorphism R a c (t * r) (w * s)
        (principalPresentation_comp_condition R a b c r s t w h h')))) := by
  dsimp only
  have H := principalPresentation_shifted_composite_homotopy.{u, v} R a b c r s t w k l h h'
  simpa only [principalPresentation_comp_null_left R a b r s t k l h,
    principalPresentation_comp_null_middle R b c s t w k l h'] using H

end ModuleCat.RegularElement
