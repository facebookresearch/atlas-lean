/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationNullHomotopy
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationFibres

/-!
**Full homotopy fibres of principal presentation chain maps.**

For a ring $R$, the presentation of $R/aR$ has differential $\lambda_a$.
A pair $(r,s)$ with $sa=br$ induces the chain map with components
$\lambda_s$ in degree zero and $\lambda_r$ in degree one.
Two such maps are homotopic exactly when their parameter difference is $(ka,bk)$.

This condition is stronger than equality of quotient maps for a zero-divisor target.
If $b$ is left regular, equality of the quotient maps is equivalent to homotopy
of these explicit presentation maps. No regularity of $a$ is needed for that equivalence.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution HomologicalComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Difference of principal presentation chain maps.**

For $a,b,r,s,r',s'\in R$ with $sa=br$ and $s'a=br'$, the difference
of the primed and unprimed presentation chain maps has parameters $(r'-r,s'-s)$.
The quotient components need no separate identification for this two-term chain equality.

Source: derived here.
-/
theorem principalPresentationChainMap_sub (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    presentationComplexMap (principalPresentationMorphism.{u, v} R a b (r' - r) (s' - s)
        (by rw [sub_mul, mul_sub, h', h])) =
      presentationComplexMap (principalPresentationMorphism R a b r' s' h') -
        presentationComplexMap (principalPresentationMorphism R a b r s h) := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => exact leftMultiplication_sub R s' s
  | succ n =>
    cases n with
    | zero => exact leftMultiplication_sub R r' r
    | succ n =>
      change (0 : (0 : ModuleCat.{max u v} Rᵐᵒᵖ) ⟶ 0) = 0 - 0
      exact (sub_self _).symm

/-- **Complete relative homotopy criterion.**

For $a,b,r,s,r',s'\in R$ with $sa=br$ and $s'a=br'$, the primed
principal presentation chain map is homotopic to the unprimed map exactly when
$r'=r+ka$ and $s'=s+bk$ for some $k\in R$.
The condition is valid for arbitrary rings and does not assume either scalar regular.

Source: derived here.
-/
theorem principalPresentation_homotopy_iff (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    Nonempty (Homotopy
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a b r' s' h'))
      (presentationComplexMap (principalPresentationMorphism R a b r s h))) ↔
      ∃ k : R, r' = r + k * a ∧ s' = s + b * k := by
  have hd := principalPresentationChainMap_sub.{u, v} R a b r s r' s' h h'
  have he : Nonempty (Homotopy
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a b r' s' h'))
      (presentationComplexMap (principalPresentationMorphism R a b r s h))) ↔
      Nonempty (Homotopy
        (presentationComplexMap (principalPresentationMorphism R a b (r' - r) (s' - s)
          (by rw [sub_mul, mul_sub, h', h]))) 0) := by
    constructor
    · rintro ⟨H⟩
      exact ⟨hd.symm ▸ Homotopy.equivSubZero H⟩
    · rintro ⟨H⟩
      exact ⟨Homotopy.equivSubZero.symm (hd ▸ H)⟩
  rw [he, principalPresentation_nullHomotopy_iff]
  constructor
  · rintro ⟨k, hr, hs⟩
    refine ⟨k, ?_, ?_⟩
    · exact (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)
    · exact (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)
  · rintro ⟨k, hr, hs⟩
    refine ⟨k, ?_, ?_⟩
    · rw [hr, add_sub_cancel_left]
    · rw [hs, add_sub_cancel_left]

/-- **Explicit homotopy of a boundary shift.**

For $sa=br$ and $k\in R$, the presentation map with parameters
$(r+ka,s+bk)$ is homotopic to the map with parameters $(r,s)$.
The positive homotopy is obtained from the sole component $\lambda_k$ by the
homotopy equivalence between a difference and zero.

Source: derived here.
-/
def principalPresentationGaugeHomotopy (a b r s k : R) (h : s * a = b * r) :
    Homotopy
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a b
        (r + k * a) (s + b * k)
        (principalPresentation_add_condition R a b r s (k * a) (b * k) h
          (principalPresentation_null_condition R a b k))))
      (presentationComplexMap (principalPresentationMorphism R a b r s h)) := by
  let hs := principalPresentation_add_condition R a b r s (k * a) (b * k) h
    (principalPresentation_null_condition R a b k)
  have e : presentationComplexMap (principalPresentationMorphism.{u, v} R a b
        (r + k * a) (s + b * k) hs) -
      presentationComplexMap (principalPresentationMorphism R a b r s h) =
      presentationComplexMap (principalPresentationMorphism R a b (k * a) (b * k)
        (principalPresentation_null_condition R a b k)) := by
    rw [← principalPresentationChainMap_sub R a b r s (r + k * a) (s + b * k) h hs]
    simp only [add_sub_cancel_left]
  exact Homotopy.equivSubZero.symm
    ((Homotopy.ofEq e).trans (principalPresentationNullHomotopy R a b k))

/-- **Degree-zero gauge component of a shifted presentation map.**

For $sa=br$ and a shift $(ka,bk)$, the explicit relative homotopy
has $H_{0,1}=\lambda_k$. The equality-of-chain-map step contributes the zero homotopy.

Source: derived here.
-/
theorem principalPresentationGaugeHomotopy_hom_zero_one (a b r s k : R)
    (h : s * a = b * r) :
    (principalPresentationGaugeHomotopy.{u, v} R a b r s k h).hom 0 1 =
      leftMultiplication.{u, v} R k := by
  change (0 : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R) +
    leftMultiplication R k = leftMultiplication R k
  exact zero_add _

/-- **Quotient equality is precisely homotopy for a regular target.**

For $sa=br$, $s'a=br'$ and left-regular $b\in R$, the quotient maps
$q_{r,s},q_{r',s'}:R/aR\to R/bR$, $[x]\mapsto[sx]$ and $[x]\mapsto[s'x]$,
are equal exactly when the explicit primed and unprimed presentation chain maps are homotopic.
Regularity of $a$ is not required.

Source: derived here.
-/
theorem principalQuotientMap_eq_iff_presentation_homotopy (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') (hb : IsLeftRegular b) :
    principalQuotientMap.{u, v} R a b r s h = principalQuotientMap R a b r' s' h' ↔
      Nonempty (Homotopy
        (presentationComplexMap (principalPresentationMorphism R a b r' s' h'))
        (presentationComplexMap (principalPresentationMorphism R a b r s h))) := by
  rw [principalQuotientMap_eq_iff_null_parameters R a b r s r' s' h h' hb,
    principalPresentation_homotopy_iff]

end ModuleCat.RegularElement
