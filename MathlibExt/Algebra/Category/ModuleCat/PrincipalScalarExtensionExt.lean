/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalScalarExtensionUnit

/-!
**Positive Yoneda classes under nonflat scalar extension.**

Let $f:R\to S$, let $a$ and $f(a)$ be left regular, and let $M$ be a right $R$-module.
The coefficient unit $j_M:M\to U_fE_f(M)$ and the principal change-of-rings
isomorphism define $\beta_a:\operatorname{Ext}^1_R(R/aR,M)\to
\operatorname{Ext}^1_S(S/f(a)S,E_f(M))$.
The positive principal Yoneda class of $m$ maps to the class of $m\otimes1$.

This construction uses the regular principal presentations on both rings.
It does not assert that scalar extension is exact on all short exact sequences.
Coefficient and presentation naturality retain the contravariant source order.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)
  (M : ModuleCat.{max uR uS v} Rᵐᵒᵖ)

/-- **Principal first Ext scalar-extension map.**

Let $f:R\to S$, $a,f(a)$ be left regular, and $M$ be a right $R$-module.
Postcomposition with $j_M(m)=m\otimes1$ followed by the inverse principal
restriction comparison defines $\beta_a:\operatorname{Ext}^1_R(R/aR,M)\to
\operatorname{Ext}^1_S(S/f(a)S,E_f(M))$.

Source: derived here.
-/
def principalScalarExtensionExtOneMap (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    AddCommGrpCat.of (Ext.{max uR uS v} (quotient.{uR, max uR uS v} R a) M 1) ⟶
      AddCommGrpCat.of (Ext.{max uR uS v} (quotient.{uS, max uR uS v} S (f a))
        ((principalScalarExtension.{uR, uS, v} R S f).obj M) 1) := by
  letI := quotientExtOneChangeOfRings_isIso f
    ((principalScalarExtension.{uR, uS, v} R S f).obj M) a ha hfa
  exact quotientExtOneCoefficientMap R M a (principalScalarExtensionUnit R S f M) ≫
    inv (quotientExtOneChangeOfRings f
      ((principalScalarExtension.{uR, uS, v} R S f).obj M) a)

/-- **Restriction reader of principal Ext scalar extension.**

For $f:R\to S$, left-regular $a,f(a)$ and a right $R$-module $M$,
restriction of $\beta_a$ is the coefficient map induced by
$j_M:M\to U_fE_f(M)$, $m\mapsto m\otimes1$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionExtOneMap_comp_change (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    principalScalarExtensionExtOneMap R S f M a ha hfa ≫
        quotientExtOneChangeOfRings f ((principalScalarExtension R S f).obj M) a =
      quotientExtOneCoefficientMap R M a (principalScalarExtensionUnit R S f M) := by
  letI := quotientExtOneChangeOfRings_isIso f ((principalScalarExtension R S f).obj M) a ha hfa
  simp only [principalScalarExtensionExtOneMap, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- **Positive principal Yoneda class formula.**

For $f:R\to S$, left-regular $a,f(a)$ and $m$ in a right $R$-module $M$,
$\beta_a$ sends the positive pushout class $\xi_m\in\operatorname{Ext}^1_R(R/aR,M)$
to $\xi_{m\otimes1}\in\operatorname{Ext}^1_S(S/f(a)S,E_f(M))$.

Source: derived here.
-/
theorem principalScalarExtensionExtOneMap_class (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (m : M) :
    principalScalarExtensionExtOneMap R S f M a ha hfa (quotientExtOneClass R M a ha m) =
      quotientExtOneClass S ((principalScalarExtension R S f).obj M) (f a) hfa
        ((principalScalarExtensionUnit R S f M).hom m) := by
  letI := quotientExtOneChangeOfRings_isIso f ((principalScalarExtension R S f).obj M) a ha hfa
  change inv (quotientExtOneChangeOfRings f ((principalScalarExtension R S f).obj M) a)
      (quotientExtOneCoefficientMap R M a (principalScalarExtensionUnit R S f M)
        (quotientExtOneClass R M a ha m)) = _
  rw [quotientExtOneClass_coefficient, ← quotientExtOneChangeOfRings_class f
    ((principalScalarExtension R S f).obj M) a ha hfa]
  exact ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (quotientExtOneChangeOfRings f
      ((principalScalarExtension R S f).obj M) a)) _

/-- **Coefficient naturality of principal Ext scalar extension.**

For $f:R\to S$, left-regular $a,f(a)$ and a right $R$-linear map $g:M\to M'$,
the maps $\beta_a$ commute with postcomposition by $g$ and $E_f(g)$.
The coefficient unit is $j_M(m)=m\otimes1$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionExtOneMap_coefficient (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) {M' : ModuleCat.{max uR uS v} Rᵐᵒᵖ} (g : M ⟶ M') :
    quotientExtOneCoefficientMap R M a g ≫
        principalScalarExtensionExtOneMap R S f M' a ha hfa =
      principalScalarExtensionExtOneMap R S f M a ha hfa ≫
        quotientExtOneCoefficientMap S ((principalScalarExtension R S f).obj M) (f a)
          ((principalScalarExtension R S f).map g) := by
  letI := quotientExtOneChangeOfRings_isIso f ((principalScalarExtension R S f).obj M') a ha hfa
  apply (cancel_mono (quotientExtOneChangeOfRings f
    ((principalScalarExtension R S f).obj M') a)).1
  calc
    _ = quotientExtOneCoefficientMap R M a
        (g ≫ principalScalarExtensionUnit R S f M') := by
      rw [Category.assoc, principalScalarExtensionExtOneMap_comp_change,
        quotientExtOneCoefficientMap_comp]
    _ = quotientExtOneCoefficientMap R M a
        (principalScalarExtensionUnit R S f M ≫
          (ModuleCat.restrictScalars f.op).map ((principalScalarExtension R S f).map g)) := by
      rw [principalScalarExtensionUnit_naturality]
    _ = _ := by
      rw [Category.assoc, quotientExtOneChangeOfRings_coefficient f
        ((principalScalarExtension R S f).obj M) a ha hfa,
        ← Category.assoc, principalScalarExtensionExtOneMap_comp_change,
        quotientExtOneCoefficientMap_comp]

/-- **Presentation naturality of principal Ext scalar extension.**

For $f:R\to S$, left-regular $a,b,f(a),f(b)$ and $sa=br$, let
$q_{r,s}([x])=[sx]$ and $q_{f(r),f(s)}([y])=[f(s)y]$.
The maps $\beta_a,\beta_b$ commute with their contravariant first Ext pullbacks.
On positive class coefficients the pullbacks are $m\mapsto mr$ and $z\mapsto zf(r)$.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionExtOneMap_presentation (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (hfa : IsLeftRegular (f a)) (hfb : IsLeftRegular (f b)) :
    quotientExtOnePullback R M a b r s h.symm ≫
        principalScalarExtensionExtOneMap R S f M a ha hfa =
      principalScalarExtensionExtOneMap R S f M b hb hfb ≫
        quotientExtOnePullback S ((principalScalarExtension R S f).obj M)
          (f a) (f b) (f r) (f s)
          (scalarExtensionPresentation_condition R S f a b r s h).symm := by
  letI := quotientExtOneChangeOfRings_isIso f ((principalScalarExtension R S f).obj M) a ha hfa
  apply (cancel_mono (quotientExtOneChangeOfRings f
    ((principalScalarExtension R S f).obj M) a)).1
  calc
    _ = quotientExtOnePullback R M a b r s h.symm ≫
        quotientExtOneCoefficientMap R M a (principalScalarExtensionUnit R S f M) := by
      rw [Category.assoc, principalScalarExtensionExtOneMap_comp_change]
    _ = quotientExtOneCoefficientMap R M b (principalScalarExtensionUnit R S f M) ≫
        quotientExtOnePullback R (restrictedRightCoefficient f
          ((principalScalarExtension R S f).obj M)) a b r s h.symm :=
      (quotientExtOnePullback_coefficient R M a b r s h.symm
        (principalScalarExtensionUnit R S f M)).symm
    _ = _ := by
      rw [Category.assoc, quotientExtOneChangeOfRings_presentation f
        ((principalScalarExtension R S f).obj M) a b r s h.symm ha hb hfa hfb,
        ← Category.assoc, principalScalarExtensionExtOneMap_comp_change]

end ModuleCat.RegularElement
