/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalHorizontalLowerKernelR1
public import MathlibExt.Algebra.Homology.BoundedTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.ProductTotalWindowDerivedLimitObstruction
public import MathlibExt.CategoryTheory.Limits.Shapes.NativeLimitAdditive

/-!
# Strict original cell support removes the mapped window-image obstruction

Let $M$ be the given integer double complex over $C^{\mathrm{op}}$, with zero
cells below horizontal index $a$ and in negative resolution degree. For an
additive functor $F:C\to\operatorname{ModuleCat}(R)$, let
$M_F=F^{\mathrm{op}}M$ have the same cells and integer differentials after
mapping. Additivity retains the zero cells. Their finite-supported original
diagonals give the actual total of $M_F$ and the canonical finite-total comparison.

The original window-to-leading-image kernel of $M_F$ consequently has zero
ordinary first derived limit. Its canonical connecting map is zero, so the
actual map from compatible window homology to compatible leading images is epic.
The result concerns those original mapped windows and their original maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uR

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {R : Type uR} [Ring R]
  (F : C ⥤ ModuleCat R) [F.Additive]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
  [HasInjectiveResolutions (OrderDual ℕ ⥤ ModuleCat R)]
  [EnoughInjectives (OrderDual ℕ ⥤ ModuleCat R)]
  [HasDerivedCategory (OrderDual ℕ ⥤ ModuleCat R)] [HasDerivedCategory (ModuleCat R)]

local notation "MF" => mappedOriginalBicomplex F M
local notation "hnF" => mappedOriginalBicomplex_negative F M hneg
local notation "hbF" => mappedOriginalBicomplex_below F M a hbelow
local instance originalMappedTotal_exists : MF.HasTotal (.down ℤ) :=
  productTotalHasTotal_of_bounded_support MF hnF a hbF
local instance ordinaryLimit_additive :
    (lim (J := OrderDual ℕ) (C := ModuleCat R)).Additive := nativeLimitFunctor_additive

/-- **The same mapped original image-lift kernel has zero ordinary first derived limit.**
For $F,M,a$ above, the mapped complex $M_F$ retains the explicit zero cells and
its actual total is earned from finite diagonal support. Let
$E_F^p(n)=\ker(H^n(W_F^p)\twoheadrightarrow I_F^p)$ be its native original
image-lift kernel tower. Then
$\operatorname{IsZero}(R^1\!\lim E_F^p(n))$ for every $p,n$.

Source: derived here. -/
lemma mappedOriginalWindowImageLiftKernel_derivedLimOne_isZero_of_strictSupport
    (p : ℕ) (n : ℤ) :
    IsZero (((lim (J := OrderDual ℕ) (C := ModuleCat R)).rightDerived 1).obj
      (productTotalWindowImageLiftKernelFunctor MF hnF p n)) :=
  productTotalOriginalImageLiftKernel_derivedLimOne_isZero_of_horizontalLowerSupport
    MF hnF a hbF p n

/-- **The actual mapped leading-image connecting obstruction is zero.**
For the same $M_F,p,n$, let $I_F^p(n)$ be its original leading-image tower and
$\delta_F^p(n):\lim I_F^p(n)\to R^1\!\lim E_F^p(n)$ its native
connecting map. The proved zero target gives $\delta_F^p(n)=0$.

Source: derived here. -/
lemma mappedOriginalWindowDerivedLimitObstruction_eq_zero_of_strictSupport
    (p : ℕ) (n : ℤ) : productTotalWindowDerivedLimitObstruction MF hnF p n = 0 :=
  (mappedOriginalWindowImageLiftKernel_derivedLimOne_isZero_of_strictSupport
    F M hneg a hbelow p n).eq_of_tgt _ _

/-- **The actual mapped compatible-homology-to-leading-image map is epic.**
For the same original mapped window homology tower $H_F^p(n)$ and image tower
$I_F^p(n)$, their canonical map
$\lim H_F^p(n)\to\lim I_F^p(n)$ is epic. This follows from the exact
native connecting segment and the earned equality $\delta_F^p(n)=0$.

Source: derived here. -/
lemma mappedOriginalWindowCoherentImageLift_epi_of_strictSupport (p : ℕ) (n : ℤ) :
    Epi (productTotalWindowCoherentImageLift MF hnF p n) :=
  (productTotalWindowCoherentImageLift_epi_iff_derivedObstruction_eq_zero MF hnF p n).2
    (mappedOriginalWindowDerivedLimitObstruction_eq_zero_of_strictSupport F M hneg a hbelow p n)

end HomologicalComplex₂
