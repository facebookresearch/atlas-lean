/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalSupportedTailHomologyLimit
public import MathlibExt.Algebra.Homology.MappedOriginalAdditiveGroupWindowObstructionStrictSupport

/-!
# Original supported mapped tail homology surjects onto compatible leading images

For the original strictly supported double complex $M$ and additive coefficient
functor $F:C\to\operatorname{AddCommGrpCat}$, form the same mapped complex
$M_F$. Its original tail homology is the native limit of its original finite-window
homology. Its canonical compatible-window-to-leading-image map is epic, because
the actual mapped kernel first-limit obstruction vanishes.

Their actual composite is the original coherent leading-image map from tail
homology. It is therefore epic in additive groups. The result refers to the
original tail, windows and image diagram; no spectral infinity object is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uA

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (F : C ⥤ AddCommGrpCat.{uA}) [F.Additive]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
  [HasInjectiveResolutions (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [EnoughInjectives (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [HasDerivedCategory (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [HasDerivedCategory AddCommGrpCat.{uA}]

local notation "MF" => mappedOriginalBicomplex F M
local notation "hnF" => mappedOriginalBicomplex_negative F M hneg
local notation "hbF" => mappedOriginalBicomplex_below F M a hbelow
local instance originalMappedTotal_exists : MF.HasTotal (.down ℤ) :=
  productTotalHasTotal_of_bounded_support MF hnF a hbF

/-- **The actual supported mapped tail-to-compatible-leading-image map is epic.**

Let C be abelian, F:C->AddCommGrpCat additive, and M the given integer double complex over C^op.
Write M^{j,q}=(M.X j).X q and assume these cells are zero for q<0 and j<a. Put M_F=F^op(M); its
actual total exists by finite diagonal support. Fix p in N and n in Z. Assume native injective
resolutions, enough injectives and a derived-category structure for N^op-diagrams in additive
groups, and a derived-category structure for additive groups. The original window and image
limits are the native additive-group limits.

For the same $F,M,a,p,n$, let $T_F^p$ be the original mapped tail and $I_F^p(n)$
the native original leading-image diagram. Its original comparison satisfies
$\operatorname{Epi}(H^n(T_F^p)\to\lim I_F^p(n))$. The map is exactly
the original tail-to-window homology comparison followed by the actual
window-to-image limit map. The first factor is an earned isomorphism and the
second an earned epimorphism.

Source: derived here. -/
lemma mappedOriginalAdditiveGroupTailCoherentLeadingImage_epi_of_strictSupport
    (p : ℕ) (n : ℤ) : Epi (productTotalTailCoherentLeadingImage MF hnF p n) := by
  letI : IsIso (productTotalTailWindowHomologyComparison MF hnF p n) :=
    productTotalOriginalTailWindowHomologyComparison_isIso_of_horizontalLowerSupport
      MF hnF a hbF p n
  letI : Epi (productTotalWindowCoherentImageLift MF hnF p n) :=
    mappedOriginalAdditiveGroupCoherentImageLift_epi_of_strictSupport
      F M hneg a hbelow p n
  change Epi (productTotalTailWindowHomologyComparison MF hnF p n ≫
    productTotalWindowCoherentImageLift MF hnF p n)
  infer_instance

end HomologicalComplex₂
