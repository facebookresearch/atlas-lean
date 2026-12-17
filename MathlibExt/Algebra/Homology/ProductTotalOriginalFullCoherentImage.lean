/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalCountableProductZeroTail
public import MathlibExt.Algebra.Homology.MappedOriginalSupportedTailCoherentImage

/-!
# The original mapped total homology maps onto its actual coherent leading images

The zero-cut tail of the actual original product complex is the kernel of the
empty-prefix map. Its original inclusion is an isomorphism, so it identifies
the same full product total with that original tail.

For the strictly supported original mapped additive-group complex, tail homology
maps epically to the limit of its original leading-image diagram. Transport
through the actual zero-tail isomorphism gives the corresponding epimorphism
from the homology of the same full original mapped total.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uA

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))

/-- **The original zero-cut tail is the same original full total.**

Let C be abelian and M the given integer double complex in C^op with its native total. Assume
M^{j,q}=(M.X j).X q is zero whenever q<0. Put K=Tot(M).unop and use the original
product-coordinate charts supplied by these data. The original zero-cut tail T^0 is the kernel
of the empty-prefix projection of this same K.

For the given $M$ and its actual negative-resolution vanishing, let
$K=\operatorname{Tot}(M)^{\mathrm{unop}}$ and $T^0$ be its native original
zero-cut tail. The original inclusion is the hom of an isomorphism
$T^0\cong K$, computed from the original empty-prefix kernel.

Source: derived here. -/
def productTotalOriginalZeroTailIso :
    (productTotalNativeTailFunctor M hneg).obj (0 : ℤ) ≅ (M.total (.down ℤ)).unop := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  let K := (M.total (.down ℤ)).unop
  let X := productTotalNatFamily M
  let χ := productTotalNatTermIso M hneg
  let b := productTotalNatDiagonal M
  let a := productTotalNatEarlier M
  let hr := productTotalNatDifferential_rows M hneg
  letI : IsIso (kernel.ι (countableProductPrefixProjection K X χ b a hr 0)) :=
    originalCountableProductZeroTail_inclusion_isIso K X χ b a hr
  change kernel (countableProductPrefixProjection K X χ b a hr 0) ≅ K
  exact asIso (kernel.ι (countableProductPrefixProjection K X χ b a hr 0))

/-- **The actual original full-total-to-coherent-leading-image map.**

Let C be abelian and M the given integer double complex in C^op with its native total and zero
cells in negative resolution degree. Put K=Tot(M).unop, fix n in Z, and assume native limits of
the original window-homology and leading-image diagrams at cutoff zero. Write I^0(n) for that
image diagram and e:T^0~=K for the original zero-tail isomorphism.

For $M,n$ above and its actual window homology and image limits at cutoff zero,
the map $H^n(K)\to\lim I^0(n)$ first applies the inverse of the original
zero-tail isomorphism on homology, then the original tail coherent-image map.

Source: derived here. -/
def productTotalOriginalFullCoherentLeadingImage (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg 0 n)]
    [HasLimit (productTotalWindowImageFunctor M hneg 0 n)] :
    (M.total (.down ℤ)).unop.homology n ⟶
      limit (productTotalWindowImageFunctor M hneg 0 n) :=
  homologyMap (productTotalOriginalZeroTailIso M hneg).inv n ≫
    productTotalTailCoherentLeadingImage M hneg 0 n

variable (F : C ⥤ AddCommGrpCat.{uA}) [F.Additive]
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
  [HasInjectiveResolutions (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [EnoughInjectives (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [HasDerivedCategory (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [HasDerivedCategory AddCommGrpCat.{uA}]

local notation "MF" => mappedOriginalBicomplex F M
local notation "hnF" => mappedOriginalBicomplex_negative F M hneg
local notation "hbF" => mappedOriginalBicomplex_below F M a hbelow
local instance originalMappedFullTotal_exists : MF.HasTotal (.down ℤ) :=
  productTotalHasTotal_of_bounded_support MF hnF a hbF

/-- **The original supported mapped full-total coherent-image map is epic.**

Let C be abelian, F:C->AddCommGrpCat additive, and M the original integer double complex over
C^op. Assume M^{j,q}=(M.X j).X q is zero for q<0 and j<a, where a in Z. Put M_F=F^op(M), whose
total is earned from finite diagonal support, and fix n in Z. Assume native injective
resolutions, enough injectives and a derived-category structure on N^op-diagrams of additive
groups, plus a derived-category structure on additive groups. Use the original native window and
leading-image limits.

For the same strictly supported $M$ and additive $F$, let
$K_F=\operatorname{Tot}(F^{\mathrm{op}}M)^{\mathrm{unop}}$ be its actual
full original total. The same original map
$H^n(K_F)\to\lim I_F^0(n)$ is epic in additive groups, by the earned
zero-tail homology isomorphism and original tail coherent-image epimorphism.

Source: derived here. -/
lemma productTotalOriginalMappedFullCoherentLeadingImage_epi_of_strictSupport (n : ℤ) :
    Epi (productTotalOriginalFullCoherentLeadingImage MF hnF n) := by
  letI : Epi (productTotalTailCoherentLeadingImage MF hnF 0 n) :=
    mappedOriginalAdditiveGroupTailCoherentLeadingImage_epi_of_strictSupport
      F M hneg a hbelow 0 n
  change Epi (homologyMap (productTotalOriginalZeroTailIso MF hnF).inv n ≫
    productTotalTailCoherentLeadingImage MF hnF 0 n)
  infer_instance

end HomologicalComplex₂
