/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TotalCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalMappedProductTotalUnit

/-!
# Natural coefficient maps on the actual original bounded product total

Let $F,G:C\to D$ be additive between abelian categories, and let
$\eta:F\to G$ be arbitrary. The original integer double complex $M$ in
$C^{\mathrm{op}}$ is zero below resolution degree zero and below input degree
$b$. These bounds earn the original total and both coefficient totals. Map
$\eta^{\mathrm{op}}$ through the two original complex structures, totalize, and
apply unop. The resulting map of the same bounded cochain totals retains the
canonical finite-diagonal coefficient comparison and its original augmentation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

local notation "JC" => boundedOriginalProductTotalPlus M hneg bound hbelow
local notation "JF" => boundedOriginalProductTotalPlus (mappedOriginalBicomplex F M)
  (mappedOriginalBicomplex_negative F M hneg) bound
  (mappedOriginalBicomplex_below F M bound hbelow)
local notation "JG" => boundedOriginalProductTotalPlus (mappedOriginalBicomplex G M)
  (mappedOriginalBicomplex_negative G M hneg) bound
  (mappedOriginalBicomplex_below G M bound hbelow)
local notation "cF" => boundedOriginalProductTotalCoefficientPlusIso F M hneg bound hbelow
local notation "cG" => boundedOriginalProductTotalCoefficientPlusIso G M hneg bound hbelow

/-- **The actual original mapped-total coefficient.** For an arbitrary additive
coefficient transformation $\eta:F\to G$, totalize its original opposite-cell map
and unop it to obtain $J_F\to J_G$. Here $J_F,J_G$ are the actual original bounded
cochain totals, and their existence is earned from the same support of $M$.

Source: derived here. -/
def boundedOriginalMappedTotalCoefficient (η : F ⟶ G) : JF ⟶ JG := by
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
      (mappedOriginalBicomplex_negative F M hneg) bound
      (mappedOriginalBicomplex_below F M bound hbelow)
  letI : (mappedOriginalBicomplex G M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex G M)
      (mappedOriginalBicomplex_negative G M hneg) bound
      (mappedOriginalBicomplex_below G M bound hbelow)
  exact ⟨(unopFunctor D (.down ℤ)).map
    (total.map (mapCoefficientBicomplexNatTrans G.op F.op η.op M) (.down ℤ)).op⟩

/-- **Naturality of the finite-total coefficient comparison.** Let
$c_F:F(J_C)\cong J_F$ and $c_G:G(J_C)\cong J_G$ be the comparisons computed from
the original supported diagonal sums. The actual coefficient map satisfies
$c_F\gg\operatorname{Tot}(\eta)=\eta_{J_C}\gg c_G$. Only additivity is required.

Source: derived here. -/
lemma boundedOriginalMappedTotalCoefficient_comparison (η : F ⟶ G) :
    cF.hom ≫ boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η =
      η.mapCochainComplexPlus.app JC ≫ cG.hom := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
      (mappedOriginalBicomplex_negative F M hneg) bound
      (mappedOriginalBicomplex_below F M bound hbelow)
  letI : (mappedOriginalBicomplex G M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex G M)
      (mappedOriginalBicomplex_negative G M hneg) bound
      (mappedOriginalBicomplex_below G M bound hbelow)
  have h := totalCoefficientComparison_natTrans G.op F.op (.down ℤ) η.op M
  have h' := congrArg (fun f => (unopFunctor D (.down ℤ)).map f.op) h
  simp only [op_comp, Functor.map_comp] at h'
  apply ObjectProperty.hom_ext
  change cF.hom.hom ≫
    (boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η).hom =
      (η.mapCochainComplexPlus.app JC).hom ≫ cG.hom.hom at h'
  exact h'

/-- **Identity on the same original total.** The actual total map for the
identity coefficient is the identity on $J_F$. This follows by cancellation of
the computed comparison, rather than choosing a different total model.

Source: derived here. -/
lemma boundedOriginalMappedTotalCoefficient_id :
    boundedOriginalMappedTotalCoefficient F F M hneg bound hbelow (𝟙 F) = 𝟙 JF := by
  apply (cancel_epi cF.hom).1
  rw [boundedOriginalMappedTotalCoefficient_comparison]
  simp

/-- **Naturality through the computed inverse comparisons.** The same
coefficient square gives $\operatorname{Tot}(\eta)\gg c_G^{-1}=
 c_F^{-1}\gg\eta_{J_C}$, where every comparison is computed from the original
supported total. This is the form used by the actual native derived-unit chart.

Source: derived here. -/
lemma boundedOriginalMappedTotalCoefficient_comparison_inv (η : F ⟶ G) :
    boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η ≫ cG.inv =
      cF.inv ≫ η.mapCochainComplexPlus.app JC := by
  apply (cancel_epi cF.hom).1
  simp only [← Category.assoc, Iso.hom_inv_id_assoc]
  rw [boundedOriginalMappedTotalCoefficient_comparison]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {H : C ⥤ D} [H.Additive]

/-- **Composition on the same original total.** For $\eta:F\to G$ and
$\theta:G\to H$, the actual total coefficient for $\eta\gg\theta$ is the composite
of the two actual total coefficients, with both original intermediate totals
retained.

Source: derived here. -/
lemma boundedOriginalMappedTotalCoefficient_comp (η : F ⟶ G) (θ : G ⟶ H) :
    boundedOriginalMappedTotalCoefficient F H M hneg bound hbelow (η ≫ θ) =
      boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η ≫
        boundedOriginalMappedTotalCoefficient G H M hneg bound hbelow θ := by
  apply (cancel_epi cF.hom).1
  rw [boundedOriginalMappedTotalCoefficient_comparison]
  change (η.mapCochainComplexPlus.app JC ≫ θ.mapCochainComplexPlus.app JC) ≫
    (boundedOriginalProductTotalCoefficientPlusIso H M hneg bound hbelow).hom = _
  rw [Category.assoc, ← boundedOriginalMappedTotalCoefficient_comparison,
    ← Category.assoc, ← boundedOriginalMappedTotalCoefficient_comparison, Category.assoc]

variable (A : ChainComplex Cᵒᵖ ℤ)
  (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
  (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)
local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "uC" => boundedOriginalProductTotalAugmentation M hneg bound hbelow A hA α w
local notation "uF" => boundedOriginalMappedProductTotalAugmentation F M hneg bound hbelow A hA α w
local notation "uG" => boundedOriginalMappedProductTotalAugmentation G M hneg bound hbelow A hA α w

/-- **Naturality of the original mapped augmentation.** The two augmentations
have the same original input $K=A^{\mathrm{unop}}$. Their actual total coefficient
satisfies $u_F\gg\operatorname{Tot}(\eta)=\eta_K\gg u_G$, by the original coefficient
comparison and native coefficient naturality on the original augmentation.

Source: derived here. -/
lemma boundedOriginalMappedTotalCoefficient_augmentation (η : F ⟶ G) :
    uF ≫ boundedOriginalMappedTotalCoefficient F G M hneg bound hbelow η =
      η.mapCochainComplexPlus.app K ≫ uG := by
  rw [boundedOriginalMappedProductTotalAugmentation_eq,
    boundedOriginalMappedProductTotalAugmentation_eq, Category.assoc,
    boundedOriginalMappedTotalCoefficient_comparison, ← Category.assoc,
    η.mapCochainComplexPlus.naturality uC, Category.assoc]

end HomologicalComplex₂
