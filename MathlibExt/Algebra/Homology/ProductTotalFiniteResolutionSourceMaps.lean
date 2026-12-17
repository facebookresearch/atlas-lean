/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionRecordedAugmentation

/-!
# Original source maps of finite-resolution-width totals

An actual map between the original double complexes acts on their original
product totals by the native total map followed by unop. It preserves the
original augmentation square, and the recorded-resolution quasi-isomorphisms
therefore determine the ordinary homology map of the original inputs. All input
indices remain unbounded; finite resolution width is earned separately for each
original double complex.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M L : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hMneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (hLneg : ∀ p q : ℤ, q < 0 → IsZero ((L.X p).X q))
  (NM NL : ℕ)
  (hMtop : ∀ p q : ℤ, (NM : ℤ) ≤ q → IsZero ((M.X p).X q))
  (hLtop : ∀ p q : ℤ, (NL : ℤ) ≤ q → IsZero ((L.X p).X q))

/-- **Actual original product-total source map.** A map $f:L\to M$ of the
original opposite-category double complexes gives the covariant map
$\operatorname{Tot}(M)^{\mathrm{unop}}\to\operatorname{Tot}(L)^{\mathrm{unop}}$.
Both original totals exist by their own finite resolution support.

Source: derived here. -/
def finiteResolutionProductTotalSourceMap (f : L ⟶ M) :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hMneg NM hMtop
    letI : L.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width L hLneg NL hLtop
    (M.total (.down ℤ)).unop ⟶ (L.total (.down ℤ)).unop := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width M hMneg NM hMtop
  letI : L.HasTotal (.down ℤ) := productTotalHasTotal_of_finite_resolution_width L hLneg NL hLtop
  exact (unopFunctor C (.down ℤ)).map (total.map f (.down ℤ)).op

variable [M.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]
  (A B : ChainComplex Cᵒᵖ ℤ)
  (α : M.flip.X 0 ⟶ A) (β : L.flip.X 0 ⟶ B)
  (wα : M.flip.d 1 0 ≫ α = 0) (wβ : L.flip.d 1 0 ≫ β = 0)
  (f : L ⟶ M) (g : B ⟶ A)
  (hf : (f.flip.f 0) ≫ α = β ≫ g)

/-- **Naturality of the original total augmentation.** The actual original
zero-row augmentation square induces the same square on the original totals.
Equality is proved through the native original total injections, retaining every
integer coordinate and both actual augmentations.

Source: derived here. -/
lemma rowZeroTotalAugmentationToOriginal_naturality :
    total.map f (.down ℤ) ≫ rowZeroTotalAugmentationToOriginal M A α wα =
      rowZeroTotalAugmentationToOriginal L B β wβ ≫ g := by
  ext n
  apply total.hom_ext (K := L) (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa using hpq
    subst p
    rw [← Category.assoc, ιTotal_map, Category.assoc,
      ι_rowZeroTotalAugmentationToOriginal, ι_rowZeroTotalAugmentationToOriginal_assoc]
    exact congrArg (fun h => h.f n) hf
  · rw [← Category.assoc, ιTotal_map, Category.assoc,
      ι_rowZeroTotalAugmentationToOriginal_ne_zero M A α wα p q n hq hpq,
      ι_rowZeroTotalAugmentationToOriginal_ne_zero_assoc L B β wβ p q n hq hpq (g.f n),
      comp_zero, zero_comp]

/-- **The same original coaugmentation square after unop.** Passing the proved
native total augmentation square through the original unop functor retains the
actual covariant input map and original product-total source map.

Source: derived here. -/
lemma rowZeroProductCoaugmentation_naturality :
    (unopFunctor C (.down ℤ)).map
        (rowZeroTotalAugmentationToOriginal M A α wα).op ≫
      (unopFunctor C (.down ℤ)).map (total.map f (.down ℤ)).op =
      (unopFunctor C (.down ℤ)).map g.op ≫
        (unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal L B β wβ).op := by
  have h := congrArg (fun t => (unopFunctor C (.down ℤ)).map t.op)
    (rowZeroTotalAugmentationToOriginal_naturality M L A B α β wα wβ f g hf)
  simpa only [op_comp, Functor.map_comp] using h

/-- **Ordinary homology retains the original input map.** In every integer
degree, the actual original coaugmentation square gives the original input
homology map followed by the actual target coaugmentation map.

Source: derived here. -/
lemma rowZeroProductCoaugmentation_homology_naturality (n : ℤ) :
    homologyMap ((unopFunctor C (.down ℤ)).map
      (rowZeroTotalAugmentationToOriginal M A α wα).op) n ≫
      homologyMap ((unopFunctor C (.down ℤ)).map (total.map f (.down ℤ)).op) n =
      homologyMap ((unopFunctor C (.down ℤ)).map g.op) n ≫
        homologyMap ((unopFunctor C (.down ℤ)).map
          (rowZeroTotalAugmentationToOriginal L B β wβ).op) n := by
  have h := congrArg (fun t => homologyMap t n)
    (rowZeroProductCoaugmentation_naturality M L A B α β wα wβ f g hf)
  simpa only [homologyMap_comp] using h

end HomologicalComplex₂
