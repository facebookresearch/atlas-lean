/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Identity and composition on homotopy categories

For additive functors between preadditive categories, passage to homotopy classes retains the
identity and composition comparisons on complexes. For every complex $K$, the comparison
$\overline G\,\overline F(qK)\cong\overline{GF}(qK)$ is the homotopy class of the corresponding
complex comparison. The identity comparison and its inverse are likewise the classes of the
identity comparisons on complexes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v' u'' v'' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]
variable {ι : Type w} (c : ComplexShape ι)

/-- Let $F:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal E$ be additive functors between
preadditive categories, and let $q$ denote passage to homotopy classes. On the class of a
complex $K$, the comparison $\overline G\,\overline F\cong\overline{GF}$ is $q(\mu_K)$, where
$\mu_K:G(F(K))\cong(GF)(K)$ is componentwise complex comparison.

Source: derived here.
-/
theorem mapHomotopyCategoryCompIso_original_hom (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (K : HomologicalComplex C c) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).hom.app
        ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient E c).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K) := rfl

/-- For a preadditive category $\mathcal C$ and a fixed complex shape, let $\overline{\mathrm{Id}}$
be the homotopy-category functor induced by the identity coefficient functor. It has an identity
comparison $\iota:\overline{\mathrm{Id}}\cong\mathrm{Id}$.

Source: derived here.
-/
def mapHomotopyCategoryIdIso : (𝟭 C).mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory C c) :=
  CategoryTheory.Quotient.natIsoLift _
    ((𝟭 C).mapHomotopyCategoryFactors c ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C c)
        (HomotopyCategory.quotient C c) ≪≫
      Functor.leftUnitor (HomotopyCategory.quotient C c) ≪≫
      (Functor.rightUnitor (HomotopyCategory.quotient C c)).symm)

/-- For a complex $K$ in a preadditive category, let $q$ denote passage to homotopy classes and
$\eta_K:\mathrm{Id}_*(K)\cong K$ componentwise identity comparison. The induced
homotopy-category identity comparison $\iota:\overline{\mathrm{Id}}\cong\mathrm{Id}$ satisfies
$\iota_{qK}=q(\eta_K)$.

Source: derived here.
-/
theorem mapHomotopyCategoryIdIso_original_hom (K : HomologicalComplex C c) :
    (mapHomotopyCategoryIdIso c).hom.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map
        ((Functor.mapHomologicalComplexIdIso C c).hom.app K) := by
  simp only [mapHomotopyCategoryIdIso, CategoryTheory.Quotient.natIsoLift,
    CategoryTheory.Quotient.natTransLift, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapHomotopyCategoryFactors_hom_app, Functor.isoWhiskerRight, whiskerRight,
    Functor.leftUnitor, Functor.rightUnitor, Category.id_comp, Category.comp_id]

/-- For a complex $K$ in a preadditive category, let $q$ denote passage to homotopy classes,
$\eta_K:\mathrm{Id}_*(K)\cong K$ complex identity comparison, and
$\iota:\overline{\mathrm{Id}}\cong\mathrm{Id}$ its homotopy-category comparison. Their inverses
satisfy $\iota_{qK}^{-1}=q(\eta_K^{-1})$.

Source: derived here.
-/
theorem mapHomotopyCategoryIdIso_original_inv (K : HomologicalComplex C c) :
    (mapHomotopyCategoryIdIso c).inv.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map
        ((Functor.mapHomologicalComplexIdIso C c).inv.app K) := by
  apply (cancel_epi ((mapHomotopyCategoryIdIso c).hom.app
    ((HomotopyCategory.quotient C c).obj K))).1
  calc
    (mapHomotopyCategoryIdIso c).hom.app ((HomotopyCategory.quotient C c).obj K) ≫
        (mapHomotopyCategoryIdIso c).inv.app ((HomotopyCategory.quotient C c).obj K) = 𝟙 _ :=
      ((mapHomotopyCategoryIdIso c).app ((HomotopyCategory.quotient C c).obj K)).hom_inv_id
    _ = (HomotopyCategory.quotient C c).map
          ((Functor.mapHomologicalComplexIdIso C c).hom.app K) ≫
        (HomotopyCategory.quotient C c).map
          ((Functor.mapHomologicalComplexIdIso C c).inv.app K) := by
      rw [← (HomotopyCategory.quotient C c).map_comp,
        ((Functor.mapHomologicalComplexIdIso C c).app K).hom_inv_id,
        (HomotopyCategory.quotient C c).map_id]
    _ = (mapHomotopyCategoryIdIso c).hom.app ((HomotopyCategory.quotient C c).obj K) ≫
        (HomotopyCategory.quotient C c).map
          ((Functor.mapHomologicalComplexIdIso C c).inv.app K) := by
      rw [mapHomotopyCategoryIdIso_original_hom]

end CategoryTheory.Functor
