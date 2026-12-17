/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.TwoCellZModFour
public import MathlibExt.CategoryTheory.Abelian.Injective.ExactTargetComplexUnits
public import MathlibExt.Algebra.Homology.FaithfulExactTargetReflection
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Actual finite model units and faithful forgetful transport

For the original finite complex over $R=\mathbb Z/4$, every chosen injective
resolution family $P$ gives its actual ordinary model complex. The exact
forgetful functor $U:R\text{-Mod}\to\mathrm{Ab}$ retains the original
complex-unit square. Both ordinary units are genuine complex isomorphisms
because the identity and $U$ preserve finite limits.

The scalar-two map remains nonzero after forgetting, while its homology
maps vanish. Scalar three remains a nonidentity complex automorphism and
acts identically on both homology objects, including the selected-model
complex. These controls use the actual finite complex and its actual units.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.InjectiveResolution.Selected

namespace HomologicalComplex.TwoCell.ZModFour

abbrev forgetful : ModuleCat.{0} R ⥤ AddCommGrpCat.{0} :=
  forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}

variable (P : ∀ X : ModuleCat.{0} R, InjectiveResolution X)

/-- **The original finite selected-model unit.** Its components are the
mapped augmentation-to-cycles maps and the original homology projections of
$P_M$. The source is the original two-cell complex.

Source: derived here.
-/
def finiteModelUnit : complex ⟶ ordinaryModelComplex P (𝟭 _) shape 0 complex :=
  ordinaryComplexUnit P (𝟭 _) shape complex

/-- **The actual complex-level ordinary model chart.** The identity functor
preserves finite limits, so the original unit of the finite complex is a
complex isomorphism for every actual selected family $P$.

Source: derived here.
-/
def finiteModelIso : complex ≅ ordinaryModelComplex P (𝟭 _) shape 0 complex :=
  ordinaryComplexLeftExactIso P (𝟭 _) shape complex

@[simp] lemma finiteModelIso_hom : (finiteModelIso P).hom = finiteModelUnit P := rfl

/-- **The forgotten original finite model unit.** Apply the exact forgetful
functor to the original complex and use its actual ordinary model unit.

Source: derived here.
-/
def finiteForgetfulModelUnit : (forgetful.mapHomologicalComplex shape).obj complex ⟶
    ordinaryModelComplex P forgetful shape 0 complex :=
  ordinaryComplexUnit P forgetful shape complex

/-- **The original forgetful unit square.** The actual canonical target chart
carries the forgotten-family unit to the forgetful image of the original
complex unit, with both original component values retained.

Source: derived here.
-/
lemma finiteForgetfulUnit_square :
    finiteForgetfulModelUnit P ≫
        (ordinaryComplexTargetIso P (𝟭 _) shape forgetful 0 complex).hom =
      (forgetful.mapHomologicalComplex shape).map (finiteModelUnit P) :=
  ordinaryComplexUnit_exactTarget P (𝟭 _) shape forgetful complex

/-- **The original finite forgetful model chart.** Exact forgetful transport
also gives an actual isomorphism of the forgotten finite complex with its
ordinary selected-model complex.

Source: derived here.
-/
def finiteForgetfulModelIso : (forgetful.mapHomologicalComplex shape).obj complex ≅
    ordinaryModelComplex P forgetful shape 0 complex :=
  ordinaryComplexLeftExactIso P forgetful shape complex

@[simp] lemma finiteForgetfulModelIso_hom :
    (finiteForgetfulModelIso P).hom = finiteForgetfulModelUnit P := rfl

/-- **The actual finite model action.** Apply the selected ordinary model
functor to the original scalar chain map.

Source: derived here.
-/
def finiteModelAction (r : R) : ordinaryModelComplex P (𝟭 _) shape 0 complex ⟶
    ordinaryModelComplex P (𝟭 _) shape 0 complex :=
  ((cohomologyModels P (𝟭 _) 0).mapHomologicalComplex shape).map (action r)

/-- **Original scalar conjugation through the actual complex unit.** The
model action is earned from the original scalar map and equals its conjugate
through the actual unit; it is not supplied as a comparison premise.

Source: derived here.
-/
lemma finiteModelAction_conjugation (r : R) :
    finiteModelAction P r = (finiteModelIso P).inv ≫ action r ≫ (finiteModelIso P).hom := by
  have h := ordinaryComplexUnit_naturality P (𝟭 _) shape (action r)
  change action r ≫ (finiteModelIso P).hom =
    (finiteModelIso P).hom ≫ finiteModelAction P r at h
  apply (cancel_epi (finiteModelIso P).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact h.symm

/-- **The scalar-two action on model homology is zero.** Naturality through
an actual complex isomorphism transports the original scalar-two vanishing.

Source: derived here.
-/
lemma finiteModel_homology_two (i : Fin 2) : homologyMap (finiteModelAction P 2) i = 0 := by
  rw [finiteModelAction_conjugation, homologyMap_comp, homologyMap_comp, homology_two,
    zero_comp, comp_zero]

/-- **The scalar-three action on model homology is the identity.** The
actual inverse and forward unit maps cancel after transporting the original
identity action.

Source: derived here.
-/
lemma finiteModel_homology_three (i : Fin 2) : homologyMap (finiteModelAction P 3) i = 𝟙 _ := by
  rw [finiteModelAction_conjugation, homologyMap_comp, homologyMap_comp, homology_three,
    id_comp, ← homologyMap_comp, Iso.inv_hom_id, homologyMap_id]

/-- **Faithful forgetful transport retains the nonzero chain map.** The
original scalar-two chain map stays nonzero after forgetting the scalar action.

Source: derived here.
-/
lemma forgetful_action_two_ne_zero :
    (forgetful.mapHomologicalComplex shape).map (action 2) ≠ 0 := by
  intro h
  apply action_two_ne_zero
  apply (forgetful.mapHomologicalComplex shape).map_injective
  simpa using h

/-- **Exact forgetful transport retains the vanishing homology action.** The
canonical homology comparison reads the scalar-two map on the actual forgotten
finite complex as zero.

Source: derived here.
-/
lemma forgetful_homology_two (i : Fin 2) :
    homologyMap ((forgetful.mapHomologicalComplex shape).map (action 2)) i = 0 := by
  apply (cancel_mono (forgetful.mapHomologicalComplexHomologyIso shape i).hom.app complex).1
  simpa [homology_two] using
    forgetful.mapHomologicalComplexHomologyIso_hom_naturality shape i (action 2)

/-- **Exact forgetful transport retains the identity homology action.** The
original scalar-three map is still homologically the identity after forgetting.

Source: derived here.
-/
lemma forgetful_homology_three (i : Fin 2) :
    homologyMap ((forgetful.mapHomologicalComplex shape).map (action 3)) i = 𝟙 _ := by
  apply (cancel_mono (forgetful.mapHomologicalComplexHomologyIso shape i).hom.app complex).1
  simpa [homology_three] using
    forgetful.mapHomologicalComplexHomologyIso_hom_naturality shape i (action 3)

example : (finiteModelIso P).hom = finiteModelUnit P := finiteModelIso_hom P
example : (finiteForgetfulModelIso P).hom = finiteForgetfulModelUnit P :=
  finiteForgetfulModelIso_hom P
example : homologyMap (finiteModelAction P 2) 0 = 0 := finiteModel_homology_two P 0
example : homologyMap (finiteModelAction P 2) 1 = 0 := finiteModel_homology_two P 1
example : homologyMap (finiteModelAction P 3) 0 = 𝟙 _ := finiteModel_homology_three P 0
example : homologyMap (finiteModelAction P 3) 1 = 𝟙 _ := finiteModel_homology_three P 1
example : (forgetful.mapHomologicalComplex shape).map (action 2) ≠ 0 :=
  forgetful_action_two_ne_zero
example : homologyMap ((forgetful.mapHomologicalComplex shape).map (action 2)) 0 = 0 :=
  forgetful_homology_two 0
example : homologyMap ((forgetful.mapHomologicalComplex shape).map (action 3)) 1 = 𝟙 _ :=
  forgetful_homology_three 1

end HomologicalComplex.TwoCell.ZModFour
