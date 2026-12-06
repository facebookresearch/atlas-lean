/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.Embedding.ExtendFunctorMapCoherence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A noninvertible integer coefficient map through extension by zero

The actual forgetful functor from integer modules to abelian groups has
the coefficient transformation given by multiplication by two. Its
component at the integer module is not surjective: one has no preimage.
Nevertheless the coefficient transformation commutes with the extension
comparison for the integer singleton complex. The off-image ambient
degree one is an actual zero object.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ExtendFunctorMapCoherenceTests

noncomputable section

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.down ℕ
private abbrev c' := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingDownNat
private abbrev K : ChainComplex C ℕ := (HomologicalComplex.single C c 0).obj V
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat
private abbrev η : F ⟶ F := (ModuleCat.smulNatTrans ℤ (2 : ℤ)).asHom

private lemma coefficient_unit_two : (η.app V).hom (1 : ℤ) = 2 := by
  change (2 : ℤ) • (1 : ℤ) = 2
  norm_num

private lemma coefficient_not_surjective : ¬ Function.Surjective (η.app V).hom := by
  intro hs
  obtain ⟨x, hx⟩ := hs (1 : ℤ)
  change (2 : ℤ) • x = 1 at hx
  norm_num [smul_eq_mul] at hx
  omega

private lemma off_image_zero :
    IsZero ((((F.mapHomologicalComplex c).obj K).extend e).X (1 : ℤ)) := by
  exact ((F.mapHomologicalComplex c).obj K).isZero_extend_X e 1 (by
    intro n hn
    change -(n : ℤ) = 1 at hn
    omega)

example :
    (η.app V).hom (1 : ℤ) = 2 ∧ ¬ Function.Surjective (η.app V).hom ∧
    (extendMap ((η.mapHomologicalComplex c).app K) e ≫ ((F.mapHomologicalComplexExtendIso e).app K).hom =
      ((F.mapHomologicalComplexExtendIso e).app K).hom ≫ (η.mapHomologicalComplex c').app (K.extend e)) ∧
    IsZero ((((F.mapHomologicalComplex c).obj K).extend e).X (1 : ℤ)) := by
  exact ⟨coefficient_unit_two, coefficient_not_surjective,
    CategoryTheory.Functor.mapHomologicalComplexExtendIso_coefficient_naturality F F e K η, off_image_zero⟩

#print axioms CategoryTheory.Functor.mapHomologicalComplexExtendIso_coefficient_naturality
#print axioms CategoryTheory.Functor.mapHomologicalComplexExtendIso_identity
#print axioms CategoryTheory.Functor.mapHomologicalComplexExtendIso_comp

end

end ExtendFunctorMapCoherenceTests
