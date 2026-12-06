/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiberCoefficient
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A full coefficient/cofiber extension square on a nonzero split row

An infinite nonnegative rational complex has first differential the identity.
Its split inclusion into the direct sum with a degree-zero rational module
has a nonzero source map and a quotient coordinate with readout one.
Forgetting the linear structure and extending by degree negation gives
the same actual cofiber comparison along the two coefficient/extension
paths. All isomorphisms in the square are the constructed native comparisons.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace ExtendHomotopyCofiberCoefficientTests

noncomputable section

private abbrev C := ModuleCat.{0} ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.down ℕ
private abbrev c' := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingDownNat
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat

private def K : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => V)
    (fun n => if n = 0 then 𝟙 V else 0)
    (fun n => by
      change (if n + 1 = 0 then 𝟙 V else 0) ≫
        (if n = 0 then 𝟙 V else 0) = 0
      rw [if_neg (by omega), zero_comp])

private def M : ChainComplex C ℕ := (ChainComplex.single₀ C).obj V
private def S : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (biprod.inl : K ⟶ K ⊞ M)
    (biprod.snd : K ⊞ M ⟶ M) (by simp)

private def predecessor : ∀ j : ℤ, ∃ i, c'.Rel i j :=
  fun j => ⟨j - 1, by simp⟩

private lemma first_differential_value : (K.d 1 0).hom (1 : ℚ) = 1 := by
  simp only [K, ChainComplex.of_d]
  rfl

private lemma quotient_coordinate :
    ((biprod.inr : M ⟶ K ⊞ M)).f 0 ≫ S.g.f 0 = 𝟙 V := by
  change (((biprod.inr : M ⟶ K ⊞ M) ≫ (biprod.snd : K ⊞ M ⟶ M)).f 0) = 𝟙 V
  simp only [biprod.inr_snd, id_f]
  rfl

private lemma source_map_nonzero : S.f.f 0 ≠ 0 := by
  intro hz
  let p : S.X₂.X 0 ⟶ V := ((biprod.fst : K ⊞ M ⟶ K)).f 0
  have hi : S.f.f 0 ≫ p = 𝟙 V := by
    change (((biprod.inl : K ⟶ K ⊞ M) ≫ (biprod.fst : K ⊞ M ⟶ K)).f 0) = 𝟙 V
    simp only [biprod.inl_fst, id_f]
    rfl
  rw [hz, zero_comp] at hi
  have h1 := ConcreteCategory.congr_hom hi (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

example :
    (K.d 1 0).hom (1 : ℚ) = 1 ∧ S.f.f 0 ≠ 0 ∧
    (((biprod.inr : M ⟶ K ⊞ M)).f 0 ≫ S.g.f 0).hom (1 : ℚ) = 1 ∧
    (mapArrowHom
        (HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map S.f) e)
        ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap S.f e)) predecessor
        (coefficientExtensionArrowIso S.f F e).hom ≫
        (mapHomologicalComplexObjIso (HomologicalComplex.extendMap S.f e) F).inv ≫
        (F.mapHomologicalComplex c').map ((extendIso S.f e).hom) =
      (extendIso ((F.mapHomologicalComplex c).map S.f) e).hom ≫
        HomologicalComplex.extendMap ((mapHomologicalComplexObjIso S.f F).inv) e ≫
        ((F.mapHomologicalComplexExtendIso e).app (homotopyCofiber S.f)).hom) := by
  refine ⟨first_differential_value, source_map_nonzero, ?_,
    extendIso_coefficient_comparison S.f F e predecessor⟩
  rw [quotient_coordinate]
  rfl

#print axioms HomologicalComplex.homotopyCofiber.coefficientExtensionArrowIso
#print axioms HomologicalComplex.homotopyCofiber.extendIso_coefficient_comparison

end

end ExtendHomotopyCofiberCoefficientTests
