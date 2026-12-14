/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveCoefficientFunctor
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Arbitrary diagrams of the original positive shuffle coefficient sequence

The native equivalence between a short complex of diagrams and a diagram of short
complexes assembles the actual coefficient sequence. Its maps are the same original
coefficient maps. Pointwise short exactness earns short exactness in the functor category.

Homology diagrams below apply homology after forming each original coefficient complex.
They do not exchange homology with a limit, colimit, or derivation of a diagram category.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w t s

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {J : Type t} [Category.{s} J]
  (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- Native assembly of the same coefficient sequences over any indexing category. -/
def algebraPositiveCoefficientDiagramFunctor :
    (J ⥤ ModuleCat.{max u v w} A) ⥤
      ShortComplex (J ⥤ ChainComplex (ModuleCat.{max u v w} A) ℕ) :=
  (Functor.whiskeringRight J (ModuleCat.{max u v w} A)
      (ShortComplex (ChainComplex (ModuleCat.{max u v w} A) ℕ))).obj
      (algebraPositiveShortComplexCoefficientFunctor k A) ⋙
    (ShortComplex.functorEquivalence J (ChainComplex (ModuleCat.{max u v w} A) ℕ)).inverse

/-- The original relation–raw–positive sequence in a coefficient diagram. -/
def algebraPositiveCoefficientDiagramSequence (D : J ⥤ ModuleCat.{max u v w} A) :
    ShortComplex (J ⥤ ChainComplex (ModuleCat.{max u v w} A) ℕ) :=
  (algebraPositiveCoefficientDiagramFunctor k A).obj D

/-- A native transformation of coefficient diagrams maps the original sequence. -/
def algebraPositiveCoefficientDiagramMap {D E : J ⥤ ModuleCat.{max u v w} A}
    (f : D ⟶ E) :
    algebraPositiveCoefficientDiagramSequence k A D ⟶
      algebraPositiveCoefficientDiagramSequence k A E :=
  (algebraPositiveCoefficientDiagramFunctor k A).map f

@[simp]
theorem algebraPositiveCoefficientDiagramMap_τ₁_app
    {D E : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) (j : J) :
    (algebraPositiveCoefficientDiagramMap k A f).τ₁.app j =
      (algebraPositiveRelationCoefficientFunctor k A).map (f.app j) := rfl

@[simp]
theorem algebraPositiveCoefficientDiagramMap_τ₂_app
    {D E : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) (j : J) :
    (algebraPositiveCoefficientDiagramMap k A f).τ₂.app j =
      (algebraRawCoefficientFunctor k A).map (f.app j) := rfl

@[simp]
theorem algebraPositiveCoefficientDiagramMap_τ₃_app
    {D E : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) (j : J) :
    (algebraPositiveCoefficientDiagramMap k A f).τ₃.app j =
      (algebraPositiveQuotientCoefficientFunctor k A).map (f.app j) := rfl

/-- The original inclusion square, for the actual native diagram maps. -/
@[reassoc]
theorem algebraPositiveCoefficientDiagramMap_inclusion
    {D E : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) :
    (algebraPositiveCoefficientDiagramMap k A f).τ₁ ≫
        (algebraPositiveCoefficientDiagramSequence k A E).f =
      (algebraPositiveCoefficientDiagramSequence k A D).f ≫
        (algebraPositiveCoefficientDiagramMap k A f).τ₂ :=
  (algebraPositiveCoefficientDiagramMap k A f).comm₁₂

/-- The original quotient projection square, with no supplied commutation certificate. -/
@[reassoc]
theorem algebraPositiveCoefficientDiagramMap_projection
    {D E : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) :
    (algebraPositiveCoefficientDiagramMap k A f).τ₂ ≫
        (algebraPositiveCoefficientDiagramSequence k A E).g =
      (algebraPositiveCoefficientDiagramSequence k A D).g ≫
        (algebraPositiveCoefficientDiagramMap k A f).τ₃ :=
  (algebraPositiveCoefficientDiagramMap k A f).comm₂₃

/-- Every evaluated sequence is the same original short exact coefficient sequence. -/
theorem algebraPositiveCoefficientDiagramSequence_eval_shortExact
    (D : J ⥤ ModuleCat.{max u v w} A) (j : J) :
    ((algebraPositiveCoefficientDiagramSequence k A D).map
      ((evaluation J (ChainComplex (ModuleCat.{max u v w} A) ℕ)).obj j)).ShortExact := by
  change (algebraPositiveShortComplexOfModule k A (D.obj j)).ShortExact
  exact algebraPositiveShortComplexOfModule_shortExact k A (D.obj j)

/-- Pointwise exactness earns the full native short exact sequence of coefficient diagrams. -/
theorem algebraPositiveCoefficientDiagramSequence_shortExact
    (D : J ⥤ ModuleCat.{max u v w} A) :
    (algebraPositiveCoefficientDiagramSequence k A D).ShortExact := by
  let S := algebraPositiveCoefficientDiagramSequence k A D
  have hrow (j : J) :
      (S.map ((evaluation J (ChainComplex (ModuleCat.{max u v w} A) ℕ)).obj j)).ShortExact :=
    algebraPositiveCoefficientDiagramSequence_eval_shortExact k A D j
  have he : S.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext j
    let E := (evaluation J (ChainComplex (ModuleCat.{max u v w} A) ℕ)).obj j
    have hz : IsZero (S.map E).homology :=
      (ShortComplex.exact_iff_isZero_homology).1 (hrow j).exact
    have hz' : IsZero (E.obj S.homology) :=
      IsZero.of_iso hz (S.mapHomologyIso E).symm
    exact hz'.eq_of_src (𝟙 _) 0
  exact
    { exact := he
      mono_f := (NatTrans.mono_iff_mono_app S.f).2 (fun j => (hrow j).mono_f)
      epi_g := (NatTrans.epi_iff_epi_app S.g).2 (fun j => (hrow j).epi_g) }

instance algebraPositiveCoefficientDiagramFunctor_additive :
    (algebraPositiveCoefficientDiagramFunctor (J := J) k A).Additive where
  map_add := by
    intro D E f g
    apply ShortComplex.Hom.ext
    · apply NatTrans.ext
      funext j
      exact congrArg (fun h => h.τ₁)
        (Functor.map_add (algebraPositiveShortComplexCoefficientFunctor k A)
          (f.app j) (g.app j))
    · apply NatTrans.ext
      funext j
      exact congrArg (fun h => h.τ₂)
        (Functor.map_add (algebraPositiveShortComplexCoefficientFunctor k A)
          (f.app j) (g.app j))
    · apply NatTrans.ext
      funext j
      exact congrArg (fun h => h.τ₃)
        (Functor.map_add (algebraPositiveShortComplexCoefficientFunctor k A)
          (f.app j) (g.app j))

/-- Native identity of diagram maps retains the original sequence. -/
theorem algebraPositiveCoefficientDiagramMap_id (D : J ⥤ ModuleCat.{max u v w} A) :
    algebraPositiveCoefficientDiagramMap k A (𝟙 D) =
      𝟙 (algebraPositiveCoefficientDiagramSequence k A D) :=
  (algebraPositiveCoefficientDiagramFunctor k A).map_id D

/-- Native composition of the same original coefficient diagram maps. -/
theorem algebraPositiveCoefficientDiagramMap_comp
    {D E T : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) (g : E ⟶ T) :
    algebraPositiveCoefficientDiagramMap k A (f ≫ g) =
      algebraPositiveCoefficientDiagramMap k A f ≫ algebraPositiveCoefficientDiagramMap k A g :=
  (algebraPositiveCoefficientDiagramFunctor k A).map_comp f g

/-- Homology is applied to each original coefficient complex in the diagram. -/
def algebraPositiveCoefficientHomologyDiagram (D : J ⥤ ModuleCat.{max u v w} A) (n : ℕ) :
    J ⥤ ModuleCat.{max u v w} A :=
  D ⋙ algebraPositiveCoefficientHomologyFunctor k A n

/-- An actual coefficient transformation induces its pointwise native homology diagram map. -/
def algebraPositiveCoefficientHomologyDiagramMap {D E : J ⥤ ModuleCat.{max u v w} A}
    (f : D ⟶ E) (n : ℕ) :
    algebraPositiveCoefficientHomologyDiagram k A D n ⟶
      algebraPositiveCoefficientHomologyDiagram k A E n :=
  Functor.whiskerRight f (algebraPositiveCoefficientHomologyFunctor k A n)

@[simp]
theorem algebraPositiveCoefficientHomologyDiagramMap_app
    {D E : J ⥤ ModuleCat.{max u v w} A} (f : D ⟶ E) (n : ℕ) (j : J) :
    (algebraPositiveCoefficientHomologyDiagramMap k A f n).app j =
      (algebraPositiveCoefficientHomologyFunctor k A n).map (f.app j) := rfl

end ModuleCat.Algebra.Hochschild.Symmetric
