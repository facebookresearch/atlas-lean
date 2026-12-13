/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeSupport
public import MathlibExt.Algebra.Homology.SpectralObjectMap

/-!
# Opposite interval-homology comparisons

The reversed interval short complex in degrees `-n₂,-n₁,-n₀` is the opposite
short complex. Its homology compares to the opposite `E`
object through the opposite-homology isomorphism. The comparison is
natural for the reversed spectral-object maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I]
  {i₀ i₁ i₂ i₃ : I} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

private theorem reverse_index_hom {i j : I} (f : i ⟶ j) :
    ((orderDualEquivalence I).functor.map
      ((orderDualEquivalence I).inverse.map f.op)).unop = f :=
  Subsingleton.elim _ _

/-- The reversed interval short complex is the opposite original
short complex, with exactly the degrees `-n₂,-n₁,-n₀` and reversed interval arrows. -/
theorem op_shortComplex_eq (X : SpectralObject C I) :
    X.op.shortComplex ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) =
      (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op := by
  simp only [shortComplex, op_H_obj, op_δ, neg_neg, reverse_index_hom, ShortComplex.op]

/-- The reversed interval short complex compares canonically to
the opposite short complex through their computed equality. -/
def opShortComplexIso (X : SpectralObject C I) :
    X.op.shortComplex ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≅
      (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op :=
  eqToIso (op_shortComplex_eq f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X)

/-- The canonical short-complex comparison intertwines the actual
reversed spectral-object map with the opposite short-complex map. -/
@[reassoc]
theorem opShortComplexIso_naturality {X Y : SpectralObject C I} (φ : X ⟶ Y) :
    (opMap φ).shortComplexMap ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ Y).hom ≫
        ShortComplex.opMap (φ.shortComplexMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) := by
  simp only [opShortComplexIso, shortComplex, op_H_obj, op_δ,
    Hom.shortComplexMap, opMap_hom_app, neg_neg, reverse_index_hom,
    ShortComplex.op, ShortComplex.opMap, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, Category.id_comp]

/-- The reversed interval homology object compares to the opposite
`E` object through the short-complex homology comparison. -/
def opEIso (X : SpectralObject C I) :
    X.op.E ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≅
      Opposite.op (X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) :=
  (ShortComplex.homologyFunctor Cᵒᵖ).mapIso
      (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X) ≪≫
    (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).homologyOpIso

/-- The opposite interval-homology comparison is natural for the same
spectral-object morphism and its `EMap`. -/
@[reassoc]
theorem opEIso_naturality {X Y : SpectralObject C I} (φ : X ⟶ Y) :
    (opMap φ).EMap ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ Y).hom ≫
        (φ.EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op := by
  have h := (ShortComplex.homologyFunctor Cᵒᵖ).congr_map
    (opShortComplexIso_naturality f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ φ)
  simp only [Functor.map_comp] at h
  change ShortComplex.homologyMap _ ≫
      ((ShortComplex.homologyFunctor Cᵒᵖ).map _ ≫
        (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).homologyOpIso.hom) =
    ((ShortComplex.homologyFunctor Cᵒᵖ).map _ ≫
        (Y.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).homologyOpIso.hom) ≫
      (ShortComplex.homologyMap (φ.shortComplexMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂)).op
  rw [← Category.assoc, h, Category.assoc,
    ShortComplex.homologyOpIso_hom_naturality, ← Category.assoc]

/-- Evaluation on the reversed interval after opposite spectral-object
transport compares naturally with the opposite interval evaluation. -/
def opEFunctorIso : opFunctor (C := C) (I := I) ⋙
      EFunctor ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≅
    (EFunctor f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op :=
  NatIso.ofComponents (fun X => opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ (Opposite.unop X))
    (fun φ => opEIso_naturality f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ φ.unop)

end CategoryTheory.Abelian.SpectralObject
