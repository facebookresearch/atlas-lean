/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Opposite
public import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.Opposite

/-!
# Opposite equivalences for bounded-above complexes and derived objects

For an abelian category `C`, degree-negating reflection sends upper term bound `n`
to lower term bound `-n`. Restriction through `Equivalence.congrFullSubcategory` gives
`CochainComplex.Minus C ≌ (CochainComplex.Plus Cᵒᵖ)ᵒᵖ` and preserves quasi-isomorphisms.

With independently chosen derived categories for `C` and `Cᵒᵖ`, the same restriction
gives `DerivedCategory.Minus C ≌ (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

universe u v w w'

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- For abelian `C`, cochain reflection gives an equivalence
`CochainComplex.Minus C ≌ (CochainComplex.Plus Cᵒᵖ)ᵒᵖ` between bounded-above complexes
and opposite bounded-below complexes. -/
def minusOppositePlusEquivalence : Minus C ≌ (Plus Cᵒᵖ)ᵒᵖ := by
  let e := (CategoryTheory.opOpEquivalence (CochainComplex C ℤ)).symm.trans
    (CochainComplex.opEquivalence C).op
  have h : (CochainComplex.plus Cᵒᵖ).op.inverseImage e.functor = CochainComplex.minus C := by
    ext K
    change (∃ n : ℤ, ((opEquivalence C).functor.obj (op K)).IsStrictlyGE n) ↔
      ∃ n : ℤ, K.IsStrictlyLE n
    constructor
    · rintro ⟨n, hn⟩
      let _ : ((opEquivalence C).functor.obj (op K)).IsStrictlyGE (-(-n)) := by
        simpa only [neg_neg] using hn
      let _ : (unop (((opEquivalence C).functor ⋙
          (opEquivalence C).inverse).obj (op K))).IsStrictlyLE (-n) := by
        change (unop ((opEquivalence C).inverse.obj
          ((opEquivalence C).functor.obj (op K)))).IsStrictlyLE (-n)
        exact isStrictlyLE_opEquivalence_inverse_obj C _ (-n)
      exact ⟨-n, isStrictlyLE_of_iso ((opEquivalence C).unitIso.app (op K)).unop (-n)⟩
    · rintro ⟨n, hn⟩
      let _ : K.IsStrictlyLE n := hn
      exact ⟨-n, isStrictlyGE_opEquivalence_obj C K n⟩
  exact (e.congrFullSubcategory h).trans (ObjectProperty.opEquivalence (CochainComplex.plus Cᵒᵖ))

/-- Over abelian `C`, bounded-above reflection preserves and reflects quasi-isomorphisms
in the opposite bounded-below category. -/
theorem minusOppositePlusEquivalence_map_quasiIso_iff {K L : Minus C} (f : K ⟶ L) :
    (Plus.quasiIso Cᵒᵖ).op ((minusOppositePlusEquivalence C).functor.map f) ↔
      Minus.quasiIso C f :=
  DerivedCategory.Opposite.cochain_map_quasiIso_iff C f.hom.op

/-- Over abelian `C`, inverse bounded reflection preserves quasi-isomorphisms. -/
theorem quasiIso_minusOppositePlusEquivalence_inverse_map {K L : (Plus Cᵒᵖ)ᵒᵖ}
    (f : K ⟶ L) (hf : (Plus.quasiIso Cᵒᵖ).op f) :
    Minus.quasiIso C ((minusOppositePlusEquivalence C).inverse.map f) :=
  DerivedCategory.Opposite.cochain_inverse_map_quasiIso C f.unop.hom hf

end CochainComplex

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} Cᵒᵖ]

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, reflection gives
an equivalence `DerivedCategory.Minus C ≌ (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ` between
bounded-above derived objects and opposite bounded-below derived objects. -/
def minusOppositeEquivalence : Minus C ≌ (Plus Cᵒᵖ)ᵒᵖ := by
  let e := (CategoryTheory.opOpEquivalence (DerivedCategory C)).symm.trans
    (DerivedCategory.Opposite.equivalence C).op
  have h : (DerivedCategory.TStructure.t (C := Cᵒᵖ)).plus.op.inverseImage e.functor =
      (DerivedCategory.TStructure.t (C := C)).minus := by
    ext X
    change (∃ n : ℤ, (DerivedCategory.Opposite.reflect C X).IsGE n) ↔
      ∃ n : ℤ, X.IsLE n
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, (DerivedCategory.Opposite.isLE_iff_reflect_isGE C X (-n)).2
        (by simpa only [neg_neg] using hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨-n, (DerivedCategory.Opposite.isLE_iff_reflect_isGE C X n).1 hn⟩
  exact (e.congrFullSubcategory h).trans
    (ObjectProperty.opEquivalence (DerivedCategory.TStructure.t (C := Cᵒᵖ)).plus)

end DerivedCategory

end
