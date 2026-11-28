/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Opposite
public import Mathlib.Algebra.Homology.CochainComplexMinus

/-!
# Opposite equivalences for bounded-above complexes and derived objects

For an abelian category `C`, degree-negating reflection sends upper term bound `n`
to lower term bound `-n`. It restricts to the native bounded-complex categories as
`CochainComplex.Minus C ≌ (CochainComplex.Plus Cᵒᵖ)ᵒᵖ` and preserves quasi-isomorphisms.

With independently chosen derived categories for `C` and `Cᵒᵖ`, the corresponding
cohomological reflection restricts to `DerivedCategory.Minus C ≌ (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

universe u v w w'

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- For an abelian category `C`, degree reflection from bounded-above `C`-complexes
to the opposite category of bounded-below `Cᵒᵖ`-complexes. -/
def minusToOppositePlus : Minus C ⥤ (Plus Cᵒᵖ)ᵒᵖ where
  obj K := op
    { obj := (opEquivalence C).functor.obj (op K.obj)
      property := by
        obtain ⟨n, hn⟩ := K.property
        let _ : K.obj.IsStrictlyLE n := hn
        exact ⟨-n, isStrictlyGE_opEquivalence_obj C K.obj n⟩ }
  map f := (ObjectProperty.homMk ((opEquivalence C).functor.map f.hom.op)).op
  map_id K := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact (opEquivalence C).functor.map_id (op K.obj)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact (opEquivalence C).functor.map_comp g.hom.op f.hom.op

/-- For an abelian category `C`, inverse degree reflection from opposite bounded-below
`Cᵒᵖ`-complexes to bounded-above `C`-complexes. -/
def oppositePlusToMinus : (Plus Cᵒᵖ)ᵒᵖ ⥤ Minus C where
  obj K :=
    { obj := unop ((opEquivalence C).inverse.obj (unop K).obj)
      property := by
        obtain ⟨n, hn⟩ := (unop K).property
        let _ : (unop K).obj.IsStrictlyGE (-(-n)) := by simpa only [neg_neg] using hn
        exact ⟨-n, isStrictlyLE_opEquivalence_inverse_obj C (unop K).obj (-n)⟩ }
  map f := ObjectProperty.homMk ((opEquivalence C).inverse.map f.unop.hom).unop
  map_id K := by
    apply ObjectProperty.hom_ext
    exact congrArg Quiver.Hom.unop ((opEquivalence C).inverse.map_id (unop K).obj)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact congrArg Quiver.Hom.unop
      ((opEquivalence C).inverse.map_comp g.unop.hom f.unop.hom)

/-- For an abelian category `C`, reflection gives the native equivalence
`CochainComplex.Minus C ≌ (CochainComplex.Plus Cᵒᵖ)ᵒᵖ`, from bounded-above complexes
to opposite bounded-below complexes. -/
def minusOppositePlusEquivalence : Minus C ≌ (Plus Cᵒᵖ)ᵒᵖ := by
  let unit : 𝟭 (Minus C) ≅ minusToOppositePlus C ⋙ oppositePlusToMinus C :=
    NatIso.ofComponents
      (fun K => ObjectProperty.isoMk (CochainComplex.minus C)
        ((opEquivalence C).unitIso.app (op K.obj)).unop.symm)
      (by
        intro K L f
        apply ObjectProperty.hom_ext
        apply Quiver.Hom.op_inj
        exact ((opEquivalence C).unitIso.inv.naturality f.hom.op).symm)
  let counit : oppositePlusToMinus C ⋙ minusToOppositePlus C ≅ 𝟭 ((Plus Cᵒᵖ)ᵒᵖ) :=
    NatIso.ofComponents
      (fun K => (ObjectProperty.isoMk (CochainComplex.plus Cᵒᵖ)
        ((opEquivalence C).counitIso.app (unop K).obj).symm).op)
      (by
        intro K L f
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext
        exact ((opEquivalence C).counitIso.inv.naturality f.unop.hom).symm)
  exact CategoryTheory.Equivalence.mk (minusToOppositePlus C) (oppositePlusToMinus C) unit counit

/-- Over an abelian category `C`, bounded-above reflection preserves and reflects
quasi-isomorphisms in the opposite bounded-below category. -/
theorem minusOppositePlusEquivalence_map_quasiIso_iff {K L : Minus C} (f : K ⟶ L) :
    (Plus.quasiIso Cᵒᵖ).op ((minusOppositePlusEquivalence C).functor.map f) ↔
      Minus.quasiIso C f :=
  DerivedCategory.Opposite.cochain_map_quasiIso_iff C f.hom.op

/-- Over an abelian category `C`, inverse reflection from opposite bounded-below complexes
to bounded-above complexes preserves quasi-isomorphisms. -/
theorem quasiIso_minusOppositePlusEquivalence_inverse_map {K L : (Plus Cᵒᵖ)ᵒᵖ}
    (f : K ⟶ L) (hf : (Plus.quasiIso Cᵒᵖ).op f) :
    Minus.quasiIso C ((minusOppositePlusEquivalence C).inverse.map f) :=
  DerivedCategory.Opposite.cochain_inverse_map_quasiIso C f.unop.hom hf

end CochainComplex

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} Cᵒᵖ]

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, reflection restricts
to `D⁻(C) ⥤ D⁺(Cᵒᵖ)ᵒᵖ`, sending bounded-above derived objects to opposite bounded-below objects. -/
def minusToOppositePlus : Minus C ⥤ (Plus Cᵒᵖ)ᵒᵖ where
  obj X := op
    { obj := Opposite.reflect C X.obj
      property := by
        obtain ⟨n, hn⟩ := X.property
        exact ⟨-n, (Opposite.isLE_iff_reflect_isGE C X.obj n).1 hn⟩ }
  map f := (ObjectProperty.homMk
    ((Opposite.equivalence C).functor.map f.hom.op)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact (Opposite.equivalence C).functor.map_id (op X.obj)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact (Opposite.equivalence C).functor.map_comp g.hom.op f.hom.op

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, inverse reflection
gives `D⁺(Cᵒᵖ)ᵒᵖ ⥤ D⁻(C)`, sending lower bound `n` to upper bound `-n`. -/
def oppositePlusToMinus : (Plus Cᵒᵖ)ᵒᵖ ⥤ Minus C where
  obj X :=
    { obj := unop ((Opposite.equivalence C).inverse.obj (unop X).obj)
      property := by
        obtain ⟨n, hn⟩ := (unop X).property
        exact ⟨-n, Opposite.inverse_isLE_of_isGE C (unop X).obj (-n)
          (by simpa only [neg_neg] using hn)⟩ }
  map f := ObjectProperty.homMk
    ((Opposite.equivalence C).inverse.map f.unop.hom).unop
  map_id X := by
    apply ObjectProperty.hom_ext
    exact congrArg Quiver.Hom.unop ((Opposite.equivalence C).inverse.map_id (unop X).obj)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact congrArg Quiver.Hom.unop
      ((Opposite.equivalence C).inverse.map_comp g.unop.hom f.unop.hom)

/-- For abelian `C` with independently chosen derived categories of `C` and `Cᵒᵖ`,
the equivalence `D⁻(C) ≌ D⁺(Cᵒᵖ)ᵒᵖ` from bounded-above derived objects
to opposite bounded-below derived objects. -/
def minusOppositeEquivalence : Minus C ≌ (Plus Cᵒᵖ)ᵒᵖ := by
  let unit : 𝟭 (Minus C) ≅ minusToOppositePlus C ⋙ oppositePlusToMinus C :=
    NatIso.ofComponents
      (fun X => ObjectProperty.isoMk (DerivedCategory.TStructure.t (C := C)).minus
        ((Opposite.equivalence C).unitIso.app (op X.obj)).unop.symm)
      (by
        intro X Y f
        apply ObjectProperty.hom_ext
        apply Quiver.Hom.op_inj
        exact ((Opposite.equivalence C).unitIso.inv.naturality f.hom.op).symm)
  let counit : oppositePlusToMinus C ⋙ minusToOppositePlus C ≅ 𝟭 ((Plus Cᵒᵖ)ᵒᵖ) :=
    NatIso.ofComponents
      (fun X => (ObjectProperty.isoMk (DerivedCategory.TStructure.t (C := Cᵒᵖ)).plus
        ((Opposite.equivalence C).counitIso.app (unop X).obj).symm).op)
      (by
        intro X Y f
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext
        exact ((Opposite.equivalence C).counitIso.inv.naturality f.unop.hom).symm)
  exact CategoryTheory.Equivalence.mk (minusToOppositePlus C) (oppositePlusToMinus C) unit counit

end DerivedCategory

end
