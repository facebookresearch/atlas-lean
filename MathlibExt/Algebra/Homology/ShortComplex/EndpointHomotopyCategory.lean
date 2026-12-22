/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Quotient

/-!
# Short-complex comparisons modulo homotopies that vanish at the endpoints

The objects are short complexes of homological complexes of a fixed shape.
Two morphisms are identified when their left and right components are equal
and their middle components have a homotopy `H` with `S.f ≫ H = 0` and
`H ≫ T.g = 0`, component by component. These conditions are preserved by
composition using the two strict squares of a short-complex morphism.

Mathlib's quotient category supplies the objects, morphisms, identities and
composition. The congruence proof ensures that equality in this quotient is
exactly the stated relation, including its endpoint conditions. This uses
homotopies in the underlying homological complexes; a homotopy between short
complexes in the horizontal direction is a different notion.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {ι : Type w} (C : Type u) [Category.{v} C] [Preadditive C]
  (c : ComplexShape ι)

/-- A relative homotopy relation on strict short-complex morphisms. The two
endpoint maps are equal, and a native homotopy of the middle maps vanishes
on the source inclusion and after the target projection in every component. -/
def endpointHomotopic : HomRel (ShortComplex (HomologicalComplex C c)) :=
  fun S T a b =>
    a.τ₁ = b.τ₁ ∧ a.τ₃ = b.τ₃ ∧
      ∃ h : _root_.Homotopy a.τ₂ b.τ₂,
        (∀ i j, S.f.f i ≫ h.hom i j = 0) ∧
        ∀ i j, h.hom i j ≫ T.g.f j = 0

instance endpointHomotopic_congruence : Congruence (endpointHomotopic C c) where
  equivalence := by
    intro S T
    refine
      { refl := ?_
        symm := ?_
        trans := ?_ }
    · intro a
      refine ⟨rfl, rfl, _root_.Homotopy.refl a.τ₂, ?_, ?_⟩
      · intro i j
        change S.f.f i ≫ 0 = 0
        exact CategoryTheory.Limits.comp_zero
      · intro i j
        change 0 ≫ T.g.f j = 0
        exact CategoryTheory.Limits.zero_comp
    · rintro a b ⟨h₁, h₃, h, hl, hr⟩
      refine ⟨h₁.symm, h₃.symm, h.symm, ?_, ?_⟩
      · intro i j
        change S.f.f i ≫ (-h.hom i j) = 0
        rw [Preadditive.comp_neg, hl, neg_zero]
      · intro i j
        change (-h.hom i j) ≫ T.g.f j = 0
        rw [Preadditive.neg_comp, hr, neg_zero]
    · rintro a b d ⟨h₁, h₃, h, hl, hr⟩ ⟨h₁', h₃', h', hl', hr'⟩
      refine ⟨h₁.trans h₁', h₃.trans h₃', h.trans h', ?_, ?_⟩
      · intro i j
        change S.f.f i ≫ (h.hom i j + h'.hom i j) = 0
        rw [Preadditive.comp_add, hl, hl', add_zero]
      · intro i j
        change (h.hom i j + h'.hom i j) ≫ T.g.f j = 0
        rw [Preadditive.add_comp, hr, hr', add_zero]
  comp_left := by
    intro S T U a b b' hb
    rcases hb with ⟨h₁, h₃, h, hl, hr⟩
    refine ⟨?_, ?_, h.compLeft a.τ₂, ?_, ?_⟩
    · simpa only [comp_τ₁] using congrArg (fun z => a.τ₁ ≫ z) h₁
    · simpa only [comp_τ₃] using congrArg (fun z => a.τ₃ ≫ z) h₃
    · intro i j
      change S.f.f i ≫ (a.τ₂.f i ≫ h.hom i j) = 0
      have ha : a.τ₁.f i ≫ T.f.f i = S.f.f i ≫ a.τ₂.f i := by
        simpa only [HomologicalComplex.comp_f] using
          HomologicalComplex.congr_hom a.comm₁₂ i
      rw [← Category.assoc, ← ha, Category.assoc, hl, comp_zero]
    · intro i j
      change (a.τ₂.f i ≫ h.hom i j) ≫ U.g.f j = 0
      rw [Category.assoc, hr, comp_zero]
  comp_right := by
    intro S T U b b' a hb
    rcases hb with ⟨h₁, h₃, h, hl, hr⟩
    refine ⟨?_, ?_, h.compRight a.τ₂, ?_, ?_⟩
    · simpa only [comp_τ₁] using congrArg (fun z => z ≫ a.τ₁) h₁
    · simpa only [comp_τ₃] using congrArg (fun z => z ≫ a.τ₃) h₃
    · intro i j
      change S.f.f i ≫ (h.hom i j ≫ a.τ₂.f j) = 0
      rw [← Category.assoc, hl, zero_comp]
    · intro i j
      change (h.hom i j ≫ a.τ₂.f j) ≫ U.g.f j = 0
      have ha : a.τ₂.f j ≫ U.g.f j = T.g.f j ≫ a.τ₃.f j := by
        simpa only [HomologicalComplex.comp_f] using
          HomologicalComplex.congr_hom a.comm₂₃ j
      rw [Category.assoc, ha, ← Category.assoc, hr, zero_comp]

/-- The native quotient category whose objects are whole short complexes
and whose morphisms are strict comparisons modulo `endpointHomotopic`. -/
abbrev EndpointHomotopyCategory := CategoryTheory.Quotient (endpointHomotopic C c)

/-- The native quotient functor. Its identity and composition laws are the
ordinary functor laws; no representative comparison is selected here. -/
@[implicit_reducible]
def endpointHomotopyQuotient :
    ShortComplex (HomologicalComplex C c) ⥤ EndpointHomotopyCategory C c :=
  CategoryTheory.Quotient.functor (endpointHomotopic C c)

/-- Equality of comparison classes is equivalent to equality of the two
endpoint maps and existence of a middle homotopy with both restrictions zero.
The quotient makes no additional identifications through composition. -/
theorem endpointHomotopyQuotient_map_eq_iff
    {S T : ShortComplex (HomologicalComplex C c)} (a b : S ⟶ T) :
    (endpointHomotopyQuotient C c).map a = (endpointHomotopyQuotient C c).map b ↔
      a.τ₁ = b.τ₁ ∧ a.τ₃ = b.τ₃ ∧
        ∃ h : _root_.Homotopy a.τ₂ b.τ₂,
          (∀ i j, S.f.f i ≫ h.hom i j = 0) ∧
          ∀ i j, h.hom i j ≫ T.g.f j = 0 :=
  CategoryTheory.Quotient.functor_map_eq_iff (endpointHomotopic C c) a b

end CategoryTheory.ShortComplex
