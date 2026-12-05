/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Composition of Hom-complex cohomology classes

For integer cochain complexes in a preadditive category, compose the native cocycle
representatives and descend this operation to native `CohomologyClass`. Descent is proved
directly from the differential of a cochain product. If the two representatives change by
`δu` and `δv`, the product changes by the differential of
`(-1)^b (u.comp y) + x'.comp v`, where `b` is the second degree.

The product is additive in each argument, associative, and has the native identity cocycle
as its degree-zero unit. Its degree-zero specializations reuse the existing precomposition
and postcomposition actions. All degrees are integers, including the predecessor degrees
of boundary witnesses.
-/

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K K' L L' M M' N : CochainComplex C ℤ}

/-- In a preadditive category, changing two integer-degree cocycles by the differentials
of `u` and `v` changes their composite by the differential of the displayed signed primitive.
The sign is determined by the second degree `b`. -/
theorem δ_comp_representative_difference {a b c : ℤ}
    (x x' : Cocycle K L a) (y y' : Cocycle L M b) (h : a + b = c)
    (u : Cochain K L (a - 1)) (v : Cochain L M (b - 1))
    (hu : δ (a - 1) a u = (x - x' : Cocycle K L a))
    (hv : δ (b - 1) b v = (y - y' : Cocycle L M b)) :
    δ (c - 1) c
        (b.negOnePow • u.comp (y : Cochain L M b) (by omega) +
          (x' : Cochain K L a).comp v (by omega)) =
      ((x.comp y h - x'.comp y' h : Cocycle K M c) : Cochain K M c) := by
  change _ = (x : Cochain K L a).comp (y : Cochain L M b) h -
    (x' : Cochain K L a).comp (y' : Cochain L M b) h
  have hleft := δ_comp u (y : Cochain L M b)
    (show a - 1 + b = c - 1 by omega) a (b + 1) c
    (by omega) (by omega) rfl
  have hright := δ_comp (x' : Cochain K L a) v
    (show a + (b - 1) = c - 1 by omega) (a + 1) b c
    (by omega) rfl (by omega)
  rw [δ_add, δ_units_smul, hleft, hright]
  simp [hu, hv, smul_smul, Cocycle.comp, Cocycle.mk,
    Cochain.sub_comp, Cochain.comp_sub] <;> abel

namespace CohomologyClass

/-- Composing cocycles gives the same native cohomology class when either representative
is replaced by a cohomologous one. The proof supplies an actual boundary primitive. -/
theorem mk_comp_eq_of_mk_eq {a b c : ℤ}
    {x x' : Cocycle K L a} {y y' : Cocycle L M b}
    (hx : mk x = mk x') (hy : mk y = mk y') (h : a + b = c) :
    mk (x.comp y h) = mk (x'.comp y' h) := by
  rw [mk_eq_mk_iff] at hx hy ⊢
  rw [mem_coboundaries_iff _ (a - 1) (by omega)] at hx
  rw [mem_coboundaries_iff _ (b - 1) (by omega)] at hy
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  rw [mem_coboundaries_iff _ (c - 1) (by omega)]
  exact ⟨b.negOnePow • u.comp (y : Cochain L M b) (by omega) +
      (x' : Cochain K L a).comp v (by omega),
    δ_comp_representative_difference x x' y y' h u v hu hv⟩

/-- The graded composition of native Hom-complex cohomology classes in a preadditive
category. It is defined by composing representatives and descending through boundaries. -/
def comp {a b c : ℤ} (α : CohomologyClass K L a) (β : CohomologyClass L M b)
    (h : a + b = c) : CohomologyClass K M c :=
  Quotient.liftOn₂ α β (fun x y => mk (x.comp y h))
    (fun x y x' y' hx hy => mk_comp_eq_of_mk_eq (Quotient.sound hx) (Quotient.sound hy) h)

/-- The quotient product is represented by the native composition of the two cocycles. -/
@[simp]
theorem comp_mk {a b c : ℤ} (x : Cocycle K L a) (y : Cocycle L M b) (h : a + b = c) :
    (mk x).comp (mk y) h = mk (x.comp y h) := rfl

/-- The quotient product is additive in its first argument. -/
theorem add_comp {a b c : ℤ} (α α' : CohomologyClass K L a)
    (β : CohomologyClass L M b) (h : a + b = c) :
    (α + α').comp β h = α.comp β h + α'.comp β h := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨x', rfl⟩ := mk_surjective α'
  obtain ⟨y, rfl⟩ := mk_surjective β
  rw [← mk_add, comp_mk, comp_mk, comp_mk, ← mk_add]
  congr 1
  apply Cocycle.ext
  exact Cochain.add_comp (x : Cochain K L a) (x' : Cochain K L a)
    (y : Cochain L M b) h

/-- The quotient product is additive in its second argument. -/
theorem comp_add {a b c : ℤ} (α : CohomologyClass K L a)
    (β β' : CohomologyClass L M b) (h : a + b = c) :
    α.comp (β + β') h = α.comp β h + α.comp β' h := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  obtain ⟨y', rfl⟩ := mk_surjective β'
  rw [← mk_add, comp_mk, comp_mk, comp_mk, ← mk_add]
  congr 1
  apply Cocycle.ext
  exact Cochain.comp_add (x : Cochain K L a) (y : Cochain L M b)
    (y' : Cochain L M b) h

/-- Graded composition as a bilinear additive map on the native quotient groups. -/
def bilinearComp (a b c : ℤ) (h : a + b = c) :
    CohomologyClass K L a →+ CohomologyClass L M b →+ CohomologyClass K M c :=
  AddMonoidHom.mk' (fun α => AddMonoidHom.mk' (fun β => α.comp β h)
    (fun β β' => comp_add α β β' h)) (by
      intro α α'
      ext β
      exact add_comp α α' β h)

/-- Composing the zero class on the left gives the zero class. -/
@[simp]
theorem zero_comp {a b c : ℤ} (β : CohomologyClass L M b) (h : a + b = c) :
    (0 : CohomologyClass K L a).comp β h = 0 :=
  ((bilinearComp a b c h).flip β).map_zero

/-- Composing the zero class on the right gives the zero class. -/
@[simp]
theorem comp_zero {a b c : ℤ} (α : CohomologyClass K L a) (h : a + b = c) :
    α.comp (0 : CohomologyClass L M b) h = 0 :=
  (bilinearComp a b c h α).map_zero

/-- Negating the first class negates its product. -/
@[simp]
theorem neg_comp {a b c : ℤ} (α : CohomologyClass K L a)
    (β : CohomologyClass L M b) (h : a + b = c) :
    (-α).comp β h = -(α.comp β h) :=
  ((bilinearComp a b c h).flip β).map_neg α

/-- Negating the second class negates its product. -/
@[simp]
theorem comp_neg {a b c : ℤ} (α : CohomologyClass K L a)
    (β : CohomologyClass L M b) (h : a + b = c) :
    α.comp (-β) h = -(α.comp β h) :=
  (bilinearComp a b c h α).map_neg β

/-- Graded quotient composition is associative, with all intermediate integer degrees
specified. The equality is inherited from native cochain composition. -/
theorem comp_assoc {a b c ab bc abc : ℤ}
    (α : CohomologyClass K L a) (β : CohomologyClass L M b)
    (γ : CohomologyClass M N c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    (α.comp β hab).comp γ (show ab + c = abc by omega) =
      α.comp (β.comp γ hbc) (by omega) := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  obtain ⟨z, rfl⟩ := mk_surjective γ
  simp only [comp_mk]
  congr 1
  apply Cocycle.ext
  exact Cochain.comp_assoc (x : Cochain K L a) (y : Cochain L M b)
    (z : Cochain M N c) hab hbc h

/-- A degree-zero class of a source complex map acts by the existing precomposition map. -/
@[simp]
theorem mk_ofHom_comp {a : ℤ} (f : K' ⟶ K) (α : CohomologyClass K L a) :
    (mk (Cocycle.ofHom f)).comp α (zero_add a) = precomp f α := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  rw [comp_mk, precomp_mk]
  rfl

/-- A degree-zero class of a target complex map acts by the existing postcomposition map. -/
@[simp]
theorem comp_mk_ofHom {a : ℤ} (α : CohomologyClass K L a) (f : L ⟶ L') :
    α.comp (mk (Cocycle.ofHom f)) (add_zero a) = postcomp f α := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  rw [comp_mk, postcomp_mk]
  rfl

/-- The native identity cocycle is the left degree-zero unit of quotient composition. -/
@[simp]
theorem mk_id_comp {a : ℤ} (α : CohomologyClass K L a) :
    (mk (Cocycle.ofHom (𝟙 K))).comp α (zero_add a) = α := by
  rw [mk_ofHom_comp]
  exact congrArg (fun f => f α) precomp_id

/-- The native identity cocycle is the right degree-zero unit of quotient composition. -/
@[simp]
theorem comp_mk_id {a : ℤ} (α : CohomologyClass K L a) :
    α.comp (mk (Cocycle.ofHom (𝟙 L))) (add_zero a) = α := by
  rw [comp_mk_ofHom]
  exact congrArg (fun f => f α) postcomp_id

/-- Source precomposition commutes with the graded quotient product. -/
theorem precomp_product {a b c : ℤ} (f : K' ⟶ K)
    (α : CohomologyClass K L a) (β : CohomologyClass L M b) (h : a + b = c) :
    precomp f (α.comp β h) = (precomp f α).comp β h := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  simp only [comp_mk, precomp_mk]
  congr 1
  apply Cocycle.ext
  exact (Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom f)
    (x : Cochain K L a) (y : Cochain L M b) h).symm

/-- Target postcomposition commutes with the graded quotient product. -/
theorem product_postcomp {a b c : ℤ} (α : CohomologyClass K L a)
    (β : CohomologyClass L M b) (f : M ⟶ M') (h : a + b = c) :
    postcomp f (α.comp β h) = α.comp (postcomp f β) h := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  simp only [comp_mk, postcomp_mk]
  congr 1
  apply Cocycle.ext
  exact Cochain.comp_assoc_of_third_is_zero_cochain (x : Cochain K L a)
    (y : Cochain L M b) (Cochain.ofHom f) h

/-- A map at the middle complex can be moved between the two factors of the product. -/
theorem product_middle_map {a b c : ℤ} (α : CohomologyClass K L a)
    (f : L ⟶ L') (β : CohomologyClass L' M b) (h : a + b = c) :
    (postcomp f α).comp β h = α.comp (precomp f β) h := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  simp only [comp_mk, precomp_mk, postcomp_mk]
  congr 1
  apply Cocycle.ext
  exact Cochain.comp_assoc_of_second_is_zero_cochain (x : Cochain K L a)
    (Cochain.ofHom f) (y : Cochain L' M b) h

/-- Under the native homotopy-category comparison, the quotient product is the actual
composition of shifted morphisms. The shift-add order is `b,a`; the cochain degree equation
is `a+b=c`, and no interchange of the two morphisms is made. -/
theorem homAddEquiv_comp {a b c : ℤ} (α : CohomologyClass K L a)
    (β : CohomologyClass L M b) (h : a + b = c) :
    homAddEquiv (α.comp β h) ≫
        ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso c).hom.app M =
      ShiftedHom.comp
        (homAddEquiv α ≫ ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso a).hom.app L)
        (homAddEquiv β ≫ ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso b).hom.app M)
        (show b + a = c by omega) := by
  obtain ⟨x, rfl⟩ := mk_surjective α
  obtain ⟨y, rfl⟩ := mk_surjective β
  simp only [comp_mk, homAddEquiv_apply, toHom_mk]
  change ShiftedHom.map (Cocycle.equivHomShift.symm (x.comp y h))
      (HomotopyCategory.quotient C (.up ℤ)) =
    ShiftedHom.comp
      (ShiftedHom.map (Cocycle.equivHomShift.symm x)
        (HomotopyCategory.quotient C (.up ℤ)))
      (ShiftedHom.map (Cocycle.equivHomShift.symm y)
        (HomotopyCategory.quotient C (.up ℤ))) (by omega)
  rw [← ShiftedHom.map_comp]
  congr 1
  simpa using (Cocycle.shiftedHomComp_equivHomShift_symm y
    (Cocycle.equivHomShift.symm x) (show b + a = c by omega)).symm

end CohomologyClass
end CochainComplex.HomComplex
