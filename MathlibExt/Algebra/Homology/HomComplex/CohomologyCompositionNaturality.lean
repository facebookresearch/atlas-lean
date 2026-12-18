/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassComposition

/-!
# Naturality of native cohomology-class composition

Actual degree-zero complex maps commute with the descended composition
at its two endpoints and in the intermediate complex. The original native
precomposition and postcomposition maps are retained. Addition, subtraction
and signs are additive-group operations on the same classes, with no change
of cochain or shifted-composition convention.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v t

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F F' G G' K K' : CochainComplex C ℤ} {a b c : ℤ}

/-- Actual complex precomposition acts on the first input of the descended composition. -/
theorem precompMap_compClass (f : F' ⟶ F) (x : CohomologyClass F G a)
    (y : CohomologyClass G K b) (h : a + b = c) :
    precompMap f (comp x y h) = comp (precompMap f x) y h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  simp only [comp_mk, precompMap_mk]
  congr 1
  ext : 1
  exact (Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom f) x.1 y.1 h).symm

/-- Actual complex postcomposition acts on the second input of the descended composition. -/
theorem postcompMap_compClass (g : K ⟶ K') (x : CohomologyClass F G a)
    (y : CohomologyClass G K b) (h : a + b = c) :
    postcompMap g (comp x y h) = comp x (postcompMap g y) h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  simp only [comp_mk, postcompMap_mk]
  congr 1
  ext : 1
  exact Cochain.comp_assoc_of_third_is_zero_cochain x.1 y.1 (Cochain.ofHom g) h

/-- An actual map of the intermediate complex can be moved between the two original inputs. -/
theorem comp_postcompMap_precompMap (g : G ⟶ G') (x : CohomologyClass F G a)
    (y : CohomologyClass G' K b) (h : a + b = c) :
    comp (postcompMap g x) y h = comp x (precompMap g y) h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  simp only [comp_mk, precompMap_mk, postcompMap_mk]
  congr 1
  ext : 1
  exact Cochain.comp_assoc_of_second_is_zero_cochain x.1 (Cochain.ofHom g) y.1 h

/-- Composition with a fixed class is additive in its first input. -/
def compRightHom (y : CohomologyClass G K b) (h : a + b = c) :
    CohomologyClass F G a →+ CohomologyClass F K c where
  toFun x := comp x y h
  map_zero' := zero_comp y h
  map_add' x x' := add_comp x x' y h

@[simp]
theorem neg_comp (x : CohomologyClass F G a) (y : CohomologyClass G K b) (h : a + b = c) :
    comp (-x) y h = -comp x y h := (compRightHom y h).map_neg x

@[simp]
theorem comp_neg (x : CohomologyClass F G a) (y : CohomologyClass G K b) (h : a + b = c) :
    comp x (-y) h = -comp x y h := (compHom x h).map_neg y

/-- Both native input signs cancel under bilinear cohomology composition. -/
theorem neg_comp_neg (x : CohomologyClass F G a) (y : CohomologyClass G K b) (h : a + b = c) :
    comp (-x) (-y) h = comp x y h := by
  rw [neg_comp, comp_neg, neg_neg]

@[simp]
theorem sub_comp (x x' : CohomologyClass F G a) (y : CohomologyClass G K b) (h : a + b = c) :
    comp (x - x') y h = comp x y h - comp x' y h := (compRightHom y h).map_sub x x'

@[simp]
theorem comp_sub (x : CohomologyClass F G a) (y y' : CohomologyClass G K b) (h : a + b = c) :
    comp x (y - y') h = comp x y h - comp x y' h := (compHom x h).map_sub y y'

/-- Exact original cocycle-class replacements in both variables preserve the composed class. -/
theorem comp_eq_of_mk_eq (x x' : Cocycle F G a) (y y' : Cocycle G K b)
    (hx : mk x = mk x') (hy : mk y = mk y') (h : a + b = c) :
    mk (x.comp y h) = mk (x'.comp y' h) := by
  simpa only [comp_mk] using congrArg₂ (fun u v => comp u v h) hx hy

end Preadditive

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {F F' G G' : CochainComplex C ℤ} {a : ℤ}

/-- The original degree-zero source map is ordinary precomposition of the native shifted reader. -/
theorem toShiftedHom_precompMap (f : F' ⟶ F) (x : CohomologyClass F G a) :
    (precompMap f x).toShiftedHom = DerivedCategory.Q.map f ≫ x.toShiftedHom := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  simp only [precompMap_mk, toShiftedHom_mk, Cocycle.equivHomShift_symm_precomp,
    ShiftedHom.map, Functor.map_comp, Category.assoc]

/-- The original coefficient arrow is the native shifted postcomposition of its derived image. -/
theorem toShiftedHom_postcompMap (g : G ⟶ G') (x : CohomologyClass F G a) :
    (postcompMap g x).toShiftedHom = x.toShiftedHom ≫ (DerivedCategory.Q.map g)⟦a⟧' := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  simp only [postcompMap_mk, toShiftedHom_mk]
  rw [Cocycle.equivHomShift_symm_postcomp,
    ← ShiftedHom.comp_mk₀ (Cocycle.equivHomShift.symm x) 0 rfl g,
    ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]

end Derived

end CochainComplex.HomComplex.CohomologyClass
