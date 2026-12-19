/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Actual adjunction maps on homological complexes

An adjunction between additive functors acts componentwise on complexes
of any fixed shape. The original hom equivalence and its two naturality
laws give the actual complex-map equivalence; the native adjunction
constructor supplies its unit and counit. Every component is the original
unit or counit, with independent object and morphism universes.

For cochain complexes, native functorial mapping of a homotopy followed
by the actual unit or counit transposes that homotopy. Neither exactness
nor a chosen zero homotopy is needed for this interface. Exactness enters
only when an acyclic test is sent to the left-adjoint category.
-/

@[expose] public noncomputable section

universe uC vC uD vD uI

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} [R.Additive] (adj : L ⊣ R)
  {I : Type uI} (c : ComplexShape I)

local instance : L.Additive := adj.left_adjoint_additive

private def transposeComplexMap {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (f : (L.mapHomologicalComplex c).obj K ⟶ J) : K ⟶ (R.mapHomologicalComplex c).obj J where
  f i := adj.homEquiv (K.X i) (J.X i) (f.f i)
  comm' i j _ := by
    change adj.homEquiv _ _ (f.f i) ≫ R.map (J.d i j) =
      K.d i j ≫ adj.homEquiv _ _ (f.f j)
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, f.comm]

private def inverseTransposeComplexMap {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (g : K ⟶ (R.mapHomologicalComplex c).obj J) : (L.mapHomologicalComplex c).obj K ⟶ J where
  f i := (adj.homEquiv (K.X i) (J.X i)).symm (g.f i)
  comm' i j _ := by
    apply (adj.homEquiv (K.X i) (J.X j)).injective
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact g.comm i j

/-- The actual componentwise hom equivalence on maps of complexes. -/
def complexHomEquiv (K : HomologicalComplex C c) (J : HomologicalComplex D c) :
    ((L.mapHomologicalComplex c).obj K ⟶ J) ≃ (K ⟶ (R.mapHomologicalComplex c).obj J) where
  toFun := transposeComplexMap adj c
  invFun := inverseTransposeComplexMap adj c
  left_inv f := by
    ext i
    exact (adj.homEquiv _ _).symm_apply_apply (f.f i)
  right_inv g := by
    ext i
    exact (adj.homEquiv _ _).apply_symm_apply (g.f i)

@[simp]
theorem complexHomEquiv_f {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (f : (L.mapHomologicalComplex c).obj K ⟶ J) (i : I) :
    (complexHomEquiv adj c K J f).f i = adj.homEquiv (K.X i) (J.X i) (f.f i) := rfl

@[simp]
theorem complexHomEquiv_symm_f {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (g : K ⟶ (R.mapHomologicalComplex c).obj J) (i : I) :
    ((complexHomEquiv adj c K J).symm g).f i =
      (adj.homEquiv (K.X i) (J.X i)).symm (g.f i) := rfl

@[simp]
theorem complexHomEquiv_zero (K : HomologicalComplex C c) (J : HomologicalComplex D c) :
    complexHomEquiv adj c K J 0 = 0 := by
  ext i
  exact adj.homAddEquiv_zero _ _

/-- Complex-level naturality in the actual input complex map. -/
@[reassoc]
theorem complexHomEquiv_naturality_left_symm
    {K K' : HomologicalComplex C c} {J : HomologicalComplex D c}
    (a : K' ⟶ K) (g : K ⟶ (R.mapHomologicalComplex c).obj J) :
    (complexHomEquiv adj c K' J).symm (a ≫ g) =
      (L.mapHomologicalComplex c).map a ≫ (complexHomEquiv adj c K J).symm g := by
  ext i
  exact adj.homEquiv_naturality_left_symm (a.f i) (g.f i)

/-- Complex-level naturality in the actual target complex map. -/
@[reassoc]
theorem complexHomEquiv_naturality_right
    {K : HomologicalComplex C c} {J J' : HomologicalComplex D c}
    (f : (L.mapHomologicalComplex c).obj K ⟶ J) (a : J ⟶ J') :
    complexHomEquiv adj c K J' (f ≫ a) =
      complexHomEquiv adj c K J f ≫ (R.mapHomologicalComplex c).map a := by
  ext i
  exact adj.homEquiv_naturality_right (f.f i) (a.f i)

/-- The actual induced adjunction on complexes of a fixed shape. -/
def mapHomologicalComplex : L.mapHomologicalComplex c ⊣ R.mapHomologicalComplex c :=
  Adjunction.mkOfHomEquiv
    { homEquiv := complexHomEquiv adj c
      homEquiv_naturality_left_symm := complexHomEquiv_naturality_left_symm adj c
      homEquiv_naturality_right := complexHomEquiv_naturality_right adj c }

@[simp]
theorem mapHomologicalComplex_homEquiv (K : HomologicalComplex C c) (J : HomologicalComplex D c) :
    (mapHomologicalComplex adj c).homEquiv K J = complexHomEquiv adj c K J :=
  Adjunction.mkOfHomEquiv_homEquiv _

/-- Every component of the complex unit is the original adjunction unit. -/
@[simp]
theorem mapHomologicalComplex_unit_f (K : HomologicalComplex C c) (i : I) :
    ((mapHomologicalComplex adj c).unit.app K).f i = adj.unit.app (K.X i) := by
  change adj.homEquiv _ _ (𝟙 (L.obj (K.X i))) = _
  rw [adj.homEquiv_unit, R.map_id, Category.comp_id]

/-- Every component of the complex counit is the original adjunction counit. -/
@[simp]
theorem mapHomologicalComplex_counit_f (J : HomologicalComplex D c) (i : I) :
    ((mapHomologicalComplex adj c).counit.app J).f i = adj.counit.app (J.X i) := by
  change (adj.homEquiv _ _).symm (𝟙 (R.obj (J.X i))) = _
  rw [adj.homEquiv_counit, L.map_id, Category.id_comp]

/-- The complex-map equivalence is additive by the existing native
additive adjunction API, with the SAME hom equivalence. -/
def complexHomAddEquiv (K : HomologicalComplex C c) (J : HomologicalComplex D c) :
    ((L.mapHomologicalComplex c).obj K ⟶ J) ≃+ (K ⟶ (R.mapHomologicalComplex c).obj J) :=
  (mapHomologicalComplex adj c).homAddEquiv K J

@[simp]
theorem complexHomAddEquiv_f {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (f : (L.mapHomologicalComplex c).obj K ⟶ J) (i : I) :
    (complexHomAddEquiv adj c K J f).f i = adj.homEquiv (K.X i) (J.X i) (f.f i) := by
  rw [complexHomAddEquiv, Adjunction.homAddEquiv_apply, mapHomologicalComplex_homEquiv]
  rfl

section CochainHomotopies

variable {K : CochainComplex C ℤ} {J : CochainComplex D ℤ}

/-- Transpose an actual cochain homotopy by mapping it through R and
precomposing the actual complex unit. Native equality homotopies retain
the exact transposed maps. -/
def transposeCochainHomotopy
    {f g : (L.mapHomologicalComplex (.up ℤ)).obj K ⟶ J} (h : Homotopy f g) :
    Homotopy (complexHomEquiv adj (.up ℤ) K J f) (complexHomEquiv adj (.up ℤ) K J g) := by
  let a := mapHomologicalComplex adj (.up ℤ)
  have H := (R.mapHomotopy h).compLeft (a.unit.app K)
  simpa only [a, mapHomologicalComplex_homEquiv] using
    (Homotopy.ofEq (a.homEquiv_unit f)).trans
      (H.trans (Homotopy.ofEq (a.homEquiv_unit g).symm))

/-- Inverse transposition maps the actual cochain homotopy through L
and postcomposes the actual counit; no zero homotopy is chosen. -/
def inverseTransposeCochainHomotopy
    {f g : K ⟶ (R.mapHomologicalComplex (.up ℤ)).obj J} (h : Homotopy f g) :
    Homotopy ((complexHomEquiv adj (.up ℤ) K J).symm f)
      ((complexHomEquiv adj (.up ℤ) K J).symm g) := by
  let a := mapHomologicalComplex adj (.up ℤ)
  have H := (L.mapHomotopy h).compRight (a.counit.app J)
  simpa only [a, mapHomologicalComplex_homEquiv] using
    (Homotopy.ofEq (a.homEquiv_counit f)).trans
      (H.trans (Homotopy.ofEq (a.homEquiv_counit g).symm))

end CochainHomotopies

end CategoryTheory.Adjunction
