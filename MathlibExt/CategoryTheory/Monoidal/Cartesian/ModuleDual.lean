/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomRepresentability

/-!
# Internal module duals

The internal linear dual is the native equalizer of linear maps into the regular module. For
fixed modules, its contravariant maps, isomorphisms and evaluation equations require only the
three closed source objects for each module and the two defining dual equalizers. The all-modules
functor assumes Cartesian closed structure and equalizers throughout the ambient category.

Evaluation retains arbitrary parameter objects and the actual inverse of a module isomorphism.
The dual is an object of the ambient category; a pointwise module on it is a separate construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [BraidedCategory C] {R : C} [RingObj R]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and the defining equalizer into `regular R`, the internal dual is the native
object `linearHom M (regular R)` of linear maps from `M` into its scalar ring. -/
abbrev dual (R : C) [RingObj R] (M : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M (regular R)) (lawRhs M (regular R))] : C :=
  linearHom M (regular R)

section Functor

variable [MonoidalClosed C] [HasEqualizers C]

/-- For an internal ring `R` in a braided Cartesian closed category with equalizers, dualization
is the functor `(ModuleObjCat R)ᵒᵖ ⥤ C` with objects `dual R M.unop` and maps
`precomp f.unop (regular R)`. It preserves identities and reverses composition of module maps. -/
@[simps]
def dualFunctor (R : C) [RingObj R] : (ModuleObjCat R)ᵒᵖ ⥤ C where
  obj M := dual R M.unop
  map f := precomp f.unop (regular R)
  map_id M := precomp_id M.unop (regular R)
  map_comp f g := precomp_comp g.unop f.unop

end Functor

section FixedModules

variable {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (lawLhs M (regular R)) (lawRhs M (regular R))]
  [HasEqualizer (lawLhs N (regular R)) (lawRhs N (regular R))]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. An isomorphism `e : M ≅ N` gives `dual R N ≅ dual R M` with forward map
`precomp e.hom (regular R)` and inverse map `precomp e.inv (regular R)`. -/
def dualIso (e : M ≅ N) : dual R N ≅ dual R M := precompIso e (regular R)

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. For `h : M ⟶ N` and `a : P ⟶ dual R N`, the fixed dual map satisfies
`(M.X ◁ (a ≫ precomp h (regular R))) ≫ evaluation M (regular R)` equal to
`(h.hom ⊗ₘ a) ≫ evaluation N (regular R)`. -/
theorem dualEvaluation_precomp (h : M ⟶ N) {P : C} (a : P ⟶ dual R N) :
    (M.X ◁ (a ≫ precomp h (regular R))) ≫ evaluation M (regular R) =
      (h.hom ⊗ₘ a) ≫ evaluation N (regular R) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluation_precomp]
  simp only [MonoidalCategory.tensorHom_def', Category.assoc]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. For `h : M ⟶ N`, `a : P ⟶ dual R N`, `c : P ⟶ dual R M` satisfying
`c = a ≫ precomp h (regular R)`, the evaluation diagram satisfies
`(M.X ◁ c) ≫ evaluation M (regular R) = (h.hom ⊗ₘ a) ≫ evaluation N (regular R)`. -/
theorem dualCompositeEvaluation (h : M ⟶ N) {P : C}
    (a : P ⟶ dual R N) (c : P ⟶ dual R M) (hc : c = a ≫ precomp h (regular R)) :
    (M.X ◁ c) ≫ evaluation M (regular R) =
      (h.hom ⊗ₘ a) ≫ evaluation N (regular R) := by
  rw [hc]
  exact dualEvaluation_precomp h a

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. For `h : M ⟶ N`, `a : P ⟶ dual R N`, `c : P ⟶ dual R M` satisfying
`c = a ≫ precomp h (regular R)`, and `v : A ⟶ M.X`, `d : A ⟶ P`, the value equation is
`evaluationPoints M (regular R) v (d ≫ c)` equal to
`evaluationPoints N (regular R) (v ≫ h.hom) (d ≫ a)`. -/
theorem dualCompositeEvaluation_points (h : M ⟶ N) {P A : C}
    (a : P ⟶ dual R N) (c : P ⟶ dual R M) (hc : c = a ≫ precomp h (regular R))
    (v : A ⟶ M.X) (d : A ⟶ P) :
    evaluationPoints M (regular R) v (d ≫ c) =
      evaluationPoints N (regular R) (v ≫ h.hom) (d ≫ a) := by
  rw [hc, ← Category.assoc]
  exact evaluationPoints_precomp h (regular R) v (d ≫ a)

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. For `e : M ≅ N`, `v : A ⟶ M.X`, `d : A ⟶ dual R M`, the actual inverse dual restores
values: `evaluationPoints N (regular R) (v ≫ e.hom.hom) (d ≫ (dualIso e).inv)` equals
`evaluationPoints M (regular R) v d`. -/
theorem evaluationPoints_inverse_dualIso (e : M ≅ N)
    {A : C} (v : A ⟶ M.X) (d : A ⟶ dual R M) :
    evaluationPoints N (regular R) (v ≫ e.hom.hom) (d ≫ (dualIso e).inv) =
      evaluationPoints M (regular R) v d := by
  change evaluationPoints N (regular R) (v ≫ e.hom.hom)
    (d ≫ precomp e.inv (regular R)) = _
  rw [evaluationPoints_precomp]
  simp only [Category.assoc, ← comp_hom, e.hom_inv_id, id_hom, Category.comp_id]

end FixedModules

end CategoryTheory.ModuleObjCat
