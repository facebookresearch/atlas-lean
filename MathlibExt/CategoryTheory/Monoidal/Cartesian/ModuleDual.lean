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

The internal linear dual is the equalizer object of linear maps into the regular module.
It is contravariant in the module, and its evaluation equations retain arbitrary parameter
objects and the actual inverse of a module isomorphism. For fixed modules, `dualIso` and its
inverse evaluation equation need only the three closed source objects of each module and the two
defining dual equalizers; the functor and its evaluation equations assume Cartesian closed
structure and equalizers throughout. This file constructs the dual as an object of the ambient
category; a module structure on that object is a separate construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [BraidedCategory C] {R : C} [RingObj R]

/-- The internal object of linear maps from a module into its scalar ring. -/
abbrev dual (R : C) [RingObj R] (M : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M (regular R)) (lawRhs M (regular R))] : C :=
  linearHom M (regular R)

section FixedModules

variable {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (lawLhs M (regular R)) (lawRhs M (regular R))]
  [HasEqualizer (lawLhs N (regular R)) (lawRhs N (regular R))]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. For `e : M ≅ N`, construct the contravariant isomorphism `dual R N ≅ dual R M`. Its
forward map is `precomp e.hom (regular R)`, and its inverse map is `precomp e.inv (regular R)`. -/
def dualIso (e : M ≅ N) : dual R N ≅ dual R M := precompIso e (regular R)

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers for `M,N`
exist. For `e : M ≅ N`, `v : A ⟶ M.X` and `d : A ⟶ dual R M`, the actual inverse dual restores
evaluation:
`evaluationPoints N (regular R) (v ≫ e.hom.hom) (d ≫ (dualIso e).inv) = evaluationPoints M
(regular R) v d`. -/
theorem evaluationPoints_inverse_dualIso (e : M ≅ N)
    {A : C} (v : A ⟶ M.X) (d : A ⟶ dual R M) :
    evaluationPoints N (regular R) (v ≫ e.hom.hom) (d ≫ (dualIso e).inv) =
      evaluationPoints M (regular R) v d := by
  change evaluationPoints N (regular R) (v ≫ e.hom.hom)
    (d ≫ precomp e.inv (regular R)) = _
  rw [evaluationPoints_precomp]
  simp only [Category.assoc, ← comp_hom, e.hom_inv_id, id_hom, Category.comp_id]

end FixedModules

variable [MonoidalClosed C] [HasEqualizers C]

/-- Internal linear dualization is a contravariant functor into the ambient category. -/
@[simps]
def dualFunctor (R : C) [RingObj R] : (ModuleObjCat R)ᵒᵖ ⥤ C where
  obj M := dual R M.unop
  map f := precomp f.unop (regular R)
  map_id M := precomp_id M.unop (regular R)
  map_comp f g := precomp_comp g.unop f.unop

/-- For `h : M ⟶ N` and `a : P ⟶ dual R N`, evaluation through the actual dual-functor map
satisfies:
`(M.X ◁ (a ≫ (dualFunctor R).map h.op)) ≫ evaluation M (regular R) = (h.hom ⊗ₘ a) ≫
evaluation N (regular R)`. -/
theorem dualEvaluation_precomp {M N : ModuleObjCat R} (h : M ⟶ N) {P : C}
    (a : P ⟶ dual R N) :
    (M.X ◁ (a ≫ (dualFunctor R).map h.op)) ≫ evaluation M (regular R) =
      (h.hom ⊗ₘ a) ≫ evaluation N (regular R) := by
  change (M.X ◁ (a ≫ precomp h (regular R))) ≫ evaluation M (regular R) = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluation_precomp]
  simp only [MonoidalCategory.tensorHom_def', Category.assoc]

/-- For `h : M ⟶ N`, `a : P ⟶ dual R N` and `c : P ⟶ dual R M`, assume
`hc : c = a ≫ (dualFunctor R).map h.op`. Then the complete evaluation diagram is:
`(M.X ◁ c) ≫ evaluation M (regular R) = (h.hom ⊗ₘ a) ≫ evaluation N (regular R)`.

This form of `dualEvaluation_precomp` uses the factorization `hc` to name the canonical
composite as `c`. -/
theorem dualCompositeEvaluation {M N : ModuleObjCat R} (h : M ⟶ N) {P : C}
    (a : P ⟶ dual R N) (c : P ⟶ dual R M)
    (hc : c = a ≫ (dualFunctor R).map h.op) :
    (M.X ◁ c) ≫ evaluation M (regular R) =
      (h.hom ⊗ₘ a) ≫ evaluation N (regular R) := by
  rw [hc]
  exact dualEvaluation_precomp h a

/-- For `h : M ⟶ N`, `a : P ⟶ dual R N` and `c : P ⟶ dual R M`, assume
`hc : c = a ≫ (dualFunctor R).map h.op`. For `v : A ⟶ M.X` and `d : A ⟶ P`, the
complete-family equation is:
`evaluationPoints M (regular R) v (d ≫ c) = evaluationPoints N (regular R) (v ≫ h.hom) (d ≫
a)`.

The factorization `hc` reduces this form to `evaluationPoints_precomp h (regular R)` applied
to the family `d ≫ a`. -/
theorem dualCompositeEvaluation_points {M N : ModuleObjCat R} (h : M ⟶ N) {P A : C}
    (a : P ⟶ dual R N) (c : P ⟶ dual R M)
    (hc : c = a ≫ (dualFunctor R).map h.op)
    (v : A ⟶ M.X) (d : A ⟶ P) :
    evaluationPoints M (regular R) v (d ≫ c) =
      evaluationPoints N (regular R) (v ≫ h.hom) (d ≫ a) := by
  have hc' : c = a ≫ precomp h (regular R) := hc
  rw [hc', ← Category.assoc]
  exact evaluationPoints_precomp h (regular R) v (d ≫ a)

end CategoryTheory.ModuleObjCat
