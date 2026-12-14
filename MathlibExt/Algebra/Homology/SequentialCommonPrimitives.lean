/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CountableEpiRefinement
public import MathlibExt.Algebra.Homology.FiniteCycleBoundaryCorrection
public import MathlibExt.Algebra.Homology.SequentialPrimitiveDefect

/-!
# All finite primitives on one native epimorphic cover

Each vanishing finite cycle class has a native boundary cover. Exact products
refine their countable family to one epimorphism and transport every finite
primitive onto that same source. Compatibility is measured separately by the
actual cycle-valued Roos discrepancy.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex.SequentialCommonPrimitives

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) {U : C}
    (X : (Functor.const ℕᵒᵖ).obj U ⟶ T ⋙ cyclesFunctor C (.up ℤ) (n + 1))
    (hX : ∀ m : ℕ, X.app (op m) ≫ (T.obj (op m)).homologyπ (n + 1) = 0)

def finiteCover (m : ℕ) : C :=
  FiniteBoundaryCorrection.cover (T.obj (op m)) n (n + 1) (X.app (op m)) (hX m)

def finiteProjection (m : ℕ) : finiteCover T n X hX m ⟶ U :=
  FiniteBoundaryCorrection.coverMap (T.obj (op m)) n (n + 1) (X.app (op m)) (hX m)

local instance finiteProjection_epi (m : ℕ) : Epi (finiteProjection T n X hX m) :=
  FiniteBoundaryCorrection.coverMap_epi (T.obj (op m)) n (n + 1)
    ((ComplexShape.up ℤ).prev_eq' (by rfl)) (X.app (op m)) (hX m)

def obj : C :=
  CountableEpiRefinement.obj (finiteCover T n X hX) (finiteProjection T n X hX)

def projection : obj T n X hX ⟶ U :=
  CountableEpiRefinement.projection (finiteCover T n X hX) (finiteProjection T n X hX)

instance projection_epi : Epi (projection T n X hX) := by
  dsimp only [projection]
  infer_instance

def primitive (m : ℕ) : obj T n X hX ⟶ (T.obj (op m)).X n :=
  CountableEpiRefinement.coordinate (finiteCover T n X hX) (finiteProjection T n X hX) m ≫
    FiniteBoundaryCorrection.primitive (T.obj (op m)) n (n + 1) (X.app (op m)) (hX m)

/-- Every primitive uses this SAME epimorphic source, with its original finite cycle. -/
@[reassoc]
theorem primitive_projection (m : ℕ) :
    primitive T n X hX m ≫ (T.obj (op m)).d n (n + 1) =
      projection T n X hX ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1) := by
  simp only [primitive, projection, Category.assoc,
    FiniteBoundaryCorrection.primitive_projection,
    CountableEpiRefinement.coordinate_projection_assoc]

/-- The common finite family has a genuine native cycle-tower obstruction. -/
def obstruction : obj T n X hX ⟶ sequentialLimOne (SequentialPrimitiveDefect.cycleTower T n) :=
  SequentialPrimitiveDefect.obstruction T n X (projection T n X hX)
    (primitive T n X hX) (primitive_projection T n X hX)

end HomologicalComplex.SequentialCommonPrimitives
