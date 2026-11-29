/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.Coresolution
public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizedInjectiveResolution
public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# The actual opposite adjunction bar behind a monad coresolution

The opposite monad of an adjunction is the comonad of its native opposite adjunction.
The opposite of the existing coaugmented monad coresolution has the original comonadic
bar, with identity simplex and point comparisons. Its native after-right-adjoint extra
degeneracy supplies the codegeneracy of the coaugmented coresolution after the left adjoint.
No new simplex operators or contraction equations are assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology Opposite

universe uC vC uD vD

namespace CategoryTheory.Monad

variable {C : Type uC} [Category.{vC} C]

/-- Native opposite adjunction and existing opposite-monad construction have the same
underlying functor, counit and comultiplication. -/
theorem adjunctionOppositeComonad_eq {D : Type uD} [Category.{vD} D]
    {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) :
    Monad.op adj.toMonad = adj.op.toComonad := by
  rfl

variable [Abelian C]

/-- Opposite of the actual monad coresolution is the same published comonadic bar.
The comparison retains every original simplex and coaugmentation map. -/
def oppositeCoresolutionBarIso (T : Monad C) (M : C) :
    NormalizedCoaugmentation.oppositeAugmented (coresolutionAugmented T M) ≅
      Comonad.resolutionAugmented (Monad.op T) (op M) := by
  refine Comma.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => ?_))
    (Iso.refl _) ?_
  · simp only [Category.id_comp, Category.comp_id]
    rfl
  · ext Δ
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    rfl

/-- The point comparison is the identity on the opposite original object. -/
@[simp]
theorem oppositeCoresolutionBarIso_hom_right (T : Monad C) (M : C) :
    (oppositeCoresolutionBarIso T M).hom.right = 𝟙 _ := rfl

/-- The original simplex comparison uses the identity in every degree. -/
@[simp]
theorem oppositeCoresolutionBarIso_hom_left_app (T : Monad C) (M : C)
    (n : SimplexCategoryᵒᵖ) :
    (oppositeCoresolutionBarIso T M).hom.left.app n = 𝟙 _ := rfl

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {F : C ⥤ D} {R : D ⥤ C} [F.Additive]

/-- The native opposite adjunction supplies the actual extra codegeneracy after F.
The given coresolution is transported through its canonical bar comparison. -/
def adjunctionCoresolutionExtraCodegeneracy (adj : F ⊣ R) (M : C) :
    NormalizedCoaugmentation.MappedExtraCodegeneracy F
      (coresolutionAugmented adj.toMonad M) := by
  let e : NormalizedCoaugmentation.oppositeAugmented
      (coresolutionAugmented adj.toMonad M) ≅
        Comonad.resolutionAugmented adj.op.toComonad (op M) :=
    oppositeCoresolutionBarIso adj.toMonad M ≪≫
      eqToIso (congrArg (fun G => Comonad.resolutionAugmented G (op M))
        (adjunctionOppositeComonad_eq adj))
  let W := (SimplicialObject.Augmented.whiskering Cᵒᵖ Dᵒᵖ).obj F.op
  exact SimplicialObject.Augmented.ExtraDegeneracy.ofIso (W.mapIso e).symm
    (adj.op.resolutionExtraDegeneracy (op M))

end CategoryTheory.Monad

end
