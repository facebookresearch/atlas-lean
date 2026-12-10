/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Preservation by additive mixed-complex functors

Degree evaluation detects the universal properties constructed in Limits
and Colimits. Thus an additive functor preserves a shape of mixed limits
or colimits whenever it preserves that shape in the coefficient category.
Finite coproducts exist under the original finite-coproduct condition;
preservation of those sums follows from additivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MixedComplex

universe v vE vJ u uE uJ

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {E : Type uE} [Category.{vE} E] {J : Type uJ} [Category.{vJ} J]

/-- Preservation of every original degree cone implies preservation of
the mixed cone. -/
theorem preservesLimitsOfShape_of_eval (G : E ⥤ MixedComplex C)
    (hG : ∀ n : ℕ, PreservesLimitsOfShape J (G ⋙ evaluation C n)) :
    PreservesLimitsOfShape J G := by
  letI (n : ℕ) : PreservesLimitsOfShape J (G ⋙ evaluation C n) := hG n
  exact ⟨fun {_} => ⟨fun hc => ⟨isLimitOfEval _ (fun n =>
    (isLimitOfPreserves (G ⋙ evaluation C n) hc).ofIsoLimit
      (Functor.mapConeMapCone (H := G) (H' := evaluation C n) _).symm)⟩⟩⟩

/-- Preservation of every original degree cocone implies preservation of
the mixed cocone. -/
theorem preservesColimitsOfShape_of_eval (G : E ⥤ MixedComplex C)
    (hG : ∀ n : ℕ, PreservesColimitsOfShape J (G ⋙ evaluation C n)) :
    PreservesColimitsOfShape J G := by
  letI (n : ℕ) : PreservesColimitsOfShape J (G ⋙ evaluation C n) := hG n
  exact ⟨fun {_} => ⟨fun hc => ⟨isColimitOfEval _ (fun n =>
    (isColimitOfPreserves (G ⋙ evaluation C n) hc).ofIsoColimit
      (Functor.mapCoconeMapCocone (H := G) (H' := evaluation C n) _).symm)⟩⟩⟩

instance instHasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (MixedComplex C) :=
  ⟨fun _ _ => inferInstance⟩

instance instHasFiniteColimits [HasFiniteColimits C] : HasFiniteColimits (MixedComplex C) :=
  ⟨fun _ _ => inferInstance⟩

instance instHasFiniteProducts [HasFiniteProducts C] : HasFiniteProducts (MixedComplex C) :=
  ⟨fun _ => inferInstance⟩

instance instHasFiniteCoproducts [HasFiniteCoproducts C] : HasFiniteCoproducts (MixedComplex C) :=
  ⟨fun _ => inferInstance⟩

/-- The actual finite mixed coproducts are finite biproducts in the original
preadditive mixed category. -/
instance instHasFiniteBiproducts [HasFiniteCoproducts C] :
    HasFiniteBiproducts (MixedComplex C) := HasFiniteBiproducts.of_hasFiniteCoproducts

noncomputable instance instUnderlyingPreservesFiniteLimits [HasFiniteLimits C] :
    PreservesFiniteLimits (underlyingFunctor C) := ⟨fun _ _ _ => inferInstance⟩

noncomputable instance instUnderlyingPreservesFiniteColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (underlyingFunctor C) := ⟨fun _ _ _ => inferInstance⟩

noncomputable instance instEvaluationPreservesFiniteLimits [HasFiniteLimits C] (n : ℕ) :
    PreservesFiniteLimits (evaluation C n) := ⟨fun _ _ _ => inferInstance⟩

noncomputable instance instEvaluationPreservesFiniteColimits [HasFiniteColimits C] (n : ℕ) :
    PreservesFiniteColimits (evaluation C n) := ⟨fun _ _ _ => inferInstance⟩

end MixedComplex

namespace CategoryTheory.Functor

universe v₁ v₂ vJ u₁ u₂ uJ

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {J : Type uJ} [Category.{vJ} J]
  (F : C ⥤ D) [F.Additive]

/-- The degree functor retains the literal mapped coefficient functor. -/
theorem mapMixedComplex_comp_evaluation (n : ℕ) :
    F.mapMixedComplex ⋙ MixedComplex.evaluation D n = MixedComplex.evaluation C n ⋙ F := rfl

/-- Actual coefficient-limit preservation lifts to mixed complexes. -/
noncomputable instance instMapMixedComplexPreservesLimitsOfShape
    [HasLimitsOfShape J C] [PreservesLimitsOfShape J F] :
    PreservesLimitsOfShape J F.mapMixedComplex :=
  MixedComplex.preservesLimitsOfShape_of_eval _ (fun n => by
    rw [mapMixedComplex_comp_evaluation]
    infer_instance)

/-- Actual coefficient-colimit preservation lifts to mixed complexes. -/
noncomputable instance instMapMixedComplexPreservesColimitsOfShape
    [HasColimitsOfShape J C] [PreservesColimitsOfShape J F] :
    PreservesColimitsOfShape J F.mapMixedComplex :=
  MixedComplex.preservesColimitsOfShape_of_eval _ (fun n => by
    rw [mapMixedComplex_comp_evaluation]
    infer_instance)

noncomputable instance instMapMixedComplexPreservesFiniteLimits
    [HasFiniteLimits C] [PreservesFiniteLimits F] : PreservesFiniteLimits F.mapMixedComplex :=
  ⟨fun _ _ _ => inferInstance⟩

noncomputable instance instMapMixedComplexPreservesFiniteColimits
    [HasFiniteColimits C] [PreservesFiniteColimits F] : PreservesFiniteColimits F.mapMixedComplex :=
  ⟨fun _ _ _ => inferInstance⟩

/-- When the coefficient functor is exact, its mixed functor preserves the
native kernel/cokernel homology data. This does not assert exactness of
arbitrary scalar extension. -/
noncomputable instance instMapMixedComplexPreservesHomology
    [HasFiniteLimits C] [HasFiniteColimits C]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : F.mapMixedComplex.PreservesHomology :=
  inferInstance

end CategoryTheory.Functor
