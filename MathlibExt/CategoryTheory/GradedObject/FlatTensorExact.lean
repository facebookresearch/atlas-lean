/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TensorComplexExact
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import MathlibExt.CategoryTheory.GradedObject.Preadditive
public import Mathlib.CategoryTheory.Limits.Pi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Exact tensor functors on nonnegative graded modules

The native zero-differential functor and component evaluations identify
short exact graded sequences with pointwise short exact sequences.
Tensoring by a graded module with flat components is exact, by the
already established exactness of its zero-differential chain tensor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace CategoryTheory.GradedObject

section Pointwise

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev degrees : ChainComplex C ℕ ⥤ GradedObject ℕ C :=
  Functor.pi' (fun n => HomologicalComplex.eval C (ComplexShape.down ℕ) n)

private instance degrees_zero : (degrees (C := C)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private instance eval_finiteLimits (n : ℕ) :
    PreservesFiniteLimits (GradedObject.eval (C := C) n) where
  preservesFiniteLimits J := by
    intro _ _
    change PreservesLimitsOfShape J
      ((piEquivalenceFunctorDiscrete ℕ C).functor ⋙ (evaluation (Discrete ℕ) C).obj ⟨n⟩)
    infer_instance

private instance eval_finiteColimits (n : ℕ) :
    PreservesFiniteColimits (GradedObject.eval (C := C) n) where
  preservesFiniteColimits J := by
    intro _ _
    change PreservesColimitsOfShape J
      ((piEquivalenceFunctorDiscrete ℕ C).functor ⋙ (evaluation (Discrete ℕ) C).obj ⟨n⟩)
    infer_instance

private instance degrees_finiteLimits : PreservesFiniteLimits (degrees (C := C)) where
  preservesFiniteLimits J := by
    intro _ _
    let E := (piEquivalenceFunctorDiscrete ℕ C).functor
    letI : PreservesLimitsOfShape J (degrees (C := C) ⋙ E) := by
      apply preservesLimitsOfShape_of_evaluation _ J
      intro ⟨n⟩
      change PreservesLimitsOfShape J (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves (degrees (C := C)) E

private instance degrees_finiteColimits : PreservesFiniteColimits (degrees (C := C)) where
  preservesFiniteColimits J := by
    intro _ _
    let E := (piEquivalenceFunctorDiscrete ℕ C).functor
    letI : PreservesColimitsOfShape J (degrees (C := C) ⋙ E) := by
      apply preservesColimitsOfShape_of_evaluation _ J
      intro ⟨n⟩
      change PreservesColimitsOfShape J (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
      infer_instance
    exact preservesColimitsOfShape_of_reflects_of_preserves (degrees (C := C)) E

/-- A nonnegative graded short complex is short exact when each actual component is. -/
theorem shortExact_of_components (S : ShortComplex (GradedObject ℕ C))
    (hS : ∀ n : ℕ, (S.map (GradedObject.eval (C := C) n)).ShortExact) : S.ShortExact := by
  let Z := HomologicalComplex.zeroDifferentialFunctor (C := C) (ComplexShape.down ℕ)
  letI : Z.PreservesZeroMorphisms := ⟨fun _ _ => by
    apply HomologicalComplex.hom_ext
    intro n
    rfl⟩
  have hZ : (S.map Z).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact hS n
  have h := hZ.map_of_exact (degrees (C := C))
  change S.ShortExact at h
  exact h

end Pointwise

section Modules

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- Flat actual graded components make the native graded tensor preserve short exact sequences. -/
theorem tensorRight_map_shortExact_of_flat_components
    (S : ShortComplex (GradedObject ℕ MC)) (hS : S.ShortExact)
    (B : GradedObject ℕ MC) (hB : ∀ n : ℕ, Module.Flat R (B n)) :
    (S.map (tensorRight B)).ShortExact := by
  let Z := HomologicalComplex.zeroDifferentialFunctor (C := MC) (ComplexShape.down ℕ)
  letI : Z.PreservesZeroMorphisms := ⟨fun _ _ => by
    apply HomologicalComplex.hom_ext
    intro n
    rfl⟩
  have hZ : (S.map Z).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact hS.map_of_exact (GradedObject.eval (C := MC) n)
  have hT := HomologicalComplex.tensorRight_map_shortExact_of_flat_terms
    (S.map Z) hZ (Z.obj B) hB
  have h := hT.map_of_exact (degrees (C := MC))
  change (S.map (tensorRight B)).ShortExact at h
  exact h

/-- The canonical graded right-tensor functor is left exact for flat components. -/
theorem tensorRight_preservesFiniteLimits_of_flat_components
    (B : GradedObject ℕ MC) (hB : ∀ n : ℕ, Module.Flat R (B n)) :
    PreservesFiniteLimits (tensorRight B) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S hS
  have h := tensorRight_map_shortExact_of_flat_components S hS B hB
  exact ⟨h.exact, h.mono_f⟩

end Modules

end CategoryTheory.GradedObject
