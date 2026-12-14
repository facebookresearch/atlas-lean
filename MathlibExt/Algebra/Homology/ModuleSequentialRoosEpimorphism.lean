/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialComplexRoos
public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleSequentialDifferenceEpimorphism

/-!
# The native complex Roos sequence from epimorphic module transitions

Evaluation preserves the original countable products. The element-lift
epimorphism of the degreewise difference therefore earns the epimorphism of
the complex difference. No degreewise linear sections are supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex.SequentialRoosEpimorphism

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance towerHasLimit : HasLimit T :=
  hasLimit_of_sequential_product_and_kernel T

/-- The original limit inclusion and difference form a short exact sequence
as soon as the ACTUAL complex difference is epic. -/
def shortExact [Epi (sequentialDifference T)] :
    (sequentialLimitShortComplex T).ShortExact where
  exact := sequentialLimitShortComplex_exact T
  mono_f := inferInstance
  epi_g := inferInstance

end General

section Modules

variable {R : Type u} [Ring R]
    (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)

local instance moduleTowerHasLimit : HasLimit T :=
  hasLimit_of_sequential_product_and_kernel T

/-- Epimorphic original transition components earn the complex Roos epimorphism. -/
theorem module_difference_epi
    (hT : ∀ (m : ℕ) (i : ℤ), Epi ((T.map (homOfLE (Nat.le_succ m)).op).f i)) :
    Epi (sequentialDifference T) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  let E := HomologicalComplex.eval (ModuleCat R) (.up ℤ) i
  let e := PreservesProduct.iso E (fun m : ℕ => T.obj (op m))
  have he : (sequentialDifference T).f i ≫ e.hom =
      e.hom ≫ sequentialDifference (T ⋙ E) := by
    apply Pi.hom_ext
    intro m
    simp only [e, PreservesProduct.iso_hom, Category.assoc, piComparison_comp_π,
      sequentialDifference_π]
    change E.map (sequentialDifference T) ≫ E.map (Pi.π (fun m : ℕ => T.obj (op m)) m) = _
    rw [← Functor.map_comp, sequentialDifference_π, Functor.map_sub, Functor.map_comp,
      Preadditive.comp_sub, piComparison_comp_π, piComparison_comp_π_assoc]
  haveI : Epi (sequentialDifference (T ⋙ E)) :=
    module_sequentialDifference_epi (T ⋙ E) (fun m => hT m i)
  have hcomp : Epi ((sequentialDifference T).f i ≫ e.hom) := by
    rw [he]
    infer_instance
  exact (epi_comp_iff_of_isIso _ e.hom).mp hcomp

/-- This certificate uses the same native Roos maps, with the epicness earned above. -/
def moduleShortExact
    (hT : ∀ (m : ℕ) (i : ℤ), Epi ((T.map (homOfLE (Nat.le_succ m)).op).f i)) :
    (sequentialLimitShortComplex T).ShortExact := by
  haveI : Epi (sequentialDifference T) := module_difference_epi T hT
  exact shortExact T

end Modules

end HomologicalComplex.SequentialRoosEpimorphism
