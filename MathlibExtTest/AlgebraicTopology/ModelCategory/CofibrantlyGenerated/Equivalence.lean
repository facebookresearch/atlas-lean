/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Equivalence

set_option autoImplicit false

universe w vC vD uC uD

open CategoryTheory HomotopicalAlgebra

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [ModelCategory D] {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (e : C ≌ D) (d : CofibrantGenerationData D κ)

example :
    letI : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
    Nonempty (CofibrantGenerationData C κ) := by
  let _ : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
  exact ⟨CofibrantGenerationData.Equivalence.generationData e d⟩

example :
    letI : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
    Nonempty (CofibrantReplacementData (C := C)) ∧
      Nonempty (FibrantReplacementData (C := C)) := by
  let _ : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
  exact ⟨⟨CofibrantGenerationData.Equivalence.cofibrantReplacementData e d⟩,
    ⟨CofibrantGenerationData.Equivalence.fibrantReplacementData e d⟩⟩

example {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences D (e.functor.map f)) :
    letI : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
    weakEquivalences C
      ((CofibrantGenerationData.Equivalence.cofibrantReplacementData e d).Q.map f) := by
  let _ : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
  exact (CofibrantGenerationData.Equivalence.cofibrantReplacementData e d).q_map_weak f hf

example {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences D (e.functor.map f)) :
    letI : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
    weakEquivalences C
      ((CofibrantGenerationData.Equivalence.fibrantReplacementData e d).R.map f) := by
  let _ : ModelCategory C := CofibrantGenerationData.Equivalence.modelCategory e
  exact (CofibrantGenerationData.Equivalence.fibrantReplacementData e d).r_map_weak f hf
