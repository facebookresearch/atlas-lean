/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.CoproductSingleSupport
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Native totals of a single resolution column

Only the actual resolution-degree-zero cell can contribute to each
diagonal. The singleton-support coproduct universal property earns
`HasTotal`, with no ambient coproduct or product preservation assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- One actual nonzero resolution column supplies every native diagonal coproduct. -/
theorem hasTotal_of_singleResolutionColumn
    (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ))
    (hM : ∀ i q : ℤ, q ≠ 0 → IsZero ((M.X i).X q)) : M.HasTotal (.down ℤ) := by
  intro n
  let p := ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  let i₀ : p ⁻¹' {n} := ⟨(n, 0), by change n + 0 = n; omega⟩
  exact hasCoproduct_of_singleSupport (M.toGradedObject.mapObjFun p n) i₀ (by
    intro i hi
    apply hM i.1.1 i.1.2
    intro hq
    apply hi
    apply Subtype.ext
    apply Prod.ext
    · change i.1.1 = n
      have hπ : i.1.1 + i.1.2 = n := i.2
      omega
    · change i.1.2 = 0
      exact hq)

end HomologicalComplex₂
