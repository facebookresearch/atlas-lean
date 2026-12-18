/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionLinear

/-!
# Ground-scalar linearity of original cohomology precomposition

Precomposition by an actual complex map retains the native cohomology
scalar action. The proof is the existing linearity of composition with
the original degree-zero map cocycle.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open CochainComplex.HomComplex

namespace CochainComplex.HomComplex.CohomologyClass

universe r u v

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] {F F' G : CochainComplex C ℤ} {a : ℤ}

/-- Actual source precomposition preserves the original native ground-scalar action. -/
theorem precompMap_smul (f : F' ⟶ F) (r : R) (x : CohomologyClass F G a) :
    precompMap f (r • x) = r • precompMap f x := by
  simp only [← comp_ofHom_left]
  exact comp_smul R r (mk (Cocycle.ofHom f)) x (zero_add a)

end CochainComplex.HomComplex.CohomologyClass
