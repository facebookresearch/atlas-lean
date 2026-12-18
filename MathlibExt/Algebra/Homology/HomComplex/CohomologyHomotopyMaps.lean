/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassComposition

/-!
# Homotopic original complex maps act identically on native cohomology

The native cochain of a homotopy has differential equal to the difference
of the two original degree-zero map cocycles. These cocycles therefore
have the same native cohomology class. Composition with that class
proves equality of actual precomposition and postcomposition maps.

Only the original homotopy data and native coboundary quotient are used.
The category is preadditive; no resolved model or derived-category
condition is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open CochainComplex.HomComplex

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G K : CochainComplex C ℤ} {a : ℤ}

/-- A given native homotopy identifies the original degree-zero complex-map classes. -/
theorem mk_ofHom_eq_of_homotopy {f g : F ⟶ G} (h : Homotopy f g) :
    mk (Cocycle.ofHom f) = mk (Cocycle.ofHom g) := by
  rw [mk_eq_mk_iff]
  refine ⟨(-1 : ℤ), by decide, Cochain.ofHomotopy h, ?_⟩
  change δ (-1) 0 (Cochain.ofHomotopy h) = Cochain.ofHom f - Cochain.ofHom g
  exact CochainComplex.HomComplex.δ_ofHomotopy h

/-- Actual precomposition by homotopic source maps retains the same native cohomology class. -/
theorem precompMap_eq_of_homotopy {f g : F ⟶ G} (h : Homotopy f g)
    (z : CohomologyClass G K a) : precompMap f z = precompMap g z := by
  simp only [← comp_ofHom_left]
  rw [mk_ofHom_eq_of_homotopy h]

/-- Actual postcomposition by homotopic target maps retains the same native cohomology class. -/
theorem postcompMap_eq_of_homotopy {f g : G ⟶ K} (h : Homotopy f g)
    (z : CohomologyClass F G a) : postcompMap f z = postcompMap g z := by
  simp only [← comp_ofHom_right]
  rw [mk_ofHom_eq_of_homotopy h]

end CochainComplex.HomComplex.CohomologyClass
