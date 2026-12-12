/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels

/-!
# The negative-cyclic projection of a DG category

The completed negative-cyclic model `N` of the mixed trace `M` of a DG category has, in each
degree, the product of the trace terms indexed by the powers of `u`. Its forgetful map to the
Hochschild trace keeps the `u^0` coefficient. This file assembles those degreewise projections
into a cochain map, `dg_category_negative_projection`, keeping the full name of the wanted
definition it provides (hence `nolint defsWithUnderscore` on it). The `u^0` coefficient of the
product differential `d + u ε` is the internal differential of the `u^0` coefficient, since the
incoming `ε` term vanishes in coefficient zero (`differential_coefficientZero`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCategoryNegativeProjection

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

/-- The `u^0` coefficient of the negative-cyclic product differential `d + u ε` of a mixed
trace is the internal trace differential of the `u^0` coefficient. -/
theorem differential_coefficientZero {k : Type u} [CommRing k] {C : DGCat k}
    (M : TraceMixedModel C) (r : ℤ) :
    differential (mixedTrace M) 0 r ≫ coefficientZero M (r + 1) =
      coefficientZero M r ≫ M.total.complex.d r (r + 1) := by
  have key : ∀ (a b : ℤ) (ha : a = r) (hb : b = r + 1) (y : M.total.complex.X a),
      (eqToHom (congrArg M.total.complex.X hb)).hom (M.total.complex.d a b y) =
        M.total.complex.d r (r + 1) ((eqToHom (congrArg M.total.complex.X ha)).hom y) := by
    intro a b ha hb y
    subst ha hb
    simp
  ext x
  change (eqToHom (congrArg M.total.complex.X
      (by omega : r + 1 - 2 * ((0 : ℕ) : ℤ) = r + 1))).hom
      (M.total.complex.d (r - 2 * ((0 : ℕ) : ℤ)) (r + 1 - 2 * ((0 : ℕ) : ℤ)) (x 0) + 0) =
    M.total.complex.d r (r + 1)
      ((eqToHom (congrArg M.total.complex.X (by omega : r - 2 * ((0 : ℕ) : ℤ) = r))).hom (x 0))
  rw [add_zero]
  exact key _ _ (by omega) (by omega) (x 0)

end MathlibExt.Algebra.Homology.DGCategoryNegativeProjection

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.DGCategoryNegativeProjection

universe u

/-- The source forgetful cochain map is the fixed u^0 coefficient projection. -/
@[nolint defsWithUnderscore]
def dg_category_negative_projection (k : Type u) [Field k] (C : DGCat k)
    (M : TraceMixedModel C) (N : NegativeTraceModel M) : NegativeProjectionModel N where
  map :=
    { f := fun r => (N.termIso r).hom ≫ coefficientZero M r
      comm' := by
        rintro i j rfl
        change ((N.termIso i).hom ≫ coefficientZero M i) ≫ M.total.complex.d i (i + 1) =
          N.complex.d i (i + 1) ≫ (N.termIso (i + 1)).hom ≫ coefficientZero M (i + 1)
        rw [← Category.assoc (N.complex.d i (i + 1)), N.differential_eq, Category.assoc,
          Category.assoc, differential_coefficientZero] }
  normalized _ := rfl

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
