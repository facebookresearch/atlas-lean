/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.BarFaceDegeneracies
public import MathlibExt.AlgebraicTopology.SimplicialObject.ToSimplicial
public import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Simplicial coefficient bars and category homology

The coefficient bar face and degeneracy maps satisfy the simplicial
identities and form a simplicial object. Alternating faces and normalized
Moore chains give its chain complexes. For an abelian coefficient category,
category homology with coefficients is the homology of the normalized bar
complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryHomology

variable {C : Type u₁} [Category.{v₁} C]
  {A : Type u₂} [Category.{v₂} A]
  [HasCoproducts.{max u₁ v₁} A]
  (M : CategoryTheory.Functor C A)

/-- The degree objects `∐ F : ComposableArrows C n, M.obj F.left`, face maps
`coefficientBarFace M i` and degeneracies `coefficientBarDegeneracy M i` form simplicial
data. Its six identities are those of the canonical `coefficientBarSimplicial M`. -/
noncomputable def coefficientBarData : SimplicialObject.Data A :=
  let X := coefficientBarSimplicial M
  { obj := coefficientBarObj M
    δ := coefficientBarFace M
    σ := coefficientBarDegeneracy M
    δ_comp_δ h := by
      simpa only [X, coefficientBarSimplicial_δ, coefficientBarSimplicial_obj] using X.δ_comp_δ h
    δ_comp_σ_of_le h := by
      simpa only [X, coefficientBarSimplicial_δ, coefficientBarSimplicial_σ,
        coefficientBarSimplicial_obj] using X.δ_comp_σ_of_le h
    δ_comp_σ_self := by
      intro n i
      simpa only [X, coefficientBarSimplicial_δ, coefficientBarSimplicial_σ,
        coefficientBarSimplicial_obj] using X.δ_comp_σ_self (i := i)
    δ_comp_σ_succ := by
      intro n i
      simpa only [X, coefficientBarSimplicial_δ, coefficientBarSimplicial_σ,
        coefficientBarSimplicial_obj] using X.δ_comp_σ_succ (i := i)
    δ_comp_σ_of_gt h := by
      simpa only [X, coefficientBarSimplicial_δ, coefficientBarSimplicial_σ,
        coefficientBarSimplicial_obj] using X.δ_comp_σ_of_gt h
    σ_comp_σ h := by
      simpa only [X, coefficientBarSimplicial_σ, coefficientBarSimplicial_obj] using X.σ_comp_σ h }

-- The simplicial bar and its degree-object formula are supplied by the canonical
-- all-simplex construction in BarConstruction.

-- Compatibility names used by the published Roos projection callers. The
-- canonical generator laws remain the documented declarations in BarConstruction.
alias coefficientBarSimplicial_map_δ := coefficientBarSimplicial_δ
alias coefficientBarSimplicial_map_σ := coefficientBarSimplicial_σ

-- The alternating-face bar complex is the canonical coefficientBarComplex from
-- BarConstruction, under the same preadditive hypothesis.

section

variable [Abelian A]

/-- The normalized Moore chain complex
`(AlgebraicTopology.normalizedMooreComplex A).obj (coefficientBarSimplicial M)` of the
simplicial coefficient bar, for an abelian coefficient category `A`. -/
noncomputable def normalizedCoefficientBarComplex : ChainComplex A ℕ :=
  (AlgebraicTopology.normalizedMooreComplex A).obj
    (coefficientBarSimplicial M)

/-- Degree `n` homology of the normalized Moore coefficient bar:
`(normalizedCoefficientBarComplex M).homology n`. -/
noncomputable abbrev homologyWithCoefficients (n : ℕ) : A :=
  (normalizedCoefficientBarComplex M).homology n

end

end CategoryTheory.CategoryHomology

end
