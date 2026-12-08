/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.TensorHom.CoordinateOrthogonality

/-!
# Original native tensor components at a fixed displayed sum degree

The native inclusion is transported to its actual fixed sum degree; the
projection is the canonical arbitrary-degree tensorCellProjection specialization.
The selected pair retracts, and a different first degree has zero
composite. All maps use the original tensor total and existing component
projection; no additional descriptor or totalization engine is defined.
-/

@[expose] public section

noncomputable section

open CategoryTheory Category Limits HomologicalComplex

universe u v w x y

namespace CochainComplex.ModuleTensor

variable (R : Type u) [CommRing R]
  (P : CochainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{w} R) ℤ)

/-- The original native pair with first degree i includes into its actual displayed total degree n. -/
def degreeComponentInclusionAt (n i : ℤ) :
    ModuleCat.tensorObjAt R (P.X i) (Q.X (n - i)) ⟶ (complexAt R P Q).X n :=
  componentInclusionAt R P Q i (n - i) ≫
    ((complexAt R P Q).XIsoOfEq (show i + (n - i) = n by omega)).hom

/-- Compatibility specialization of the canonical arbitrary-degree projection to first degree i. -/
abbrev degreeComponentProjectionAt (n i : ℤ) :
    (complexAt R P Q).X n ⟶ ModuleCat.tensorObjAt R (P.X i) (Q.X (n - i)) :=
  tensorCellProjection R P Q i (n - i) n

/-- Fixed-degree placement is exactly the original native coproduct inclusion. -/
theorem degreeComponentInclusionAt_eq_native (n i : ℤ) :
    degreeComponentInclusionAt R P Q n i =
      HomologicalComplex.ιMapBifunctor P Q (ModuleCat.tensorBifunctorAt R) (.up ℤ)
        i (n - i) n (show i + (n - i) = n by omega) :=
  nativeComponentInclusion_cast R P Q i (n - i) (i + (n - i)) n rfl (by omega)

/-- The original fixed-degree component projection retracts its own native inclusion. -/
theorem degreeComponentInclusionAt_projectionAt (n i : ℤ) :
    degreeComponentInclusionAt R P Q n i ≫ degreeComponentProjectionAt R P Q n i =
      𝟙 (ModuleCat.tensorObjAt R (P.X i) (Q.X (n - i))) := by
  rw [degreeComponentInclusionAt_eq_native]
  exact tensorCellProjection_ι R P Q i (n - i) n (by omega)

/-- A different native first degree is killed by the canonical fixed-degree projection. -/
theorem degreeComponentInclusionAt_other_projectionAt (n p i : ℤ) (hpi : p ≠ i) :
    degreeComponentInclusionAt R P Q n p ≫ degreeComponentProjectionAt R P Q n i = 0 := by
  rw [degreeComponentInclusionAt_eq_native]
  exact tensorCellProjection_ι_eq_zero R P Q i (n - i) n p (n - p) (by omega) (Or.inl hpi)

end CochainComplex.ModuleTensor
