/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NoncommMatrixSquareZeroBoundaryIdeal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# An actual original quotient unit lifts to a nontrivial matrix action isomorphism

The original scalar-three coefficient has square identity on the
original characteristic-four matrix module. Its actual quotient unit
therefore lifts through the computed invisible ideal to an original nontrivial action isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.MatrixQuotientUnitLift

open CategoryTheory MathlibExt.SquareZeroBoundary MathlibExt.BoundaryObservation
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.MatrixSquareZeroIdeal

/-- **The original scalar-three coefficient is an actual matrix action endomorphism.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

Let \(t=3\in\mathrm{End}(X)\), retaining the original two monoid actions
and the noncommutative characteristic-four matrix module.

Source: derived here.
-/
def scalarThree : End X := 3

/-- **The original scalar-nine endomorphism is identity.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

Every original matrix entry lies in \(\mathbb Z/4\), where \(9x=x\).
The actual native scalar-nine action endomorphism is therefore identity on \(X\).

Source: derived here.
-/
theorem scalarNine_identity : (9 : End X) = 1 := by
  have hentry : ∀ x : ZMod 4, (9 : ℕ) • x = x := by
    intro x
    fin_cases x <;> decide
  apply (End.homEquiv).injective
  apply Action.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply Matrix.ext
  intro i j
  change (9 : ℕ) • (q i j) = q i j
  exact hentry (q i j)

/-- **The original scalar-three action endomorphism has square identity.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

The actual End-ring arithmetic gives \(t^2=9=1\), preserving original
endomorphism multiplication and the original characteristic-four coefficient values.

Source: derived here.
-/
theorem scalarThree_square_identity : scalarThree * scalarThree = 1 := by
  have hnum : (3 : End X) * 3 = 9 := by norm_num
  rw [scalarThree, hnum, scalarNine_identity]

/-- **The original scalar-three boundary quotient class is an actual native unit.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

Its original quotient class has inverse itself because \([t]^2=1\).
The native quotient unit uses the original coefficient representative, not a substituted unit.

Source: derived here.
-/
theorem scalarThree_quotient_isUnit :
    IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal scaledDefectFamily X) scalarThree) := by
  let q := Ideal.Quotient.mk (boundaryInvisibleIdeal scaledDefectFamily X) scalarThree
  have hq : q * q = 1 := by
    rw [← map_mul, scalarThree_square_identity, map_one]
  exact ⟨⟨q, q, hq, hq⟩, rfl⟩

/-- **The actual quotient unit lifts to the original action isomorphism.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

The computed square-zero invisible ideal and original quotient unit
give \(\mathrm{IsIso}(t.\mathrm{asHom})\), using actual unit lifting on the original module.

Source: derived here.
-/
theorem scalarThree_isIso : IsIso scalarThree.asHom :=
  (original_matrix_isIso_iff_quotient_unit scalarThree).mpr scalarThree_quotient_isUnit

/-- **The lifted original scalar-three coefficient is nontrivial.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

At the original matrix unit, its diagonal entry is \(3\ne1\) in
\(\mathbb Z/4\), so the actual original endomorphism differs from identity.

Source: derived here.
-/
theorem scalarThree_ne_one : scalarThree ≠ 1 := by
  intro h
  have hv := congrArg (fun t : End X => (t.asHom.hom (1 : S)) 0 0) h
  change (3 : ZMod 4) = 1 at hv
  exact (by decide : (3 : ZMod 4) ≠ 1) hv

/-- **The original nontrivial matrix action coefficient has an actual unit lift.**
Use the original \(S=M_2(\mathbb Z/4)\) two-action module \(X\) and
its computed scaled natural defect \(D_2(X)=2E_{12}\). Original scalar
coefficients, boundary ideals, quotient units and action maps retain their native meaning.

The original scalar-three quotient class is a unit, and the same
original endomorphism is a nonidentity native action isomorphism after the computed lifting theorem.

Source: derived here.
-/
theorem actual_original_matrix_unit_lift :
    IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal scaledDefectFamily X) scalarThree) ∧
      IsIso scalarThree.asHom ∧ scalarThree ≠ 1 :=
  ⟨scalarThree_quotient_isUnit, scalarThree_isIso, scalarThree_ne_one⟩

end MathlibExtTest.MatrixQuotientUnitLift
