/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DegreewiseFunctorCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Concrete coefficient obstructions for shapes with no edges

Separate degrees admit different original coefficients. For two degrees the actual
integer coefficients two and three produce a nonzero transformation that has no single
native underlying coefficient. With no degrees, native extension identifies those same
two distinct nonzero original coefficients.

These are shape obstructions for coefficient reconstruction, with no assertion about
K-injectivity, unbounded replacement, convergence, or the original hypercohomology target.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI

namespace ComplexShape

/-- For any index type `ι`, this actual complex shape has no edges:
\(\mathrm{Rel}(i,j)=\mathrm{False}\). Both native uniqueness fields follow directly
from the impossible edge hypothesis. No category or index nonemptiness is required.

Source: constructed here from the native `ComplexShape` record. -/
def noEdgeCoefficientShape (ι : Type uI) : ComplexShape ι where
  Rel := fun _ _ => False
  next_eq := fun h => False.elim h
  prev_eq := fun h => False.elim h

end ComplexShape

namespace CategoryTheory.NatTrans

private def integerFunctorCoefficientEvaluation :
    ((𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ))) →+ ℤ where
  toFun α := (α.app (ModuleCat.of ℤ ℤ)).hom (1 : ℤ)
  map_zero' := rfl
  map_add' := by intro α β; rfl

private theorem integerFunctorCoefficientEvaluation_nsmul (n : ℕ) :
    integerFunctorCoefficientEvaluation (n • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) = (n : ℤ) := by
  rw [map_nsmul]
  change n • (1 : ℤ) = (n : ℤ)
  simp [nsmul_eq_mul]

private theorem integerFunctorScalar_ne_zero (n : ℕ) (hn : n ≠ 0) :
    (n • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ≠ 0 := by
  intro h
  have he := congrArg integerFunctorCoefficientEvaluation h
  rw [integerFunctorCoefficientEvaluation_nsmul,
    integerFunctorCoefficientEvaluation.map_zero] at he
  exact hn (congrArg Int.toNat he)

private theorem integerFunctorScalar_two_ne_three :
    ((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ≠
      ((3 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) := by
  intro h
  have he := congrArg integerFunctorCoefficientEvaluation h
  rw [integerFunctorCoefficientEvaluation_nsmul 2,
    integerFunctorCoefficientEvaluation_nsmul 3] at he
  exact (by decide : (2 : ℤ) ≠ 3) he

/-- In `C = ModuleCat.{0} ℤ`, let `F = 𝟭 C`. The actual two-degree coefficient family
on `Bool` is `a false = 2 • 𝟙 F` and `a true = 3 • 𝟙 F`. Thus both values are original
natural transformations of the same identity reader.

Source: constructed here from native natural-transform scalar multiplication. -/
def integerNoEdgeCoefficientFamily :
    Bool → ((𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ))) :=
  fun b => if b then (3 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))
    else (2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))

/-- In `C = ModuleCat.{0} ℤ`, for the identity reader `F` and actual no-edge shape on
`Bool`, the compatible family with values two and three gives a genuine transformation
\(A:H_F\to H_F\). On every complex `K`, its false component is `2 • 𝟙 (K.X false)`
and its true component is `3 • 𝟙 (K.X true)`. There are no edge equations to identify
these two coefficients.

Source: constructed here with `mapHomologicalComplexFamily`. -/
def integerNoEdgeCoefficient :
    (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool) ⟶
      (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool) :=
  mapHomologicalComplexFamily (ComplexShape.noEdgeCoefficientShape Bool)
    integerNoEdgeCoefficientFamily (by intro i j h; cases h)

/-- For `C = ModuleCat.{0} ℤ`, identity reader `F`, and the actual no-edge `Bool` shape,
the constructed mixed coefficient `A : H_F ⟶ H_F` is nonzero. The regular integer-module
test in degree false retains coefficient two, whose value at `1` is the nonzero integer
`2`.

Source: derived here from constant tests and actual integer evaluation. -/
theorem integerNoEdgeCoefficient_ne_zero : integerNoEdgeCoefficient ≠ 0 := by
  intro h
  have hNative : integerNoEdgeCoefficient =
      (0 : (𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ))).mapHomologicalComplex
        (ComplexShape.noEdgeCoefficientShape Bool) := by
    rw [h]
    symm
    ext K i
    rfl
  have ha : ∀ i j, (ComplexShape.noEdgeCoefficientShape Bool).Rel i j →
      integerNoEdgeCoefficientFamily i = integerNoEdgeCoefficientFamily j := by
    intro i j h
    cases h
  have hf := mapHomologicalComplexFamily_eq_of_native (ComplexShape.noEdgeCoefficientShape Bool)
    integerNoEdgeCoefficientFamily ha 0 hNative false
  change ((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) = 0 at hf
  exact integerFunctorScalar_ne_zero 2 (by decide) hf

/-- In `C = ModuleCat.{0} ℤ`, for identity reader `F`, the actual mixed `Bool`-degree
coefficient `A` is not a native extension of any single original transformation:
\(\neg\exists\alpha:F\to F,\;A=\mathrm{mapHomologicalComplex}(\alpha,c_{Bool})\).
Constant regular-module tests force such an `α` to be both two and three times the
identity, contradicting their actual values at `1`.

Source: derived here from the exact single-coefficient criterion and integer evaluation. -/
theorem integerNoEdgeCoefficient_not_native :
    ¬ ∃ α : (𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ)),
      integerNoEdgeCoefficient = α.mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool) := by
  rintro ⟨α, h⟩
  have ha : ∀ i j, (ComplexShape.noEdgeCoefficientShape Bool).Rel i j →
      integerNoEdgeCoefficientFamily i = integerNoEdgeCoefficientFamily j := by
    intro i j h
    cases h
  have hf := mapHomologicalComplexFamily_eq_of_native (ComplexShape.noEdgeCoefficientShape Bool)
    integerNoEdgeCoefficientFamily ha α h false
  have ht := mapHomologicalComplexFamily_eq_of_native (ComplexShape.noEdgeCoefficientShape Bool)
    integerNoEdgeCoefficientFamily ha α h true
  change ((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) = α at hf
  change ((3 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) = α at ht
  exact integerFunctorScalar_two_ne_three (hf.trans ht.symm)

/-- In `C = ModuleCat.{0} ℤ`, for identity reader `F`, the two original scalar coefficients
are distinct and nonzero, while their native extensions to the actual no-edge shape on
`Empty` are equal. Explicitly the conclusion is
\(2\,\mathrm{id}_F\ne0,\quad3\,\mathrm{id}_F\ne0,\quad2\,\mathrm{id}_F\ne3\,\mathrm{id}_F,
\quad H_{Empty}(2\,\mathrm{id}_F)=H_{Empty}(3\,\mathrm{id}_F)\).
Every component equality in the empty-index extension is vacuous.

Source: derived here from actual integer evaluation and the native forward component formula. -/
theorem integerEmptyShape_coefficient_controls :
    ((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ≠ 0 ∧
      ((3 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ≠ 0 ∧
      ((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ≠ ((3 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) ∧
      (((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ)))).mapHomologicalComplex
          (ComplexShape.noEdgeCoefficientShape Empty) =
        (((3 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ)))).mapHomologicalComplex
          (ComplexShape.noEdgeCoefficientShape Empty) := by
  refine ⟨integerFunctorScalar_ne_zero 2 (by decide), integerFunctorScalar_ne_zero 3 (by decide),
    integerFunctorScalar_two_ne_three, ?_⟩
  ext K i
  cases i

/-- For `C = ModuleCat.{0} ℤ`, identity reader `F`, and the actual no-edge shape on
`Empty`, native coefficient extension is not injective:
\(\neg\mathrm{Injective}(\alpha\mapsto H_{Empty}(\alpha))\).
The two distinct nonzero original integer coefficients in the preceding control theorem
have the same actual empty-index extension.

Source: derived here from the explicit coefficient controls. -/
theorem integerEmptyShape_extension_not_injective :
    ¬ Function.Injective (fun α : (𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ)) =>
      α.mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Empty)) := by
  intro h
  exact integerFunctorScalar_two_ne_three (h integerEmptyShape_coefficient_controls.2.2.2)

end CategoryTheory.NatTrans
