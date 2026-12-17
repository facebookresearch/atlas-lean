/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientHom
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialQuotientSupport
public import MathlibExt.LinearAlgebra.SmithTwoThreeQuotient
public import MathlibExtTest.Algebra.Homology.TensorSixPolynomialYonedaMatrixTests

/-!
# Original tensor-six Smith quotients and a matrix descent obstruction

Use the original tensor-six functor $F$, coefficient ring and nonzero class
$\alpha\in\operatorname{Ext}^1(F(\mathbb Z),k)$ for $k=\mathbb Z/6\mathbb Z$.
The actual binary Ext chart carries the original target matrix
$\operatorname{diag}(2,3)$ to its coefficient-linear Smith operator. Its computed
quotient has a genuine nonzero class represented by $-e_1-e_2$.
The upper matrix quotient also has a genuine positive class, and the lower
matrix cannot descend through it because it moves a killed class to that class.

Source: derived here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.TensorSixCoefficientExtObject
open MathlibExtTest.TensorSixPolynomialYonedaMatrix

namespace MathlibExtTest.TensorSixSmithPolynomialQuotient

attribute [local instance] MathlibExtTest.TensorSixCoefficientExtObject.nativeHasExt

local instance : coefficientModule.Additive :=
  F.coefficientExtTargetFunctor_additive coefficients regular 1

/-- **The original degree-one residue module.** For the tensor-six functor $F$
and its original coefficient ring, set $V=\operatorname{Ext}^1(F(\mathbb Z),k)$,
where $k=\mathbb Z/6\mathbb Z$.

Source: derived here.
-/
abbrev V : ModuleCat.{1} (End I)ᵐᵒᵖ := coefficientModule.obj target

/-- **The original binary Ext chart.** For the tensor-six functor and original
coefficients, retain the actual coefficient-linear chart
$\operatorname{Ext}^1(F(\mathbb Z),k\oplus k)\simeq V\oplus V$.

Source: derived here.
-/
abbrev E : coefficientModule.obj matrixTarget ≃ₗ[(End I)ᵐᵒᵖ] (V × V) :=
  F.coefficientExtTargetBiprodLinearEquiv coefficients regular target target 1

/-- **Original target scalar operators act by the same integer on Ext.** For
$k=\mathbb Z/6\mathbb Z$ and $V=\operatorname{Ext}^1(F(\mathbb Z),k)$, the original
target action of $z\,1_k$ is multiplication by $z\in\mathbb Z$ on $V$.

Source: derived here.
-/
theorem target_integer_apply (z : ℤ) (ξ : V) :
    (F.coefficientExtTargetEndRingHom coefficients regular target 1
      (z : End target)).asHom ξ = z • ξ := by
  change (ModuleCat.endRingEquiv (R := (End I)ᵐᵒᵖ) V
    (F.coefficientExtTargetEndRingHom coefficients regular target 1 (z : End target))) ξ = _
  simp only [map_intCast]

/-- **Six is zero as an original residue-target endomorphism.** For
$k=\mathbb Z/6\mathbb Z$, the actual integer-six endomorphism of the target is zero.

Source: derived here.
-/
theorem target_integer_six_zero : ((6 : ℤ) : End target) = 0 := by
  apply End.ext
  change ((6 : ℤ) : End target).asHom = (0 : target ⟶ target)
  rw [intCastEnd_asHom]
  apply AddCommGrpCat.ext
  intro x
  change (6 : ℤ) • x = 0
  exact six_smul x

/-- **Six annihilates every original degree-one residue Ext class.** For the
actual tensor-six coefficient module $V$, its target-ring action gives $6V=0$.
This is proved on all original classes, not just the displayed positive class.

Source: derived here.
-/
theorem six_annihilates_V (ξ : V) : (6 : ℤ) • ξ = 0 := by
  rw [← target_integer_apply (6 : ℤ), target_integer_six_zero, map_zero]

/-- **The original first positive class has its original first chart coordinate.**
For the tensor-six classes, the binary Ext chart sends $e_1$ to $(\alpha,0)$.

Source: derived here.
-/
theorem E_basisOne : E basisOne = (mappedPositive, 0) := by
  change (coefficientModule.map biprod.fst basisOne,
    coefficientModule.map biprod.snd basisOne) = _
  exact Prod.ext basisOne_fst basisOne_snd

/-- **The original second positive class has its original second chart coordinate.**
For the tensor-six classes, the binary Ext chart sends $e_2$ to $(0,\alpha)$.

Source: derived here.
-/
theorem E_basisTwo : E basisTwo = (0, mappedPositive) := by
  change (coefficientModule.map biprod.fst basisTwo,
    coefficientModule.map biprod.snd basisTwo) = _
  exact Prod.ext basisTwo_fst basisTwo_snd

/-- **The original two-three target matrix.** For $k\oplus k$ with
$k=\mathbb Z/6\mathbb Z$, retain the actual target endomorphism
$B=\operatorname{diag}(2,3)$ given by its original biproduct maps.

Source: derived here.
-/
def diagonal : End matrixTarget :=
  End.of (biprod.map ((2 : ℤ) : End target).asHom ((3 : ℤ) : End target).asHom)

/-- **The actual Ext action is the original Smith diagonal.** For the tensor-six
functor and $B=\operatorname{diag}(2,3)$, the original binary chart sends its
polynomial-variable action to $(x,y)\mapsto(2x,3y)$ on $V\oplus V$.

Source: derived here.
-/
theorem diagonal_action_chart (ξ : coefficientModule.obj matrixTarget) :
    E (F.coefficientExtPolynomialLinearRingHom coefficients regular matrixTarget 1
      diagonal Polynomial.X ξ) =
        LinearMap.smithTwoThreeDiagonal (End I)ᵐᵒᵖ V (E ξ) := by
  have h := F.coefficientExtPolynomialRingHom_biprod coefficients regular target target 1
    ((2 : ℤ) : End target) ((3 : ℤ) : End target) Polynomial.X ξ
  simp only [Functor.coefficientExtPolynomialRingHom_X] at h
  simpa only [target_integer_apply, LinearMap.smithTwoThreeDiagonal,
    LinearMap.prod_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply] using h

/-- **The original Ext matrix range is the actual Smith range.** For the
nonexact tensor-six functor, the binary Ext chart carries the image of the
original operator $B=\operatorname{diag}(2,3)$ exactly to its Smith diagonal image.

Source: derived here.
-/
theorem diagonal_image_chart :
    (F.coefficientExtPolynomialImage coefficients regular matrixTarget 1
      diagonal Polynomial.X).map E.toLinearMap =
        LinearMap.range (LinearMap.smithTwoThreeDiagonal (End I)ᵐᵒᵖ V) := by
  ext ξ
  constructor
  · rintro ⟨ζ, ⟨η, rfl⟩, rfl⟩
    exact ⟨E η, (diagonal_action_chart η).symm⟩
  · rintro ⟨ζ, rfl⟩
    refine ⟨F.coefficientExtPolynomialLinearRingHom coefficients regular matrixTarget 1
      diagonal Polynomial.X (E.symm ζ), ⟨E.symm ζ, rfl⟩, ?_⟩
    rw [diagonal_action_chart, LinearEquiv.apply_symm_apply]

/-- **The actual Ext polynomial quotient.** For the tensor-six functor, take the
original coefficient-module quotient by the image of
$B=\operatorname{diag}(2,3)$ on degree-one Ext.

Source: derived here.
-/
abbrev Q : ModuleCat.{1} (End I)ᵐᵒᵖ :=
  F.coefficientExtPolynomialQuotient coefficients regular matrixTarget 1 diagonal Polynomial.X

/-- **The original Ext quotient is identified with the computed Smith quotient.**
For the tensor-six functor, the original binary Ext chart induces the native
quotient equivalence from the actual $B$-image quotient to the Smith quotient
of $V\oplus V$. The range equality is proved from the original Ext action.

Source: derived here.
-/
def diagonalQuotientChart : Q ≃ₗ[(End I)ᵐᵒᵖ]
    (V × V) ⧸ LinearMap.range (LinearMap.smithTwoThreeDiagonal (End I)ᵐᵒᵖ V) :=
  Submodule.Quotient.equiv
    (F.coefficientExtPolynomialImage coefficients regular matrixTarget 1 diagonal Polynomial.X)
    (LinearMap.range (LinearMap.smithTwoThreeDiagonal (End I)ᵐᵒᵖ V)) E diagonal_image_chart

/-- **The quotient chart retains every original representative.** For the
actual tensor-six Ext quotient, the computed chart sends $[\xi]$ to $[E\xi]$
in the original Smith quotient.

Source: derived here.
-/
@[simp] theorem diagonalQuotientChart_π (ξ : coefficientModule.obj matrixTarget) :
    diagonalQuotientChart
      (F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
        diagonal Polynomial.X ξ) =
      (LinearMap.range (LinearMap.smithTwoThreeDiagonal (End I)ᵐᵒᵖ V)).mkQ (E ξ) := rfl

/-- **The computed Smith equivalence of the actual Ext quotient.** For the
nonexact tensor-six functor, compose the original binary quotient chart with
the proved Smith equivalence using $6V=0$. This identifies the actual original
$B$-image quotient with $V$ through the reader $-3x+2y$.

Source: derived here.
-/
def diagonalSmithEquiv : Q ≃ₗ[(End I)ᵐᵒᵖ] V :=
  diagonalQuotientChart.trans
    (LinearMap.smithTwoThreeQuotientEquiv (End I)ᵐᵒᵖ V six_annihilates_V)

/-- **The genuine positive Smith quotient class.** For the tensor-six functor,
retain the original quotient class of $-e_1-e_2$ in the actual
$\operatorname{diag}(2,3)$-image quotient.

Source: derived here.
-/
def smithPositive : Q := F.coefficientExtPolynomialQuotientπ coefficients regular
  matrixTarget 1 diagonal Polynomial.X (-basisOne - basisTwo)

/-- **The actual Smith reader returns the original nonzero cyclic class.** For
the tensor-six quotient class $[-e_1-e_2]$, the computed original reader gives
$\alpha\ne0$ in $V$.

Source: derived here.
-/
theorem diagonalSmithEquiv_positive : diagonalSmithEquiv smithPositive = mappedPositive := by
  change LinearMap.smithTwoThreeQuotientEquiv (End I)ᵐᵒᵖ V six_annihilates_V
    (diagonalQuotientChart smithPositive) = _
  rw [smithPositive, diagonalQuotientChart_π, LinearMap.smithTwoThreeQuotientEquiv_mk]
  have hE : E (-basisOne - basisTwo) = (-mappedPositive, -mappedPositive) := by
    simp [map_sub, map_neg, E_basisOne, E_basisTwo]
  rw [hE]
  dsimp [LinearMap.smithTwoThreeReader, LinearMap.smithTwoThreeOutput]
  module

/-- **The original Smith quotient has a genuine nonzero class.** For the nonexact
tensor-six functor, the actual class $[-e_1-e_2]$ is nonzero because its computed
Smith reader is the original nonzero class $\alpha$.

Source: derived here.
-/
theorem smithPositive_ne_zero : smithPositive ≠ 0 := by
  intro h
  have he := congrArg diagonalSmithEquiv h
  rw [diagonalSmithEquiv_positive, LinearEquiv.map_zero] at he
  exact mappedPositive_ne_zero he

/-- **The original upper-matrix quotient.** For the tensor-six target $k\oplus k$,
take the original quotient by the image of $E_{12}$ in degree-one Ext.

Source: derived here.
-/
abbrev QU : ModuleCat.{1} (End I)ᵐᵒᵖ :=
  F.coefficientExtPolynomialQuotient coefficients regular matrixTarget 1 upper Polynomial.X

/-- **The second projection is an original Hom quotient map.** For the tensor-six
upper-matrix quotient, descend the original second projection through the
proved universal quotient-Hom equivalence. Its original map kills $E_{12}$.

Source: derived here.
-/
def upperQuotientReader : QU →ₗ[(End I)ᵐᵒᵖ] V :=
  (F.coefficientExtPolynomialQuotientHomEquiv coefficients regular matrixTarget 1
    upper Polynomial.X V).symm ⟨(coefficientModule.map biprod.snd).hom, by
      apply LinearMap.ext
      intro ξ
      change coefficientModule.map biprod.snd
        (F.coefficientExtPolynomialLinearRingHom coefficients regular matrixTarget 1
          upper Polynomial.X ξ) = 0
      rw [Functor.coefficientExtPolynomialLinearRingHom_apply,
        Functor.coefficientExtPolynomialRingHom_X]
      have hc := congrArg coefficientModule.map upper_snd
      simp only [Functor.map_comp, Functor.map_zero, comp_zero] at hc
      exact ConcreteCategory.congr_hom hc ξ⟩

/-- **The original upper quotient reader retains representatives.** For the
actual tensor-six upper quotient, the universal Hom map sends $[\xi]$ to its
original second-projection Ext class.

Source: derived here.
-/
@[simp] theorem upperQuotientReader_π (ξ : coefficientModule.obj matrixTarget) :
    upperQuotientReader
      (F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
        upper Polynomial.X ξ) = coefficientModule.map biprod.snd ξ := rfl

/-- **The original upper quotient kills the first class.** For the tensor-six
classes, $[e_1]=0$ in the quotient by $E_{12}$ because $E_{12}e_2=e_1$.

Source: derived here.
-/
theorem upperQuotient_basisOne_zero :
    F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
      upper Polynomial.X basisOne = 0 := by
  apply (F.coefficientExtPolynomialQuotientπ_eq_zero_iff coefficients regular
    matrixTarget 1 upper Polynomial.X basisOne).2
  refine ⟨basisTwo, ?_⟩
  rw [Functor.coefficientExtPolynomialRingHom_X]
  exact upper_basisTwo

/-- **The original upper quotient retains a genuine positive class.** For the
tensor-six classes, $[e_2]\ne0$ in the quotient by $E_{12}$ because the actual
second-projection reader returns the original nonzero class $\alpha$.

Source: derived here.
-/
theorem upperQuotient_basisTwo_ne_zero :
    F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
      upper Polynomial.X basisTwo ≠ 0 := by
  intro h
  have he := congrArg upperQuotientReader h
  rw [upperQuotientReader_π, basisTwo_snd, upperQuotientReader.map_zero] at he
  exact mappedPositive_ne_zero he

/-- **The lower target matrix cannot descend through the upper quotient.** For
the actual tensor-six classes, no coefficient-linear endomorphism of the upper
quotient can read the original lower action on every representative: $e_1$ is
killed but $E_{21}e_1=e_2$ has nonzero quotient class.

Source: derived here.
-/
theorem lower_not_descend_upper :
    ¬ ∃ f : QU →ₗ[(End I)ᵐᵒᵖ] QU, ∀ ξ : coefficientModule.obj matrixTarget,
      f (F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
        upper Polynomial.X ξ) =
      F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
        upper Polynomial.X ((action lower).asHom ξ) := by
  rintro ⟨f, hf⟩
  have he := hf basisOne
  rw [upperQuotient_basisOne_zero, f.map_zero, lower_basisOne] at he
  exact upperQuotient_basisTwo_ne_zero he.symm

/-- **The upper quotient support is proper.** For the tensor-six quotient by
$E_{12}$, the unit polynomial is not in the original support ideal, since the
actual positive quotient class $[e_2]$ is nonzero.

Source: derived here.
-/
theorem one_not_mem_upper_support :
    (1 : Polynomial ℤ) ∉ F.coefficientExtPolynomialQuotientSupportIdeal coefficients
      regular matrixTarget 1 upper Polynomial.X := by
  intro h
  have hz := (F.one_mem_coefficientExtPolynomialQuotientSupportIdeal_iff coefficients
    regular matrixTarget 1 upper Polynomial.X).1 h
      (F.coefficientExtPolynomialQuotientπ coefficients regular matrixTarget 1
        upper Polynomial.X basisTwo)
  exact upperQuotient_basisTwo_ne_zero hz

end MathlibExtTest.TensorSixSmithPolynomialQuotient
