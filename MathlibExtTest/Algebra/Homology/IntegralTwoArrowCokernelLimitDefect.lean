/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.IntegralTwoArrowNativeLimitZero
public import MathlibExt.Algebra.Homology.OperatorDiagramLimitComparisonReaders

/-!
# A surviving actual finite-limit cokernel class over the integers

The cokernel diagram has two zero arrows and a nonzero original unit
class. Its actual limit retains that class. The native limit/cokernel
comparison is zero and not epic, despite the pointwise native exact sequences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegralTwoArrowOperator

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

attribute [local instance] limitFunctor_preservesZeroMorphisms

/-- **The actual cokernel diagram has a cone retaining its original zero-object fiber.**
For \(Q=\operatorname{coker}b\), both arrows are zero. The cone has point
\(Q_0\), with legs \(\mathrm{id}_{Q_0}\) at zero and zero at one; its
two compatibility equations retain precisely the original \(Q_0\) component.

Source: derived here.
-/
def survivingCokernelCone : Cone (cokernel twoArrowOperator) where
  pt := (cokernel twoArrowOperator).obj WalkingParallelPair.zero
  π := parallelPairHomMk (𝟙 _) 0
    (by simp [cokernel_left_zero]) (by simp [cokernel_right_zero])

/-- **The original unit class lifts to the actual native cokernel-diagram limit.**
Let \(q=(\pi_b)_0(1)\ne0\), and let \(s\) be the preceding original cone.
The native element \(z=(\operatorname{limit.lift}s)(q)\) belongs to \(\lim Q\).

Source: derived here.
-/
def survivingLimitClass : limit (cokernel twoArrowOperator) :=
  limit.lift (cokernel twoArrowOperator) survivingCokernelCone unitClass

/-- **The native zero projection of the surviving limit class is the original unit.**
For \(z\in\lim Q\) above, native limit factorization gives \(\pi_0(z)=q\),
with \(q\) the actual nonzero cokernel class of the original integral unit.

Source: derived here.
-/
theorem survivingLimitClass_projection :
    limit.π (cokernel twoArrowOperator) WalkingParallelPair.zero survivingLimitClass =
      unitClass := by
  have hs := congrArg (fun f : (cokernel twoArrowOperator).obj WalkingParallelPair.zero ⟶
      (cokernel twoArrowOperator).obj WalkingParallelPair.zero => f unitClass)
    (limit.lift_π (cokernel twoArrowOperator) survivingCokernelCone WalkingParallelPair.zero)
  change limit.π (cokernel twoArrowOperator) WalkingParallelPair.zero survivingLimitClass =
    unitClass at hs
  exact hs

/-- **The actual native finite-limit cokernel class is nonzero.**
The equality \(\pi_0(z)=q\ne0\) proves \(z\ne0\) in the actual \(\lim Q\);
the obstruction is an original class, not a dimension or support label.

Source: derived here.
-/
theorem survivingLimitClass_nonzero : survivingLimitClass ≠ 0 := by
  intro hz
  have hs := congrArg (limit.π (cokernel twoArrowOperator) WalkingParallelPair.zero) hz
  rw [survivingLimitClass_projection, map_zero] at hs
  exact unitClass_nonzero hs

/-- **The actual finite limit of the cokernel diagram is not a zero object.**
For \(Q=\operatorname{coker}b\), the original surviving class \(z\) is nonzero.
Thus \(\operatorname{IsZero}(\lim Q)\) cannot hold, although \(\lim F\) is zero.

Source: derived here.
-/
theorem cokernel_limit_not_isZero : ¬ IsZero (limit (cokernel twoArrowOperator)) := by
  intro hZ
  have hid : (𝟙 (limit (cokernel twoArrowOperator))) = 0 := hZ.eq_of_src _ _
  exact survivingLimitClass_nonzero
    (congrArg (fun f : limit (cokernel twoArrowOperator) ⟶
      limit (cokernel twoArrowOperator) => f survivingLimitClass) hid)

/-- **The actual cokernel of the original limit operator is a zero object.**
Since \(\lim F\) is zero, its native epic quotient
\(\pi_{\operatorname{coker}\lim b}\) is zero. Therefore
\(\operatorname{IsZero}(\operatorname{coker}(\lim b))\), on the actual native object.

Source: derived here.
-/
theorem limit_operator_cokernel_isZero : IsZero (cokernel (limMap twoArrowOperator)) := by
  apply IsZero.of_epi_eq_zero (cokernel.π (limMap twoArrowOperator))
  exact original_limit_isZero.eq_of_src _ _

/-- **The native limit/cokernel comparison is the zero morphism.**
For \(\gamma:\operatorname{coker}(\lim b)\to\lim\operatorname{coker}b\),
the actual source is zero, so \(\gamma=0\). Its target still contains the original \(z\ne0\).

Source: derived here.
-/
theorem native_cokernel_limit_comparison_zero :
    cokernelComparison twoArrowOperator
      (lim : (WalkingParallelPair ⥤ ModuleCat ℤ) ⥤ ModuleCat ℤ) = 0 :=
  limit_operator_cokernel_isZero.eq_of_src _ _

/-- **The actual finite-limit cokernel comparison is not epic.**
For the same native \(\gamma\), epicness and \(\gamma=0\) would make
\(\lim\operatorname{coker}b\) zero, contradicting the original surviving class.

Source: derived here.
-/
theorem native_cokernel_limit_comparison_not_epi :
    ¬ Epi (cokernelComparison twoArrowOperator
      (lim : (WalkingParallelPair ⥤ ModuleCat ℤ) ⥤ ModuleCat ℤ)) := by
  intro hE
  letI := hE
  exact cokernel_limit_not_isZero
    (IsZero.of_epi_eq_zero _ native_cokernel_limit_comparison_zero)

end MathlibExtTest.IntegralTwoArrowOperator
