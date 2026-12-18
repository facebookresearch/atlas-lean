/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorNativeExactDiagramIntertwiners
public import MathlibExtTest.LinearAlgebra.TensorProduct.IntegralRangeTwoTensorInclusionLoss

/-!
# Actual integral two-arrow operator and its surviving native cokernel class

The finite diagram has the two actual arrows zero and multiplication by
two on the integers. Its natural operator is multiplication by two. The
native cokernel arrows vanish while the original unit class is nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegralTwoArrowOperator

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

local notation "V" => ModuleCat.of ℤ ℤ

/-- **The original integral operator is multiplication by two.**
Let \(V=\mathbb Z\) as a native \(\mathbb Z\)-module. The actual morphism
\(t:V\to V\) is the published \(b(r)=2r\), with its earned rank-one range.

Source: derived here.
-/
def two : V ⟶ V := ModuleCat.ofHom IntegralRangeTwoTensorInclusion.b

/-- **The original integral operator is monic.**
For \(t(r)=2r\), the published rank-one range isomorphism has injective
range restriction; the native carrier criterion therefore gives \(\operatorname{Mono}(t)\).

Source: derived here.
-/
theorem two_mono : Mono two := by
  apply (ModuleCat.mono_iff_injective two).mpr
  exact (LinearMap.injective_rangeRestrict_iff IntegralRangeTwoTensorInclusion.b).mp
    IntegralRangeTwoTensorInclusion.rangeTwoIso.injective

/-- **The finite operator diagram has the two original integral arrows.**
The native walking parallel pair \(F\) has \(F_0=F_1=V\), with left arrow
zero and right arrow \(t\). This is a finite diagram of the original module maps.

Source: derived here.
-/
def twoArrowDiagram : WalkingParallelPair ⥤ ModuleCat ℤ := parallelPair 0 two

/-- **Multiplication by two is a natural operator on the finite diagram.**
For \(F=(V\overset{0,t}{\rightrightarrows}V)\), the native natural map
\(b:F\to F\) has both components \(t\); the two squares are \(0t=t0\) and \(tt=tt\).

Source: derived here.
-/
def twoArrowOperator : twoArrowDiagram ⟶ twoArrowDiagram :=
  parallelPairHom 0 two 0 two two two (by simp) rfl

/-- **The native cokernel diagram has zero left arrow.**
For the actual \(F,b\) above, \((\operatorname{coker}b)(\mathrm{left})=0\).
The epic native projection and its original naturality square establish this equality.

Source: derived here.
-/
theorem cokernel_left_zero : (cokernel twoArrowOperator).map WalkingParallelPairHom.left = 0 := by
  apply (cancel_epi ((cokernel.π twoArrowOperator).app WalkingParallelPair.zero)).mp
  rw [← (cokernel.π twoArrowOperator).naturality WalkingParallelPairHom.left]
  simp [twoArrowDiagram]

/-- **The native cokernel diagram has zero right arrow.**
For the same original finite \(F,b\), the right arrow becomes zero because
\(t\) is the actual operator component killed by its native cokernel projection.

Source: derived here.
-/
theorem cokernel_right_zero :
    (cokernel twoArrowOperator).map WalkingParallelPairHom.right = 0 := by
  apply (cancel_epi ((cokernel.π twoArrowOperator).app WalkingParallelPair.zero)).mp
  rw [← (cokernel.π twoArrowOperator).naturality WalkingParallelPairHom.right]
  have h := NatTrans.congr_app (cokernel.condition twoArrowOperator) WalkingParallelPair.one
  simpa [twoArrowDiagram, twoArrowOperator] using h

/-- **The original integral unit defines an actual native cokernel class.**
At the zero object of \(F\), let \(q=(\pi_b)_0(1)\). Its pointwise chart
is the original class \([1]\in\mathbb Z/2\mathbb Z\), not a replacement quotient model.

Source: derived here.
-/
def unitClass : (cokernel twoArrowOperator).obj WalkingParallelPair.zero :=
  (cokernel.π twoArrowOperator).app WalkingParallelPair.zero (1 : ℤ)

/-- **The actual native unit class is nonzero.**
For \(q=(\pi_b)_0(1)\), the original range criterion identifies \(q=0\)
with \(1\in2\mathbb Z\). The published original integral unit class excludes that membership.

Source: derived here.
-/
theorem unitClass_nonzero : unitClass ≠ 0 := by
  intro hq
  have hr := (cokernel_project_eq_zero_iff twoArrowDiagram twoArrowOperator
    WalkingParallelPair.zero (1 : ℤ)).mp hq
  change (1 : ℤ) ∈ LinearMap.range IntegralRangeTwoTensorInclusion.b at hr
  exact IntegralRangeTwoTensorInclusion.q_nonzero (Submodule.Quotient.mk_eq_zero.mpr hr)

/-- **The actual operator coefficient vanishes on the native cokernel.**
For \(b:F\to F\) above, the original nonzero monic coefficient \(u=b\)
has native \(C(u)=0\). The original coefficient map and all native quotient objects remain.

Source: derived here.
-/
theorem operator_cokernel_transport_zero :
    cokernel.map twoArrowOperator twoArrowOperator twoArrowOperator twoArrowOperator rfl = 0 :=
  cokernel_operator_intertwiner_zero twoArrowOperator

end MathlibExtTest.IntegralTwoArrowOperator
