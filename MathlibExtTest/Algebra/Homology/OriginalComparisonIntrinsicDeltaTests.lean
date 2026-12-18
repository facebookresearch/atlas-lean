/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeSingleDeltaCharts
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaScalarCoefficientComposition
public import MathlibExtTest.Algebra.Homology.NonflatOriginalComparisonKernelSequenceDefect

/-!
# Nonzero intrinsic connecting maps of the original integral matrix comparison

Let R=M₂(ℤ), H=Homℤ(R×R,R), and V:H→H be the original weighted
source precomposition v(x,y)=(x,4y). Its actual native range/cokernel
sequence is short exact and nonsplit. Therefore its native single δ and
its original coker(V) chart are nonzero. Every further actual endpoint chart
preserves this obstruction.

The existing tensor functor T=ℤ/4⊗ℤ− is nonexact: its nonzero original
row witness is killed by T(V). We retain that raw witness and use it only
to explain the original nonsplitting; no exact derived functor of T or
short exactness of the mapped original sequence is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.NonflatOriginalComparisonSequence

namespace MathlibExtTest.OriginalComparisonIntrinsicDelta

/-- **The actual original integral range/cokernel intrinsic δ is nonzero.**
For R=M₂(ℤ), H=Homℤ(R×R,R) and original V=v* with v(x,y)=(x,4y),
let S=moduleRangeCokernelSequenceFunctor.obj originalArrow. Its existing
short exact proof and nonsplitting theorem force hS.singleδ≠0, in the
native derived category of integer modules with target shift +1.

Source: derived here.
-/
theorem original_rangeCokernel_singleDelta_ne_zero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    (moduleRangeCokernelSequence_shortExact originalArrow).singleδ ≠ 0 :=
  singleDelta_ne_zero_of_nonsplit _ originalRangeCokernelSequence_not_split

/-- **The same original connecting map is nonzero in the preferred coker(V) chart.**
For the fixed integral R,H,V, the actual quotient-coordinate map
moduleRangeCokernelSingleDelta originalArrow starts at H/range(V)[0]
and lands in range(V)[1]. Its endpoint chart is invertible, so the original
nonsplit sequence forces this native connecting map to remain nonzero.

Source: derived here.
-/
theorem original_quotientChart_singleDelta_ne_zero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    moduleRangeCokernelSingleDelta originalArrow ≠ 0 := by
  intro hz
  exact originalRangeCokernelSequence_not_split
    ((moduleRangeCokernelSingleDelta_eq_zero_iff originalArrow).mp hz)

/-- **Every actual endpoint presentation of the integral original extension remains nonzero.**
For the same native S(V), any actual b₁:S.X₁≅K and b₃:S.X₃≅Q over ℤ
gives singleDeltaInCharts hS b₁ b₃≠0. This makes the nonsplit comparison
obstruction independent of preferred range and cokernel coordinates.

Source: derived here.
-/
theorem original_allEndpointCharts_singleDelta_ne_zero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]
    {K Q : ModuleCat.{0} ℤ}
    (b₁ : (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₁ ≅ K)
    (b₃ : (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₃ ≅ Q) :
    singleDeltaInCharts (moduleRangeCokernelSequence_shortExact originalArrow) b₁ b₃ ≠ 0 :=
  singleDeltaInCharts_ne_zero_of_nonsplit _ b₁ b₃ originalRangeCokernelSequence_not_split

/-- **The original quotient-coordinate map has the actual inverse source-chart formula.**
For fixed V, its coker(V) endpoint is the native quotient H/range(V).
The connecting map is single(lastIso.inv);δS(V), retaining the original
range shifted by +1. This records the exact orientation used by the nonzero test.

Source: derived here.
-/
theorem original_quotientChart_singleDelta_formula
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    moduleRangeCokernelSingleDelta originalArrow =
      (singleFunctor (ModuleCat.{0} ℤ) 0).map
        (moduleRangeCokernelSequence_lastIso originalArrow).inv ≫
          (moduleRangeCokernelSequence_shortExact originalArrow).singleδ :=
  moduleRangeCokernelSingleDelta_eq originalArrow

/-- **Exact coefficient identity transport preserves the same original nonzero δ.**
For the fixed integral comparison SES S(V), map by the actual exact identity
functor on ModuleCat ℤ. The resulting native connecting map is nonzero and
represents the same original extension; no nonflat tensor functor is involved.

Source: derived here.
-/
theorem original_identityCoefficient_singleDelta_ne_zero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    ((moduleRangeCokernelSequence_shortExact originalArrow).map_of_exact
      (𝟭 (ModuleCat.{0} ℤ))).singleδ ≠ 0 := by
  simpa only [ShortComplex.map_id] using original_rangeCokernel_singleDelta_ne_zero

/-- **An actual exact coefficient natural isomorphism preserves the original nonzero δ.**
For exact additive F:ModuleCat ℤ→ModuleCat ℤ and actual e:𝟭≅F,
the native δ of S(V).map F is nonzero. The native coefficient square
cancels the isomorphism components; it assumes no independent extension outcome.

Source: derived here.
-/
theorem original_isoCoefficient_singleDelta_ne_zero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]
    (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : 𝟭 (ModuleCat.{0} ℤ) ≅ F) :
    ((moduleRangeCokernelSequence_shortExact originalArrow).map_of_exact F).singleδ ≠ 0 := by
  intro hz
  have h := (singleDelta_exact_coefficient_iso_eq_zero_iff
    (moduleRangeCokernelSequence_shortExact originalArrow) e).mpr hz
  exact original_identityCoefficient_singleDelta_ne_zero h

/-- **The nonzero original tensor row witnesses failure of exactness before derived transport.**
For the fixed integral V and actual T=extendScalars(ℤ→ZMod4), the existing
row tensorRow is nonzero but T(V)(tensorRow)=0. This raw original witness
is kept alongside the nonzero original δ; it is not an exact-functor instance.

Source: derived here.
-/
theorem original_nonflat_tensor_row_control :
    tensorRow ≠ 0 ∧ (T.map originalArrow.hom).hom tensorRow = 0 :=
  ⟨tensorRow_ne_zero, tensorRow_comparison_zero⟩

/-- **The original kernel comparison under nonflat T is zero despite a nonzero mapped kernel.**
For the same V,T, the native kernelComparison V T is zero while
kernel(T(V)) is not a zero object. These are existing original witness results;
they exclude treating nonflat T as an exact coefficient transport of δ.

Source: derived here.
-/
theorem original_nonflat_kernelComparison_control :
    kernelComparison originalArrow.hom T = 0 ∧
      ¬ IsZero (kernel (T.map originalArrow.hom)) :=
  ⟨original_kernelComparison_zero, mappedKernel_not_isZero⟩

/-- **The actual original nonsplit extension coexists with raw nonflat homology defect.**
For V and T above, S(V) has no Splitting and the mapped original kernel
sequence has nonzero native homology. Both facts retain the same integral
source; no mapped range/cokernel short exactness or derived T is supplied.

Source: derived here.
-/
theorem original_nonsplit_and_nonflat_homology_control :
    ¬ Nonempty (moduleRangeCokernelSequenceFunctor.obj originalArrow).Splitting ∧
      ¬ IsZero ((kernelSequenceDefectFunctor T).obj originalArrow) :=
  ⟨originalRangeCokernelSequence_not_split, originalKernelSequenceDefect_not_isZero⟩

/-- **The same original integral δ obeys its native scalar-two endpoint square.**
For S(V), apply the actual integer coefficient 2•id. The source and shifted
target morphisms single(2•id) intertwine the same nonzero native δ. This
scalar compatibility does not assert that twice the nonzero extension is nonzero.

Source: derived here.
-/
theorem original_singleDelta_two_square
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    (moduleRangeCokernelSequence_shortExact originalArrow).singleδ ≫
        ((singleFunctor (ModuleCat.{0} ℤ) 0).map
          ((2 : ℤ) • 𝟙 (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{0} ℤ) 0).map
          ((2 : ℤ) • 𝟙 (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₃) ≫
        (moduleRangeCokernelSequence_shortExact originalArrow).singleδ :=
  singleDelta_integer_scalar (moduleRangeCokernelSequence_shortExact originalArrow) 2

end MathlibExtTest.OriginalComparisonIntrinsicDelta
