/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaAllIntegerEndpointCharts
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaAllIntegerSourceBoundary
public import MathlibExtTest.Algebra.Homology.OriginalComparisonIntrinsicDeltaTests

/-!
# Actual nonzero higher boundary classes of the original integral comparison

Keep the original matrix R=M₂(ℤ), H=Homℤ(R×R,R), V=v* for v(x,y)=(x,4y),
and the actual nonsplit range/cokernel SES S(V). The native δS is nonzero.
The all-integer boundary of the degree-zero identity on its original third
object recovers δS and therefore gives a genuine degree-one nonzero class.
Its original middle lift does not exist, while native exactness gives the
corresponding original image/kernel and ambiguity criteria.

The raw nonflat tensor row remains the actual existing witness. No derived
map for that nonexact tensor functor is claimed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.NonflatOriginalComparisonSequence
open MathlibExtTest.OriginalComparisonIntrinsicDelta

namespace MathlibExtTest.OriginalComparisonHigherBoundary

variable [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]

/-- **The original nonsplit comparison has its same actual native single triangle.**
Let S=moduleRangeCokernelSequenceFunctor.obj originalArrow for the fixed integral
matrix V. The derived object P=single(S.X₃) is the original quotient single.
It supplies a degree-zero identity class without replacing the original source sequence.

Source: derived here.
-/
abbrev originalBoundarySource : DerivedCategory (ModuleCat.{0} ℤ) :=
  (singleFunctor (ModuleCat.{0} ℤ) 0).obj
    (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₃

/-- **The actual degree-zero quotient identity has a genuine original boundary class.**
Use the native shift-zero inverse to view idP as P→P[0], then apply the native
boundary of the original range/cokernel SES with n=0,m=1. The class lies in
Hom(P,single(range(V))[1]) and retains the actual nonsplit original sequence.

Source: derived here.
-/
def originalIdentityBoundary :
    originalBoundarySource ⟶
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₁)⟦(1 : ℤ)⟧ :=
  singleDeltaBoundary (moduleRangeCokernelSequence_shortExact originalArrow)
    originalBoundarySource 0 1 (by decide)
    (shiftFunctorZero (DerivedCategory (ModuleCat.{0} ℤ)) ℤ).inv.app originalBoundarySource

/-- **The actual identity boundary is the same original native connecting map.**
For the fixed original S(V), its n=0 boundary formula cancels the native
shift-zero and shift-add comparisons and recovers hS.singleδ. Thus the
degree-one class has exactly the same original sign and endpoint as the nonsplit δ.

Source: derived here.
-/
theorem originalIdentityBoundary_eq_singleDelta :
    originalIdentityBoundary =
      (moduleRangeCokernelSequence_shortExact originalArrow).singleδ := by
  simp [originalIdentityBoundary, singleDeltaBoundary_apply]

/-- **The original quotient identity gives a nonzero native degree-one boundary class.**
The fixed integral S(V) is genuinely nonsplit, and its intrinsic δ is nonzero.
The exact identity-boundary formula therefore gives originalIdentityBoundary≠0,
without an expected outcome, nonflat derived transport or artificial higher class.

Source: derived here.
-/
theorem originalIdentityBoundary_ne_zero : originalIdentityBoundary ≠ 0 := by
  rw [originalIdentityBoundary_eq_singleDelta]
  exact original_rangeCokernel_singleDelta_ne_zero

/-- **The actual original quotient identity does not lift to the original middle single object.**
For S(V), there is no y:P→single(S.X₂)[0] whose composite with single(S.g)[0]
is the actual shift-zero identity on the original quotient. Otherwise native
zero-boundary exactness would annihilate the proved nonzero degree-one boundary.

Source: derived here.
-/
theorem originalQuotientIdentity_no_middle_lift :
    ¬ ∃ y : originalBoundarySource ⟶
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₂)⟦(0 : ℤ)⟧,
      y ≫ ((singleFunctor (ModuleCat.{0} ℤ) 0).map
        (moduleRangeCokernelSequenceFunctor.obj originalArrow).g)⟦(0 : ℤ)⟧' =
          (shiftFunctorZero (DerivedCategory (ModuleCat.{0} ℤ)) ℤ).inv.app
            originalBoundarySource := by
  intro h
  exact originalIdentityBoundary_ne_zero
    ((singleDeltaBoundary_eq_zero_iff_lift
      (moduleRangeCokernelSequence_shortExact originalArrow)
      originalBoundarySource 0 1 (by decide) _).mpr h)

/-- **The actual original boundary class is killed by the native shifted range inclusion.**
For fixed S(V), native boundary-target exactness gives
originalIdentityBoundary;single(S.f)[1]=0. This is an actual nonzero degree-one
kernel class in the original range inclusion, not an assumed vanishing statement.

Source: derived here.
-/
theorem originalIdentityBoundary_comp_range_zero :
    originalIdentityBoundary ≫ ((singleFunctor (ModuleCat.{0} ℤ) 0).map
      (moduleRangeCokernelSequenceFunctor.obj originalArrow).f)⟦(1 : ℤ)⟧' = 0 :=
  singleDeltaBoundary_comp_first (moduleRangeCokernelSequence_shortExact originalArrow)
    originalBoundarySource 0 1 (by decide) _

/-- **The original native boundary image contains the actual nonzero degree-one class.**
For fixed S(V), originalIdentityBoundary is in the actual image of its n=0,m=1
native additive boundary. The original shift-zero identity is the explicit
preimage, so no abstract nonempty-image or chosen expected class is supplied.

Source: derived here.
-/
theorem originalIdentityBoundary_mem_actual_image :
    originalIdentityBoundary ∈ singleDeltaBoundaryImage
      (moduleRangeCokernelSequence_shortExact originalArrow)
        originalBoundarySource 0 1 (by decide) :=
  ⟨(shiftFunctorZero (DerivedCategory (ModuleCat.{0} ℤ)) ℤ).inv.app
    originalBoundarySource, rfl⟩

/-- **The original nonzero boundary coexists with the genuine nonflat tensor row.**
For fixed V and T=extendScalars(ℤ→ZMod4), the original degree-one boundary
is nonzero, tensorRow is nonzero, and T(V)(tensorRow)=0. These are distinct
actual original witnesses; no exact functor instance for T is introduced.

Source: derived here.
-/
theorem originalBoundary_nonflat_tensor_control :
    originalIdentityBoundary ≠ 0 ∧ tensorRow ≠ 0 ∧
      (T.map originalArrow.hom).hom tensorRow = 0 :=
  ⟨originalIdentityBoundary_ne_zero, tensorRow_ne_zero, tensorRow_comparison_zero⟩

/-- **Original degree-one kernel classes admit actual quotient boundary preimages.**
For x:P→single(S.X₁)[1] killed by the original range inclusion, native
boundary-target exactness gives z:P→single(S.X₃)[0] with boundary(z)=x.
The original identity class above is one genuine nonzero example in this image.

Source: derived here.
-/
theorem original_degreeOne_kernel_actual_preimage
    (x : originalBoundarySource ⟶
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₁)⟦(1 : ℤ)⟧)
    (hx : x ≫ ((singleFunctor (ModuleCat.{0} ℤ) 0).map
      (moduleRangeCokernelSequenceFunctor.obj originalArrow).f)⟦(1 : ℤ)⟧' = 0) :
    ∃ z : originalBoundarySource ⟶
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj originalArrow).X₃)⟦(0 : ℤ)⟧,
      singleDeltaBoundary (moduleRangeCokernelSequence_shortExact originalArrow)
        originalBoundarySource 0 1 (by decide) z = x :=
  singleDeltaBoundary_exists_preimage (moduleRangeCokernelSequence_shortExact originalArrow)
    originalBoundarySource 0 1 (by decide) x hx

end MathlibExtTest.OriginalComparisonHigherBoundary
