/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundarySourceQuotientNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeSingleDeltaCharts

/-!
# All-integer boundary exactness for actual module comparison sequences

For Ring R and actual f:Arrow(ModuleCat R), the existing canonical kernel/range
and range/cokernel sequences are genuine SES. Their native all-integer boundaries
have original middle-object lift criteria and actual boundary images. The
preferred kernel and quotient charts keep these same classes and obstructions,
with no new sequence factory or supplied higher exactness premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v t

variable {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  (f : Arrow (ModuleCat.{v} R)) (P : DerivedCategory (ModuleCat.{v} R))
  (n m : ℤ) (hnm : n + 1 = m)

/-- **The actual kernel/range boundary has its original middle-object lifting criterion.**
For original f over Ring R and derived P,n+1=m, let S be the existing
kernel/range SES. Its native boundary on z:P→single(S₃)[n] vanishes
iff z lifts to the original S₂ through single(S.g)[n]. The source is the
original range object, not an independently chosen cokernel or exact model.

Source: derived here.
-/
theorem moduleKernelRangeBoundary_eq_zero_iff_lift
    (z : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
      (moduleKernelRangeSequenceFunctor.obj f).X₃)⟦n⟧) :
    singleDeltaBoundary (moduleKernelRangeSequence_shortExact f) P n m hnm z = 0 ↔
      ∃ y : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
        (moduleKernelRangeSequenceFunctor.obj f).X₂)⟦n⟧,
        y ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
          (moduleKernelRangeSequenceFunctor.obj f).g)⟦n⟧' = z :=
  singleDeltaBoundary_eq_zero_iff_lift _ P n m hnm z

/-- **The actual range/cokernel boundary has its original quotient lifting criterion.**
For f,P,n+1=m, use S=moduleRangeCokernelSequenceFunctor.obj f. Its third
object is the native cokernel of the original range subtype. The boundary of
z vanishes iff z lifts to the same original middle target through S.g.
No nonflat mapped exactness is assumed.

Source: derived here.
-/
theorem moduleRangeCokernelBoundary_eq_zero_iff_lift
    (z : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
      (moduleRangeCokernelSequenceFunctor.obj f).X₃)⟦n⟧) :
    singleDeltaBoundary (moduleRangeCokernelSequence_shortExact f) P n m hnm z = 0 ↔
      ∃ y : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj f).X₂)⟦n⟧,
        y ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
          (moduleRangeCokernelSequenceFunctor.obj f).g)⟦n⟧' = z :=
  singleDeltaBoundary_eq_zero_iff_lift _ P n m hnm z

/-- **The kernel/range boundary image is exactly its original kernel-inclusion obstruction.**
For x:P→single(S₁)[m] in the actual kernel/range SES, the shifted original
kernel inclusion kills x iff x is a boundary from the original range object
in degree n. The formula is native exactness of the same single triangle.

Source: derived here.
-/
theorem moduleKernelRangeBoundary_image_iff
    (x : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
      (moduleKernelRangeSequenceFunctor.obj f).X₁)⟦m⟧) :
    x ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
      (moduleKernelRangeSequenceFunctor.obj f).f)⟦m⟧' = 0 ↔
      ∃ z : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
        (moduleKernelRangeSequenceFunctor.obj f).X₃)⟦n⟧,
        singleDeltaBoundary (moduleKernelRangeSequence_shortExact f) P n m hnm z = x :=
  singleDeltaBoundary_image_iff _ P n m hnm x

/-- **The range/cokernel boundary image is exactly its original range-inclusion obstruction.**
For x:P→single(S₁)[m] in the actual range/cokernel SES, its composite with
the shifted original range subtype vanishes iff it has an original quotient
boundary preimage in degree n. This is genuine original higher exactness.

Source: derived here.
-/
theorem moduleRangeCokernelBoundary_image_iff
    (x : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
      (moduleRangeCokernelSequenceFunctor.obj f).X₁)⟦m⟧) :
    x ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
      (moduleRangeCokernelSequenceFunctor.obj f).f)⟦m⟧' = 0 ↔
      ∃ z : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj f).X₃)⟦n⟧,
        singleDeltaBoundary (moduleRangeCokernelSequence_shortExact f) P n m hnm z = x :=
  singleDeltaBoundary_image_iff _ P n m hnm x

/-- **An actual module-arrow square transports liftability of the original kernel/range class.**
For α:f→g and liftable z in the original kernel/range boundary domain,
postcomposition by the third component of its existing canonical SES morphism
remains liftable. Native boundary naturality supplies the original target lift
without exactness or invertibility of α itself.

Source: derived here.
-/
theorem moduleKernelRangeBoundary_map_liftable
    {g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g)
    (z : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
      (moduleKernelRangeSequenceFunctor.obj f).X₃)⟦n⟧)
    (hz : singleDeltaBoundary (moduleKernelRangeSequence_shortExact f) P n m hnm z = 0) :
    singleDeltaBoundary (moduleKernelRangeSequence_shortExact g) P n m hnm
      (z ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
        (moduleKernelRangeSequenceFunctor.map α).τ₃)⟦n⟧') = 0 :=
  singleDeltaBoundary_map_mem_liftable (moduleKernelRangeSequence_shortExact f)
    (moduleKernelRangeSequence_shortExact g) P n m hnm
    (moduleKernelRangeSequenceFunctor.map α) z hz

/-- **An actual module-arrow square transports the original quotient lifting obstruction.**
For α:f→g and zero-boundary z in the actual range/cokernel SES, its
original third-component image also has zero native boundary. This preserves
its original higher-degree middle-object lifting criterion under actual source squares.

Source: derived here.
-/
theorem moduleRangeCokernelBoundary_map_liftable
    {g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g)
    (z : P ⟶ ((singleFunctor (ModuleCat.{v} R) 0).obj
      (moduleRangeCokernelSequenceFunctor.obj f).X₃)⟦n⟧)
    (hz : singleDeltaBoundary (moduleRangeCokernelSequence_shortExact f) P n m hnm z = 0) :
    singleDeltaBoundary (moduleRangeCokernelSequence_shortExact g) P n m hnm
      (z ≫ ((singleFunctor (ModuleCat.{v} R) 0).map
        (moduleRangeCokernelSequenceFunctor.map α).τ₃)⟦n⟧') = 0 :=
  singleDeltaBoundary_map_mem_liftable (moduleRangeCokernelSequence_shortExact f)
    (moduleRangeCokernelSequence_shortExact g) P n m hnm
    (moduleRangeCokernelSequenceFunctor.map α) z hz

end CategoryTheory.ShortComplex
