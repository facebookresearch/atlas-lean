/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaAllIntegerBoundaryExactness
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Kernel, image and quotient models of the all-integer native boundary

For the genuine original single triangle, take the actual additive boundary
b:Hom(P,S₃[n])→Hom(P,S₁[m]), n+1=m. Its kernel is precisely the original
middle-object lift subgroup, while its image is the original first-map kernel.
The native quotient-by-kernel equivalence gives a canonical quotient model of
this boundary image; every lift ambiguity is an actual zero-boundary difference.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S : ShortComplex C} (hS : S.ShortExact)
  (P : DerivedCategory C) (n m : ℤ) (hnm : n + 1 = m)

/-- **The native boundary kernel is the actual additive subgroup of liftable classes.**
For genuine S, derived P and n+1=m, form the kernel of the actual additive
singleDeltaBoundary hS P n m hnm. Its elements are original third-object
classes whose boundary vanishes; native exactness identifies these with classes
liftable through the original shifted S.g, without an expected kernel premise.

Source: derived here.
-/
def singleDeltaLiftableSubgroup :
    AddSubgroup (P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :=
  (singleDeltaBoundary hS P n m hnm).hom.ker

/-- **The native boundary image is an actual subgroup of the original first-object classes.**
For the same S,P,n,m, take the range of the actual additive native boundary.
It consists of original first-object classes in degree m that arise from a
third-object class in degree n; exactness, rather than a supplied outcome,
identifies this range with the original shifted first-map kernel.

Source: derived here.
-/
def singleDeltaBoundaryImage :
    AddSubgroup (P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧) :=
  (singleDeltaBoundary hS P n m hnm).hom.range

/-- **Membership in the actual boundary kernel is equivalent to an original middle lift.**
For z:P→single(S₃)[n], z lies in singleDeltaLiftableSubgroup iff there is
y:P→single(S₂)[n] with y;single(S.g)[n]=z. The statement retains the
original middle object and the exact native boundary map.

Source: derived here.
-/
theorem mem_singleDeltaLiftableSubgroup_iff
    (z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    z ∈ singleDeltaLiftableSubgroup hS P n m hnm ↔
      ∃ y : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧,
        y ≫ ((singleFunctor C 0).map S.g)⟦n⟧' = z :=
  singleDeltaBoundary_eq_zero_iff_lift hS P n m hnm z

/-- **Membership in the actual boundary image is precisely the original first-map kernel.**
For x:P→single(S₁)[m], x is in singleDeltaBoundaryImage iff
x;single(S.f)[m]=0. Native boundary-target exactness gives the preimage,
and its distinguished-triangle zero composite gives the reverse implication.

Source: derived here.
-/
theorem mem_singleDeltaBoundaryImage_iff
    (x : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧) :
    x ∈ singleDeltaBoundaryImage hS P n m hnm ↔
      x ≫ ((singleFunctor C 0).map S.f)⟦m⟧' = 0 := by
  change (∃ z, singleDeltaBoundary hS P n m hnm z = x) ↔ _
  exact (singleDeltaBoundary_image_iff hS P n m hnm x).symm

/-- **The original boundary-source quotient has its native canonical image equivalence.**
For genuine S and n+1=m, quotient Hom(P,S₃[n]) by the actual liftable
subgroup ker(boundary). Native quotientKerEquivRange identifies it additively
with the actual boundary image. Its source quotient and target image retain
the original classes, not a newly supplied decomposition or vanishing result.

Source: derived here.
-/
def singleDeltaBoundaryQuotientEquiv :
    ((P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) ⧸
      singleDeltaLiftableSubgroup hS P n m hnm) ≃+
        singleDeltaBoundaryImage hS P n m hnm :=
  QuotientAddGroup.quotientKerEquivRange (singleDeltaBoundary hS P n m hnm).hom

/-- **Equal native boundaries are exactly liftable differences of original classes.**
For z,w:P→single(S₃)[n], boundary(z)=boundary(w) iff z-w belongs
to the actual liftable subgroup. Additivity reduces the equality to the native
zero-boundary criterion, preserving the original class representatives.

Source: derived here.
-/
theorem singleDeltaBoundary_eq_iff_liftable_difference
    (z w : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm z = singleDeltaBoundary hS P n m hnm w ↔
      z - w ∈ singleDeltaLiftableSubgroup hS P n m hnm := by
  change _ ↔ singleDeltaBoundary hS P n m hnm (z - w) = 0
  rw [map_sub, sub_eq_zero]

/-- **The ambiguity between two original preimages has an actual middle-object witness.**
For z,w with equal native boundary, there exists y:P→single(S₂)[n] such
that y;single(S.g)[n]=z-w. This combines additive boundary cancellation
with native exactness, so the ambiguity is represented in the original sequence.

Source: derived here.
-/
theorem singleDeltaBoundary_preimage_difference_lift
    (z w : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧)
    (hzw : singleDeltaBoundary hS P n m hnm z = singleDeltaBoundary hS P n m hnm w) :
    ∃ y : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧,
      y ≫ ((singleFunctor C 0).map S.g)⟦n⟧' = z - w :=
  (mem_singleDeltaLiftableSubgroup_iff hS P n m hnm (z - w)).mp
    ((singleDeltaBoundary_eq_iff_liftable_difference hS P n m hnm z w).mp hzw)

/-- **Zero native boundary is invariant under any original middle-object correction.**
For z:P→single(S₃)[n] and y:P→single(S₂)[n], adding the actual lift
term y;single(S.g)[n] does not change the native boundary. This is the
specific original lift ambiguity, not an assumed quotient representative relation.

Source: derived here.
-/
theorem singleDeltaBoundary_add_lift
    (z : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧)
    (y : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm
        (z + y ≫ ((singleFunctor C 0).map S.g)⟦n⟧') =
      singleDeltaBoundary hS P n m hnm z := by
  rw [map_add]
  have hy := (singleDeltaBoundary_eq_zero_iff_lift hS P n m hnm
    (y ≫ ((singleFunctor C 0).map S.g)⟦n⟧')).mpr ⟨y, rfl⟩
  rw [hy, add_zero]

end CategoryTheory.ShortComplex
