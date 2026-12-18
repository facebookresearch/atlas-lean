/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryKernelQuotient

/-!
# Original derived-source coefficient naturality of all-integer boundaries

For genuine S and an actual derived-source coefficient morphism a:P'→P,
precomposition of the original classes commutes with the native all-integer
boundary. It preserves the actual boundary kernel and image, respects original
middle lifts, and combines with sequence-source naturality by composition.
No exactness or faithfulness of a, projective models or Ext factory is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  {P P' P'' : DerivedCategory C} (n m : ℤ) (hnm : n + 1 = m)

/-- **An actual derived-source coefficient map commutes with the original boundary.**
For a:P'→P and x:P→single(S₃)[n], the native formula gives
boundaryP'(a;x)=a;boundaryP(x). This is ordinary composition associativity
with native δS[n] and its actual shift-add inverse; no exactness of a is needed.

Source: derived here.
-/
theorem singleDeltaBoundary_precomp (a : P' ⟶ P)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P' n m hnm (a ≫ x) =
      a ≫ singleDeltaBoundary hS P n m hnm x := by
  simp only [singleDeltaBoundary_apply, Category.assoc]

/-- **Actual derived-source precomposition preserves the original liftable subgroup.**
For a:P'→P and x∈ker(boundaryP), the original class a;x has zero boundary
at P'. The native coefficient square reduces this boundary to a;0, retaining
all original sequence and integer-degree data.

Source: derived here.
-/
theorem singleDeltaBoundary_precomp_mem_liftable (a : P' ⟶ P)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧)
    (hx : x ∈ singleDeltaLiftableSubgroup hS P n m hnm) :
    a ≫ x ∈ singleDeltaLiftableSubgroup hS P' n m hnm := by
  change singleDeltaBoundary hS P' n m hnm (a ≫ x) = 0
  change singleDeltaBoundary hS P n m hnm x = 0 at hx
  rw [singleDeltaBoundary_precomp, hx, comp_zero]

/-- **Actual derived-source precomposition preserves the original boundary image.**
For a:P'→P and y=boundaryP(x), the original class a;y is boundaryP'(a;x).
The same native coefficient naturality proves image preservation without choosing
an independent boundary model or assuming a is monic or epic.

Source: derived here.
-/
theorem singleDeltaBoundary_precomp_mem_image (a : P' ⟶ P)
    (y : P ⟶ ((singleFunctor C 0).obj S.X₁)⟦m⟧)
    (hy : y ∈ singleDeltaBoundaryImage hS P n m hnm) :
    a ≫ y ∈ singleDeltaBoundaryImage hS P' n m hnm := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨a ≫ x, singleDeltaBoundary_precomp hS n m hnm a x⟩

/-- **An original middle lift maps to the actual coefficient-precomposed middle lift.**
For a:P'→P, x:P→single(S₃)[n] and an original y with
y;single(S.g)[n]=x, the same y precomposed by a lifts a;x. The
witness retains the original middle object and uses only composition associativity.

Source: derived here.
-/
theorem singleDeltaBoundary_precomp_lift (a : P' ⟶ P)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧)
    (y : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧)
    (hy : y ≫ ((singleFunctor C 0).map S.g)⟦n⟧' = x) :
    (a ≫ y) ≫ ((singleFunctor C 0).map S.g)⟦n⟧' = a ≫ x := by
  rw [Category.assoc, hy]

/-- **Derived-source coefficients and actual sequence-source maps give one boundary square.**
For actual a:P'→P and φ:S→T, the class a;x;single(φ₃)[n]
has boundary a;boundaryS(x);single(φ₁)[m]. The formula combines
native source naturality and ordinary coefficient precomposition, with both
original inputs and all integer-degree comparisons retained.

Source: derived here.
-/
theorem singleDeltaBoundary_joint_precomp_source (a : P' ⟶ P) (φ : S ⟶ T)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hT P' n m hnm
        (a ≫ x ≫ ((singleFunctor C 0).map φ.τ₃)⟦n⟧') =
      a ≫ singleDeltaBoundary hS P n m hnm x ≫
        ((singleFunctor C 0).map φ.τ₁)⟦m⟧' := by
  rw [singleDeltaBoundary_precomp, ← singleDeltaBoundary_naturality]

/-- **Actual derived-source coefficient composition retains the same original boundary.**
For a:P'→P and b:P''→P', the boundary of b;a;x equals
b;a;boundaryP(x). Both routes are the same original coefficient composition
and native δ formula, without an extra transport or expected comparison hypothesis.

Source: derived here.
-/
theorem singleDeltaBoundary_precomp_comp (a : P' ⟶ P) (b : P'' ⟶ P')
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P'' n m hnm (b ≫ a ≫ x) =
      b ≫ a ≫ singleDeltaBoundary hS P n m hnm x := by
  rw [singleDeltaBoundary_precomp, singleDeltaBoundary_precomp]

/-- **An isomorphism of actual derived-source coefficients reflects zero boundary.**
For actual e:P'≅P and original x at P, precomposition by e.hom has zero
boundary iff x has zero boundary. The native coefficient square and cancellable
isomorphism recover the original obstruction in both directions.

Source: derived here.
-/
theorem singleDeltaBoundary_precomp_iso_eq_zero_iff (e : P' ≅ P)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P' n m hnm (e.hom ≫ x) = 0 ↔
      singleDeltaBoundary hS P n m hnm x = 0 := by
  rw [singleDeltaBoundary_precomp, ← cancel_epi e.hom, comp_zero]

/-- **The canonical integer coefficient acts additively on the native boundary.**
For k:ℤ and original x:P→single(S₃)[n], boundary(k•x)=k•boundary(x).
This is the native additive boundary map, so it is valid for all integer degrees
and arbitrary abelian C without a noncommutative coefficient-linearity premise.

Source: derived here.
-/
theorem singleDeltaBoundary_zsmul (k : ℤ)
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundary hS P n m hnm (k • x) =
      k • singleDeltaBoundary hS P n m hnm x :=
  map_zsmul (singleDeltaBoundary hS P n m hnm).hom k x

end CategoryTheory.ShortComplex
