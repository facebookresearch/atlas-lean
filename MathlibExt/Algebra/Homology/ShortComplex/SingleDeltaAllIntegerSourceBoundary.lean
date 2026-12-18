/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaAllIntegerBoundaryExactness

/-!
# Native contravariant all-integer boundaries of the original single triangle

Use the native opposite triangle and additive Yoneda rather than interpreting
an unsigned Ext product as the conventional contravariant connecting map.
For genuine original S, arbitrary derived target Q and n+1=m, the boundary
Hom(single(S₁),Q[n])→Hom(single(S₃),Q[m]) has the literal native δS;
x[1];shift-add inverse formula. Native opposite-triangle exactness gives its
original-source lifting and obstruction criteria for every integer n.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite CategoryTheory.Pretriangulated.Opposite

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S : ShortComplex C} (hS : S.ShortExact)
  (Q : DerivedCategory C) (n m : ℤ) (hnm : n + 1 = m)

/-- **The original sequence has its actual native contravariant all-integer boundary.**
For genuine hS, arbitrary derived Q and n+1=m, apply additive Yoneda to the
native opposite of hS.singleTriangle. This maps Hom(single(S₁),Q[n]) into
Hom(single(S₃),Q[m]), preserving the native opposite-triangle sign convention.
No interpretation as an unsigned higher Ext product is substituted.

Source: derived here.
-/
def singleDeltaSourceBoundary :
    ((preadditiveYoneda.obj Q).shift n).obj
        ((triangleOpEquivalence (DerivedCategory C)).functor.obj
          (op hS.singleTriangle)).obj₃ ⟶
      ((preadditiveYoneda.obj Q).shift m).obj
        ((triangleOpEquivalence (DerivedCategory C)).functor.obj
          (op hS.singleTriangle)).obj₁ :=
  (preadditiveYoneda.obj Q).homologySequenceδ
    ((triangleOpEquivalence (DerivedCategory C)).functor.obj (op hS.singleTriangle))
      n m hnm

/-- **The native contravariant boundary is δS followed by the shifted original class.**
For x:single(S₁)→Q[n], the literal native formula is δS;x[1];a⁻¹,
with a=shiftFunctorAdd'(n,1,m). It represents the same original short exact
sequence, and the shift comparison carries its native source-boundary convention.

Source: derived here.
-/
theorem singleDeltaSourceBoundary_apply
    (x : (singleFunctor C 0).obj S.X₁ ⟶ Q⟦n⟧) :
    singleDeltaSourceBoundary hS Q n m hnm x =
      hS.singleδ ≫ x⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) n 1 m hnm).inv.app Q :=
  preadditiveYoneda_homologySequenceδ_apply hS.singleTriangle n m hnm x

/-- **The native source boundary detects an actual extension across the original first map.**
For x:single(S₁)→Q[n], its boundary is zero iff x=single(S.f);y for an
actual y:single(S₂)→Q[n]. This is boundary-source exactness of the original
opposite single triangle, not a projective/injective or degree-vanishing assumption.

Source: derived here.
-/
theorem singleDeltaSourceBoundary_eq_zero_iff_extension
    (x : (singleFunctor C 0).obj S.X₁ ⟶ Q⟦n⟧) :
    singleDeltaSourceBoundary hS Q n m hnm x = 0 ↔
      ∃ y : (singleFunctor C 0).obj S.X₂ ⟶ Q⟦n⟧,
        (singleFunctor C 0).map S.f ≫ y = x := by
  constructor
  · intro hx
    have he := (preadditiveYoneda.obj Q).homologySequence_exact₃
      ((triangleOpEquivalence (DerivedCategory C)).functor.obj (op hS.singleTriangle))
        (op_distinguished _ hS.singleTriangle_distinguished) n m hnm
    rw [ShortComplex.ab_exact_iff] at he
    exact he x hx
  · rintro ⟨y, rfl⟩
    have he := (preadditiveYoneda.obj Q).comp_homologySequenceδ
      ((triangleOpEquivalence (DerivedCategory C)).functor.obj (op hS.singleTriangle))
        (op_distinguished _ hS.singleTriangle_distinguished) n m hnm
    exact congrArg (fun f => f y) he

/-- **The target of the native source boundary is exactly the original restriction kernel.**
For z:single(S₃)→Q[m] killed by precomposition with single(S.g), there
exists x:single(S₁)→Q[n] whose native source boundary is z. The exactness
uses the original opposite triangle and preserves n+1=m without manual signs.

Source: derived here.
-/
theorem singleDeltaSourceBoundary_exists_preimage
    (z : (singleFunctor C 0).obj S.X₃ ⟶ Q⟦m⟧)
    (hz : (singleFunctor C 0).map S.g ≫ z = 0) :
    ∃ x : (singleFunctor C 0).obj S.X₁ ⟶ Q⟦n⟧,
      singleDeltaSourceBoundary hS Q n m hnm x = z := by
  have he := (preadditiveYoneda.obj Q).homologySequence_exact₁
    ((triangleOpEquivalence (DerivedCategory C)).functor.obj (op hS.singleTriangle))
      (op_distinguished _ hS.singleTriangle_distinguished) n m hnm
  rw [ShortComplex.ab_exact_iff] at he
  exact he z hz

/-- **Every native source boundary is killed by the original quotient restriction.**
For x:single(S₁)→Q[n], single(S.g);sourceBoundary(x)=0. This is the
native distinguished-triangle zero composite on the opposite sequence,
with the original quotient map and all integer indices retained.

Source: derived here.
-/
theorem singleDeltaSourceBoundary_comp_last
    (x : (singleFunctor C 0).obj S.X₁ ⟶ Q⟦n⟧) :
    (singleFunctor C 0).map S.g ≫ singleDeltaSourceBoundary hS Q n m hnm x = 0 := by
  have he := (preadditiveYoneda.obj Q).homologySequenceδ_comp
    ((triangleOpEquivalence (DerivedCategory C)).functor.obj (op hS.singleTriangle))
      (op_distinguished _ hS.singleTriangle_distinguished) n m hnm
  exact congrArg (fun f => f x) he

/-- **The native source-boundary image equals the actual original restriction kernel.**
For z:single(S₃)→Q[m], precomposition with single(S.g) is zero iff z is
sourceBoundary(x) for an actual x on single(S₁) in degree n. This combines
native exactness and its zero composite without supplying an expected image.

Source: derived here.
-/
theorem singleDeltaSourceBoundary_image_iff
    (z : (singleFunctor C 0).obj S.X₃ ⟶ Q⟦m⟧) :
    (singleFunctor C 0).map S.g ≫ z = 0 ↔
      ∃ x : (singleFunctor C 0).obj S.X₁ ⟶ Q⟦n⟧,
        singleDeltaSourceBoundary hS Q n m hnm x = z := by
  constructor
  · exact singleDeltaSourceBoundary_exists_preimage hS Q n m hnm z
  · rintro ⟨x, rfl⟩
    exact singleDeltaSourceBoundary_comp_last hS Q n m hnm x

/-- **The middle of the original contravariant row admits its actual restriction lift.**
For y:single(S₂)→Q[n] with single(S.f);y=0, native opposite-triangle
middle exactness gives z:single(S₃)→Q[n] such that single(S.g);z=y.
Only the original sequence exactness is used, for any integer n.

Source: derived here.
-/
theorem singleDeltaSourceBoundary_middle_extension
    (y : (singleFunctor C 0).obj S.X₂ ⟶ Q⟦n⟧)
    (hy : (singleFunctor C 0).map S.f ≫ y = 0) :
    ∃ z : (singleFunctor C 0).obj S.X₃ ⟶ Q⟦n⟧,
      (singleFunctor C 0).map S.g ≫ z = y := by
  have he := (preadditiveYoneda.obj Q).homologySequence_exact₂
    ((triangleOpEquivalence (DerivedCategory C)).functor.obj (op hS.singleTriangle))
      (op_distinguished _ hS.singleTriangle_distinguished) n
  rw [ShortComplex.ab_exact_iff] at he
  exact he y hy

end CategoryTheory.ShortComplex
